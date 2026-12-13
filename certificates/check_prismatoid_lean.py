"""Build the prismatoid proofs and inspect their axioms in a temporary directory.

Run with 'lake env python /path/to/check_prismatoid_lean.py' from a
project with Mathlib built. Use --single to check the main proof in
one compilation, or --bundle FILE.lean to also save it after success.
Use --bloom to include the checked motion results in that compilation.
Use --kernels to replay the public results with all six bundled checkers.
Without options, check all modules separately, including the auxiliary
results for other constructions. Tested with Lean and Mathlib 4.35.0.
"""

import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


PUBLIC = ("Prismatoid.edge_unfolding", "Prismatoid.all_prismatoids",
          "Prismatoid.prismatoid_net", "Prismatoid.caterpillar_unfolding",
          "Prismatoid.parallel_planes", "Prismatoid.two_planes")
BLOOM_PUBLIC = ("Prismatoid.pyramid_blooms", "Prismatoid.parallel_planes_bloom",
                "Prismatoid.two_planes_bloom")
HEADER = """
/-!
# Petal unfoldings of prismatoids with a prescribed base

Lean and Mathlib 4.35.0. This single file requires no other local imports.
Generated with check_prismatoid_lean.py --bundle FILE.lean.

Read PrismatoidSpec, PrismatoidCutSpec and PrismatoidGraphSpec first.
Their definitions use Mathlib alone. PrismatoidTwoPlanes proves
two_planes when the vertices lie on two parallel planes, including
point and segment sections. PrismatoidParallel proves
parallel_planes for the actual supporting faces in arbitrary coordinates.
PrismatoidAbstract proves all_prismatoids, prismatoid_net and
caterpillar_unfolding with a single choice of cuts for all heights.
PrismatoidTheorem proves edge_unfolding with a dual tree and a
homeomorphism from the cut surface. The last lines report the axioms
of all six theorems.
-/
"""


def combine(sources, goal="PrismatoidTwoPlanes"):
    """Combine the transitive imports, keeping each file in a separate section."""
    imports, parts = set(), {}

    def include(module):
        if module in parts:
            return
        text = sources[module]
        for dep in re.findall(r"^import (\S+)", text, re.M):
            if dep.startswith("Prismatoid"):
                include(dep)
            elif dep.startswith("Mathlib."):
                imports.add(dep)
            else:
                raise ValueError(f"Unexpected import {dep}")
        if text.count("noncomputable section") != 1:
            raise ValueError(f"Check section boundaries in {module}")
        body = re.sub(r"^import .*\n", "", text, flags=re.M).strip()
        parts[module] = f"\n/-! ## {module} -/\n\n{body}\n\nend\n"

    include("PrismatoidSpec")
    include("PrismatoidCutSpec")
    include("PrismatoidGraphSpec")
    include(goal)
    prelude = "".join(f"import {m}\n" for m in sorted(imports))
    header = HEADER
    if goal == "PrismatoidBloomAbstract":
        header = header.replace("--bundle FILE.lean", "--bloom --bundle FILE.lean")
        header += """
/-!
PrismatoidBloomSpec specifies the motion on closed face copies.
PrismatoidBloomAbstract proves two_planes_bloom for all prismatoids
and parallel_planes_bloom with a prescribed polygonal base.
The motion preserves each hinge and never creates new contacts.
-/
"""
        header = header.replace("of all six theorems.", "of the public theorems.")
    return prelude + header + "".join(parts.values()), len(parts)


def declarations(source):
    """Qualified names of theorem declarations in the style used here."""
    namespaces = []
    for line in source.splitlines():
        if m := re.match(r"^namespace (\S+)", line):
            namespaces.append(m[1])
        elif m := re.match(r"^end (\S+)", line):
            if namespaces.pop() != m[1]:
                raise ValueError(line)
        elif m := re.match(r"^(?:private )?(?:theorem|lemma) (\S+)", line):
            yield ".".join(namespaces + [m[1]])
    if namespaces:
        raise ValueError(f"Unclosed namespaces {namespaces}")


def check(lean, env, folder, module, source):
    names = list(declarations(source))
    if len(names) != len(set(names)):
        raise ValueError(f"Repeated theorem names in {module}")
    directives = "".join(f"\n#print axioms {name}" for name in names)
    path = folder / (module + ".lean")
    path.write_text(source + directives + "\n", encoding="utf-8")
    path.chmod(0o644)
    result = subprocess.run(
        [lean, "-DwarningAsError=true", "-o", module + ".olean", path.name],
        cwd=folder, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8")
    if result.returncode:
        raise SystemExit(result.stdout)
    blocks = re.findall(r"depends on axioms:\s*\[([^]]*)\]", result.stdout)
    independent = result.stdout.count("does not depend on any axioms")
    if not names or len(blocks) + independent != len(names):
        raise SystemExit(f"Incomplete axiom audit for {module}\n{result.stdout}")
    unexpected = {s.strip() for block in blocks for s in block.split(",")} - ALLOWED
    if unexpected:
        raise SystemExit(f"Unexpected axioms {unexpected}\n{result.stdout}")
    for name in PUBLIC:
        if name in names and not re.search(rf"'{re.escape(name)}' (?:depends|does not depend)", result.stdout):
            raise SystemExit(f"Missing axiom report for {name}")
    print(f"{module} passed ({len(names)} theorems)", flush=True)
    return len(names)


def replay(lean, env, folder, public=PUBLIC):
    """Use the same export format and checker arguments as Lake 4.35.

    Only the proof dependency closure of the selected results is exported.
    The other local theorems have already passed Lean's axiom audit.
    """
    def executable(name):
        return lean.with_name(name + lean.suffix)

    path = folder / "proof.ndjson"
    config = folder / "nanoda.json"
    config.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(path),
        "permitted_axioms": sorted(ALLOWED), "unpermitted_axiom_hard_error": True,
        "num_threads": 2, "nat_extension": True, "string_extension": True,
    }), encoding="utf-8")
    run = dict(cwd=folder, env=dict(env, LEAN_ABORT_ON_PANIC="1"), check=True)
    print("Exporting the public theorems and their dependencies", flush=True)
    with path.open("wb") as output:
        subprocess.run([executable("leanexport"), "PetalProof", "--", *public],
                       stdout=output, **run)
    for name, args in (
        ("leanchecker", ["--from-export", path]),
        ("leanchecker-paranoid", ["--from-export", path]),
        ("lean4lean", ["--import", path]),
        ("nanoda_bin", [config]),
        ("con-leche", [path]),
        ("con-ron", [path]),
    ):
        print(f"Replaying with {name}", flush=True)
        subprocess.run([executable(name), *args], **run)
    print("All six kernel checks passed", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--single", action="store_true", help="check the combined main proof")
    parser.add_argument("--bundle", type=Path, metavar="FILE.lean",
                        help="write a verified standalone main proof (implies --single)")
    parser.add_argument("--bloom", action="store_true",
                        help="include the checked motion results (implies --single)")
    parser.add_argument("--kernels", action="store_true",
                        help="replay the public proofs with six checkers (implies --single)")
    args = parser.parse_args()
    if args.bundle and (args.bundle.suffix != ".lean" or args.bundle.exists()):
        parser.error("--bundle needs a new .lean file path")
    sources = {p.stem: p.read_text(encoding="utf-8")
               for p in sorted(Path(__file__).resolve().parent.glob("Prismatoid*.lean"))}
    size = len(sources)
    public = PUBLIC + BLOOM_PUBLIC if args.bloom else PUBLIC
    if args.single or args.bundle or args.kernels or args.bloom:
        goal = "PrismatoidBloomAbstract" if args.bloom else "PrismatoidTwoPlanes"
        combined, size = combine(sources, goal)
        if not set(public) <= set(declarations(combined)):
            raise ValueError("Missing public theorem in the combined proof")
        sources = {"PetalProof": combined}
    order = TopologicalSorter({
        m: re.findall(r"^import (Prismatoid\w+)", text, re.MULTILINE)
        for m, text in sources.items()}).static_order()
    prefix = subprocess.check_output(["lean", "--print-prefix"], encoding="utf-8").strip()
    lean = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    paths = [os.path.abspath(p) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]))
        count = sum(check(lean, env, Path(tmp), name, sources[name]) for name in order)
        if args.kernels:
            replay(lean, env, Path(tmp), public)
    if not count:
        raise SystemExit("No prismatoid lemmas found")
    print(f"{count} theorems, {size} source files, only standard axioms")
    if args.bundle:
        if args.bundle.resolve().parent == Path(__file__).resolve().parent:
            parser.error("write the bundle outside the source directory")
        with args.bundle.open("x", encoding="utf-8", newline="\n") as f:
            f.write(combined)
            for name in public:
                f.write(f"\n#print axioms {name}\n")
        args.bundle.chmod(0o644)
        print(f"Saved {args.bundle}")


if __name__ == "__main__":
    main()
