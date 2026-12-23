"""Generate a self-contained viewer for prismatoid nets and hinge motions.

Run python draw_prismatoid.py --out nets.html [input.json ...].
With no inputs, use the examples in the papers. The drawing uses floating
point. Presets use Python rational arithmetic. Custom polygons use the
embedded JavaScript selector on a bounded integer grid.
"""

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path

from unfold_prismatoid import (
    Directions, choose_petal, choose_prescribed, development_input,
    opening_order, physical_edges, verify,
)


def examples():
    from verify_acute_petals import PENT, QUAD
    from verify_petal_unfolding import OPENING, TILT, TRANSITION
    from verify_prescribed_base import FIGURE, OBSTRUCTIONS
    from verify_prismatoid_unfolding import CROSSING

    yield "Long first fan", *FIGURE, Fraction(1, 2)
    yield "Hinge crossing the initial ray", *TRANSITION, 1
    yield "Both fans dip below the table", ((-2, 6), (6, -2), (4, 5)), (
        (-5, -3), (1, -9), (13, -8), (10, 13), (-3, 10)), 2
    yield "Unmarked triangle", *OPENING, 2
    yield "A smaller tilt", *TILT, 2
    yield "Interior dip during opening", ((1, -3), (4, -1), (0, 0)), (
        (-8, -5), (-1, -4), (-7, -1)), 2
    tall = ((310, -180), (310, 180), (0, 0))
    yield "Nested triangles · prescribed tree", tall, ((2, 0), (6, -1), (10, 0)), 400
    yield "Nested pentagon · prescribed tree", tall, (
        (2, 0), (6, -2), (11, -4), (19, 0), (11, 4)), 540
    yield "Crossing polygons", *CROSSING, 3
    yield "Disjoint polygons", ((0, 0), (7, 1), (1, 4)), ((9, 2), (12, 4), (8, 5)), 2
    yield "Parallel edges", ((0, 0), (4, 0), (4, 3), (0, 3)), (
        (1, 1), (3, 1), (3, 2), (1, 2)), 2
    yield "Acute faces · quadrilateral", *QUAD[:3]
    yield "Acute faces · nested pentagon", *PENT[:3]
    for name, (_, b, a, _, _) in zip(("Direction", "Short prefix", "Long prefix"), OBSTRUCTIONS):
        yield f"Appendix · {name}", b, a, Fraction(1, 2)
    yield "Segment above a polygon", ((0, 0), (5, 1), (4, 4), (0, 3)), ((1, 5), (3, 0)), 3
    yield "Pyramid", ((0, 0), (4, 0), (6, 4), (1, 3)), ((5, 1),), 3
    yield "Two skew segments", ((1, 0), (2, 4)), ((0, 3), (4, 1)), 3


def read_case(path):
    data = json.loads(path.read_text(encoding="utf-8"), parse_float=Fraction)
    height = Fraction(data.get("height", 1))
    squared = Fraction(data["height_squared"]) if (
        "height" not in data and "height_squared" in data) else None
    return path.stem, data["bottom"], data["top"], height, squared


def record(name, bottom, top, height, squared=None, check=False):
    d = Directions(bottom, top)
    trees = [choose_prescribed(d, base) for base in d.bases] or [choose_petal(d)]
    xy = {key+str(j): [float(x), float(y), c]
          for c, (key, cap) in enumerate(zip("ba", d.caps))
          for j, (x, y) in enumerate(cap)}
    h2 = Fraction(height)**2 if squared is None else squared
    if squared is not None:
        height = math.sqrt(squared)
    if not math.isfinite(float(height)) or float(height) <= 0:
        raise ValueError("The height must be positive and representable")
    views = []
    for tree in trees:
        if check:
            verify(*development_input(d, tree, h2))
        views.append(dict(**tree.named(d), **physical_edges(d, tree),
                          opening=opening_order(d, tree)))
    return dict(name=name, height=float(height), xy=xy, views=views)


def page(cases, paper=None, slop=None):
    from html import escape
    web = Path(__file__).resolve().parents[1] / "web"
    template = (web / "prismatoid_view.html").read_text(encoding="utf-8")
    selector = (web / "custom_prismatoid.js").read_text(encoding="utf-8")
    template = template.replace("/*CUSTOM*/", selector)
    if paper or slop:
        items = []
        if paper:
            items.append(
                f'<li><strong><a href="{escape(paper)}">Paper (PDF)</a></strong> — '
                'The <em>human half</em>: a human-readable overview of the results, proof ideas, and formal statements. '
                'Also <a href="https://arxiv.org/abs/2612.32785">arXiv:2612.32785</a>.</li>'
            )
        if slop:
            items.append(
                f'<li><strong><a href="{escape(slop)}">Technical overview (PDF)</a></strong> — '
                'The <em>AI half</em>: LLM-written definitions, constructions, and proofs, intended for AI rather than human reading.</li>'
            )
        items.append(
            '<li><strong><a href="https://github.com/edemaine/prismatoid-unfolding/tree/main/lean">Lean 4 formalization</a></strong> — '
            'Complete machine-checked proofs in the '
            '<a href="https://github.com/edemaine/prismatoid-unfolding">GitHub repository</a>; '
            'review <a href="https://github.com/edemaine/prismatoid-unfolding/blob/main/lean/Abstract.lean"><code>Abstract.lean</code></a> '
            'for the definitions and theorem statements.</li>'
        )
        intro = (
            '<p class="authors">'
            '<a href="https://erikdemaine.org/">Erik D. Demaine</a> · '
            '<a href="https://www.science.smith.edu/~jorourke/">Joseph O\'Rourke</a></p>\n'
            '<section class="intro">\n'
            '  <p><strong>Every convex prismatoid has an edge unfolding that blooms continuously</strong> '
            'using one height-independent hinge tree. This project is a <em>hybrid human/AI paper</em>, '
            'accompanied by a Lean 4 formalization and the interactive visualizer below:</p>\n'
            '  <ul>\n    ' + '\n    '.join(items) + '\n  </ul>\n'
            '</section>'
        )
        template = template.replace("<!--PAPER-->", intro)
    payload = json.dumps(cases, allow_nan=False, separators=(",", ":")).replace("<", "\\u003c")
    return template.replace("/*CASES*/[]", payload)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, nargs="*")
    parser.add_argument("--out", type=Path, required=True, help="new file for the standalone HTML")
    parser.add_argument("--paper", help="relative path to the human-half paper PDF")
    parser.add_argument("--slop", help="relative path to the AI-half technical overview PDF")
    parser.add_argument("--check", action="store_true",
                        help="also verify the initial examples at the displayed heights")
    args = parser.parse_args()
    inputs = map(read_case, args.input) if args.input else examples()
    result = page([record(*case, check=args.check) for case in inputs], args.paper, args.slop)
    with args.out.open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(result)

