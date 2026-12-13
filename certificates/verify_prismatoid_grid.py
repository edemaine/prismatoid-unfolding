"""Exhaust the 3 by 3 grid at one or more positive rational heights."""

import argparse
from fractions import Fraction
from itertools import combinations, product

from exact_development import Prismatoid, det, sub
from unfold_prismatoid import (
    Directions, choose_petal, choose_prescribed, choose_tree, petal_at,
    prescribed_at, prescribed_roots, prescribed_signs, verify,
)


def hull(points):
    result = []
    for order in (points, reversed(points)):
        chain = []
        for p in order:
            while len(chain) >= 2:
                a, b = chain[-2:]
                if det(sub(b, a), sub(p, a)) > 0:
                    break
                chain.pop()
            chain.append(p)
        result.extend(chain[:-1])
    return tuple(result)


def permutations():
    """Rigid symmetries of the square and optional interchange of levels."""
    for flip_x, flip_y, swap, flip_z in product((False, True), repeat=4):
        mapping = []
        for z, y, x in product(range(2), range(3), range(3)):
            if flip_x:
                x = 2-x
            if flip_y:
                y = 2-y
            if swap:
                x, y = y, x
            if flip_z:
                z = 1-z
            mapping.append(x+3*y+9*z)
        yield mapping


SYMMETRIES = tuple(permutations())


def signature(solid, tree):
    """Congruence key for the hull AND the selected hinges, after selection."""
    ids = [int(x+3*y+9*z) for (x, y), z in zip(solid.xy, solid.levels)]
    retained = [solid.hinges[link] for link in tree.hinges]

    def transform(mapping):
        vertices = [mapping[i] for i in ids]
        def edge(i, j):
            a, b = vertices[i], vertices[j]
            return 18*min(a, b)+max(a, b)
        return tuple(sorted(vertices)), tuple(sorted(edge(i, j) for i, j in retained))
    return min(transform(mapping) for mapping in SYMMETRIES)


def trees_for(d, method):
    if method == "strip":
        yield choose_tree(d)
        return
    if method == "petal":
        yield choose_petal(d)
        return
    if method == "prescribed":
        for base in (0, 1):
            for root in prescribed_roots(d, base):
                signs = prescribed_signs(d, root, base)
                if not signs:
                    raise ArithmeticError("No direction at a maximizing prescribed root")
                for sign in signs:
                    yield prescribed_at(d, root, base, sign)
        return
    least = d.score(d.least(marked_only=True))
    for i in d.sides:
        if not d.marked(i):
            continue
        for base in d.native[i]:
            if d.score((i, base)) != least:
                continue
            for sign in (1, -1):
                if len(d.native[i]) == 2 or d.native[d.neighbor(i, sign)] == (1-base,):
                    yield petal_at(d, i, base, sign)


def run(method="petal", heights=(1,)):
    points = tuple(product(range(3), repeat=2))
    polygons = sorted({p for n in range(3, len(points)+1)
                       for subset in combinations(points, n)
                       if len(p := hull(subset)) == n})
    seen = set()
    pairs = choices = 0
    for bottom, top in product(polygons, repeat=2):
        d = Directions(bottom, top)
        solid = Prismatoid(bottom, top, heights[0]**2)
        if d.names != solid.names or d.native != solid.native:
            raise ArithmeticError((bottom, top, "Incorrect face labels"))
        selection = list(trees_for(d, method))
        if not selection or (method == "ties" and choose_petal(d) not in selection):
            raise ArithmeticError("Default choice missing")
        if method == "prescribed" and any(choose_prescribed(d, base) not in selection
                                          for base in (0, 1)):
            raise ArithmeticError("Default prescribed choice missing")
        for tree in selection:
            choices += 1
            if method != "strip" and any((tree.base,i) not in tree.hinges
                                          for i in d.sides if tree.base in d.native[i]):
                raise ArithmeticError("A base edge was cut")
            key = signature(solid, tree)
            if key in seen:
                continue
            for h in heights:
                sample = solid if h == heights[0] else Prismatoid(bottom, top, h*h)
                try:
                    pairs += verify(sample, tree)
                except ArithmeticError:
                    print(bottom, top, h, tree.named(solid))
                    raise
            seen.add(key)
    print(f"{len(polygons)} polygons, {len(polygons)**2} ordered pairs, "
          f"heights {', '.join(map(str, heights))}")
    print(f"{choices} choices of root and direction ({method})")
    print(f"{len(seen)} distinct hulls with hinges up to grid symmetries and cap exchange")
    print(f"{pairs} face pairs verified exactly, including boundary contacts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--method", choices=("petal", "ties", "strip", "prescribed"), default="petal")
    parser.add_argument("--height", type=Fraction, action="append",
                        help="positive rational height, repeatable (default 1)")
    args = parser.parse_args()
    heights = tuple(dict.fromkeys(args.height or [1]))
    if min(heights) <= 0:
        parser.error("heights must be positive")
    run(args.method, heights)
