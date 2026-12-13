"""Check physical facets, cuts and exact developments, including lower-dimensional caps.

Input ranges over all pairs of point sets on the 3 by 3 grid up to taking
planar hulls. By default one or both hulls must be a point or a segment.
Use --all to include two polygons. Heights are positive rational numbers.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from exact_development import edges
from unfold_prismatoid import (
    Directions, choose_petal, choose_prescribed, convex_hull,
    development_input, physical_edges, verify,
)
from verify_prismatoid_grid import signature


def supporting_faces(bottom, top):
    """Enumerate supporting planes from triples, independently of the normal sweep.

    The grid is integral. Use height one, since vertical scaling preserves
    the face lattice. An empty answer signals lack of affine dimension.
    """
    xyz = tuple((x, y, z) for z, cap in enumerate((bottom, top)) for x, y in cap)
    faces = set()
    for (a, b, c), (d, e, f), (p, q, r) in combinations(xyz, 3):
        u, v, w = d-a, e-b, f-c
        x, y, z = p-a, q-b, r-c
        i, j, k = v*z-w*y, w*x-u*z, u*y-v*x
        if not (i or j or k):
            continue
        values = [i*(x-a)+j*(y-b)+k*(z-c) for x, y, z in xyz]
        lo, hi = min(values), max(values)
        if lo == hi:
            return set()
        if lo == 0 or hi == 0:
            faces.add(frozenset(m for m, val in enumerate(values) if val == 0))
    return faces


def check_facets(d, expected):
    if len(d.facets) != len(expected) or {frozenset(d.faces[i]) for i in d.facets} != expected:
        raise ArithmeticError("Supporting plane mismatch")
    dual = {}
    for i, j in combinations(d.facets, 2):
        common = frozenset(d.faces[i]).intersection(d.faces[j])
        if len(common) == 2:
            dual[frozenset((i, j))] = common
        elif len(common) > 2:
            raise ArithmeticError("Facets share too many corners")
    all_edges = set(dual.values())
    directed = Counter(e for i in d.facets for e in edges(d.faces[i]))
    if (len(directed) != 2*len(all_edges) or
            any(v != 1 or directed[b, a] != 1 or frozenset((a, b)) not in all_edges
                for (a, b), v in directed.items())):
        raise ArithmeticError("Facet boundary mismatch")
    return dual


def check_cuts(d, tree, dual):
    n = sum(map(len, d.caps))
    answer = physical_edges(d, tree, list(range(n)))
    cuts = list(map(frozenset, answer["cuts"]))
    saved = list(map(frozenset, answer["uncut"]))
    if saved != [dual[frozenset(link)] for link in tree.hinges]:
        raise ArithmeticError("Wrong physical hinge")
    if len(cuts) != n-1 or Counter(cuts + saved) != Counter(dual.values()):
        raise ArithmeticError("Cuts and hinges must partition the polyhedron edges")
    group = list(range(n))
    for a, b in cuts:
        x, y = group[a], group[b]
        if x == y:
            raise ArithmeticError("Cycle in cut tree")
        group = [x if i == y else i for i in group]
    if len(set(group)) != 1:
        raise ArithmeticError("Cut tree does not span")
    if d.bases:
        if any(frozenset(edge) in cuts for edge in edges(d.faces[tree.base])):
            raise ArithmeticError("Base edge cut")
        if any(sum(v in cut for cut in cuts) != 1 for v in d.faces[tree.base]):
            raise ArithmeticError("A base vertex is not a leaf")
        if len(d.bases) == 2:
            lid = d.faces[1-tree.base]
            if sum(frozenset(edge) in cuts for edge in edges(lid)) != len(lid)-1:
                raise ArithmeticError("Wrong lid path")


def test(heights, both):
    grid = tuple(product(range(3), repeat=2))
    hulls = sorted({tuple((int(x), int(y)) for x, y in convex_hull(subset))
                    for size in range(1, len(grid)+1) for subset in combinations(grid, size)})
    if len(hulls) != 213 or sum(len(h) > 2 for h in hulls) != 168:
        raise ArithmeticError("Incorrect grid hull enumeration")
    seen, counts = set(), Counter()
    pairs = 0
    for bottom, top in product(hulls, repeat=2):
        if not both and min(len(bottom), len(top)) > 2:
            continue
        expected = supporting_faces(bottom, top)
        try:
            d = Directions(bottom, top)
        except ValueError:
            if expected:
                raise
            counts["flat"] += 1
            continue
        dual = check_facets(d, expected)
        if len(d.bases) == 2:
            trees = (choose_prescribed(d, 0), choose_prescribed(d, 1))
        else:
            trees = (choose_petal(d),)
        for tree in trees:
            counts[tree.case] += 1
            check_cuts(d, tree, dual)
            solid, compact = development_input(d, tree, heights[0]**2)
            key = signature(solid, compact)
            if key in seen:
                continue
            seen.add(key)
            for h in heights:
                try:
                    sample = (solid, compact) if h == heights[0] else development_input(d, tree, h*h)
                    pairs += verify(*sample)
                except ArithmeticError:
                    print(bottom, top, h, tree.named(d))
                    raise
    print(f"{len(hulls)} grid hulls, heights {', '.join(map(str, heights))}")
    print("Flat inputs rejected and trees checked by case", dict(sorted(counts.items())))
    print(f"{len(seen)} distinct solids with hinges up to grid symmetries and level exchange")
    print(f"{pairs} face pairs verified exactly, including boundary contacts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="include polygon pairs, both bases")
    parser.add_argument("--height", type=Fraction, action="append",
                        help="positive rational height, repeatable (default 1)")
    args = parser.parse_args()
    heights = tuple(dict.fromkeys(args.height or [1]))
    if min(heights) <= 0:
        parser.error("heights must be positive")
    test(heights, args.all)

