"""Unfold a prismatoid given only rational vertices in Euclidean three-space.

Run python unfold_vertices.py [file.json] [--order] [--check]. The input
object must contain "vertices", a list of triples, and may give a "normal"
pointing from level B to level A. Without a normal the program finds all
possible parallel plane pairs, preferring a pair with two polygonal caps.
"""

import argparse
from dataclasses import replace
from fractions import Fraction
from itertools import product
import json
from math import gcd, lcm
import sys

from exact_development import Prismatoid, Radical
from unfold_prismatoid import (
    Directions, choose_petal, choose_prescribed, convex_hull,
    incident_edges, opening_order, physical_edges, verify,
)


def triple(v):
    x, y, z = v
    return tuple(Fraction(str(t)) for t in (x, y, z))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def primitive(v):
    """Scale a nonzero rational vector to a primitive integer vector."""
    if not any(v):
        raise ValueError("Expected a nonzero plane normal")
    m = lcm(*(x.denominator for x in v))
    w = tuple(int(m*x) for x in v)
    g = gcd(*w)
    return tuple(x//g for x in w)


def plane_normals(points, normal=None):
    """All possible normals up to sign, using only seven tests of the input."""
    if not points:
        raise ValueError("Expected spatial vertices")
    delta = [sub(p, points[0]) for p in points]
    try:
        u = next(p for p in delta if any(p))
        v = next(p for p in delta if any(cross(u, p)))
        w = next(p for p in delta if dot(cross(u, v), p))
    except StopIteration:
        raise ValueError("The vertices must span three-space") from None
    if normal is not None:
        n = primitive(triple(normal))
        if len({dot(n, p) for p in points}) != 2:
            raise ValueError("The given normal must define exactly two levels")
        return [n]
    dual = (cross(v, w), cross(w, u), cross(u, v))
    det = dot(dual[0], u)
    candidates = []
    for mask in product((0, 1), repeat=3):
        if not any(mask):
            continue
        # Up to scale this is the unique affine height function that is
        # zero at the first point and takes the three prescribed values.
        n = tuple(dot(mask, column) for column in zip(*dual))
        if all(dot(n, p) in (0, det) for p in delta):
            n = primitive(n)
            if next(x for x in reversed(n) if x) < 0:
                n = tuple(-x for x in n)
            candidates.append(n)
    if not candidates:
        raise ValueError("The input points do not lie on two parallel planes")
    return candidates


def project(points, n):
    """An orientation-preserving rational chart with metric proportional to diag(1, D)."""
    u = (-n[1], n[0], 0) if n[0] or n[1] else (1, 0, 0)
    v = cross(n, u)
    D = dot(n, n)
    c, d = sorted({dot(n, p) for p in points})
    charts = ({}, {})
    for i, p in enumerate(points):
        coords = (dot(p, u), Fraction(dot(p, v), D))
        charts[int(dot(n, p) == d)].setdefault(coords, i)
    caps = tuple(convex_hull(chart) for chart in charts)
    ids = [[chart[q] for q in cap] for chart, cap in zip(charts, caps)]
    return Directions(*caps, metric=D), ids, (c, d)


class SpatialSolid:
    """Use the input points themselves for the independent metric check."""
    attach = Prismatoid.attach

    def __init__(self, d, points, ids):
        self.points = [points[i] for i in ids[0]+ids[1]]
        self.faces = [d.faces[i] for i in d.facets]
        self.names = [d.names[i] for i in d.facets]
        self.hinges = incident_edges(self.faces, range(len(self.faces)))
        for face in self.faces:
            a, b, c = (self.points[i] for i in face[:3])
            n = cross(sub(b, a), sub(c, a))
            if not any(n):
                raise ArithmeticError("Flat face")
            values = [dot(n, sub(p, a)) for p in self.points]
            if max(values) > 0 or {i for i, v in enumerate(values) if v == 0} != set(face):
                raise ArithmeticError("Facet does not match its supporting plane")

    def coefficients(self, a, b, c):
        p, q, r = (self.points[i] for i in (a, b, c))
        u, v = sub(q, p), sub(r, p)
        norm = dot(u, u)
        n = cross(u, v)
        return dot(u, v)/norm, Radical.sqrt(dot(n, n)).scale(1/norm)

    def root(self):
        a, b, *rest = self.faces[0]
        u = sub(self.points[b], self.points[a])
        length = Radical.sqrt(dot(u, u))
        zero = Radical.rational(Fraction(0))
        position = {a: (zero, zero), b: (length, zero)}
        for v in rest:
            along, across = self.coefficients(a, b, v)
            position[v] = (length.scale(along), across * length)
        return position


def unfold(vertices, normal=None, *, base=None, every=False, order=False, check=False):
    """Return one solution, or a list with one for each admissible pair of planes."""
    points = tuple(triple(p) for p in vertices)
    planes = []
    for n in plane_normals(points, normal):
        d, ids, levels = project(points, n)
        if base is None or base in d.bases:
            planes.append((n, d, ids, levels))
    if not planes:
        raise ValueError("The prescribed base must be a polygon")
    # Prefer two true polygonal sections, then a more balanced split.
    planes.sort(key=lambda item: (-len(item[1].bases), -min(map(len, item[2])), item[0]))
    answers = []
    for n, d, ids, (lo, hi) in planes:
        tree = choose_petal(d) if base is None else choose_prescribed(d, base)
        labels = [["v"+str(i) for i in cap] for cap in ids]
        names = labels[0]+labels[1]
        answer = dict(normal=n, levels=[str(lo), str(hi)],
                      height_squared=str((hi-lo)**2/dot(n, n)), hulls=dict(zip("BA", labels)),
                      **tree.named(d), **physical_edges(d, tree, names))
        if order:
            answer["opening"] = opening_order(d, tree, names)
        if check:
            solid = SpatialSolid(d, points, ids)
            index = {face: i for i, face in enumerate(d.facets)}
            compact = replace(tree, base=index[tree.base], root=index[tree.root],
                              lid_face=index.get(tree.lid_face),
                              hinges=tuple((index[i], index[j]) for i, j in tree.hinges))
            answer["verified_pairs"] = verify(solid, compact)
        if not every:
            return answer
        answers.append(answer)
    return answers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=argparse.FileType("r"), nargs="?", default=sys.stdin)
    parser.add_argument("--base", choices=("B", "A"), help="require this polygonal cap as base")
    parser.add_argument("--all", action="store_true", help="one answer per compatible pair of planes")
    parser.add_argument("--check", action="store_true", help="verify the final net using the input triples")
    parser.add_argument("--order", action="store_true", help="include the one-hinge opening order")
    args = parser.parse_args()
    try:
        data = json.load(args.input, parse_float=Fraction)
        result = unfold(data["vertices"], data.get("normal"),
                        base="BA".index(args.base) if args.base else None,
                        every=args.all, order=args.order, check=args.check)
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(f"invalid input ({error})")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

