"""Certify a three-face bridge for the prismatoid on two circumscribed nonagons."""

from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import factorial

from dyadic import Interval, PRECISION, UNIT
from net import check_hull, det, develop_tree, edges, sub


BOTTOM = (15, 60, 120, 174, 180, 186, 240, 300, 345)
TOP = (0, 5, 65, 115, 165, 195, 245, 295, 355)
LEVELS = (0,) * 9 + (1,) * 9


def rational(x):
    """Enclose an exact rational in the fixed-point interval format."""
    x = Fraction(x) * UNIT
    return Interval(x.__floor__(), x.__ceil__())


def atan_reciprocal(d):
    total = Fraction(0)
    power = Fraction(1, d)
    k = 0
    while True:
        add = power / (2*k + 1)
        if abs(add) * UNIT < 1:
            other = total + add
            return Interval(rational(min(total, other)).lo,
                            rational(max(total, other)).hi)
        total += add
        power /= -d*d
        k += 1


# Machin's identity and the alternating-series remainder enclose pi.
PI = rational(16)*atan_reciprocal(5) - rational(4)*atan_reciprocal(239)


@lru_cache(None)
def sincos(twice_degrees):
    quadrant, remainder = divmod(twice_degrees % 720, 180)
    x = PI * rational(Fraction(remainder, 360))
    x2 = x*x
    sine = sin_term = x
    cosine = cos_term = rational(1)
    k = 0
    # The Taylor remainder at degree 2k (cos) or 2k+1 (sin) is at
    # most 2^(2k+1)/(2k+1)! for 0 <= x < pi/2 and k >= 1.
    while (1 << (2*k + 1)) * UNIT >= factorial(2*k + 1):
        k += 1
        sin_term = -sin_term*x2*rational(Fraction(1, 2*k*(2*k+1)))
        cos_term = -cos_term*x2*rational(Fraction(1, 2*k*(2*k-1)))
        sine, cosine = sine + sin_term, cosine + cos_term
    error = Interval(-1, 1)
    sine, cosine = sine + error, cosine + error
    return ((sine, cosine), (cosine, -sine),
            (-sine, -cosine), (-cosine, sine))[quadrant]


def footprint(normals, radius, center_x):
    # Vertex i lies between the previous and current supporting normals.
    pts = []
    for a, b in zip(normals[-1:] + normals[:-1], normals):
        if a > b:
            a -= 360
        distance = rational(radius) / sincos(b-a)[1]
        sine, cosine = sincos(a+b)
        pts.append((rational(center_x) + distance*cosine, distance*sine))
    return pts


def geometry():
    xy = footprint(BOTTOM, 1, 0) + footprint(TOP, Fraction(1, 50), Fraction(11, 10))
    faces = [tuple(reversed(range(9))), tuple(range(9, 18))]
    labels = ["B", "A"]
    events = sorted((angle, cap, i) for cap, normals in enumerate((BOTTOM, TOP))
                    for i, angle in enumerate(normals))
    for angle, cap, i in events:
        p, q = 9*cap + i, 9*cap + (i+1) % 9
        other = BOTTOM if cap else TOP
        tip = 9*(1-cap) + bisect_left(other, angle) % 9
        faces.append((q, p, tip) if cap else (p, q, tip))
        labels.append(("A" if cap else "B") + str(angle))
    outline = (5, 6, 7, 8, 17, 9, 10, 11, 1, 2, 3, 4)
    check_hull(xy, LEVELS, faces, outline)
    return xy, faces, labels


def verify_bridge(xy, faces, labels, pairs):
    chain = list(map(labels.index, ("B", "B180", "B186", "A195", "A")))
    hinges = list(zip(chain, chain[1:]))
    for i, label in enumerate(labels):
        if i in chain:
            continue
        parent = "B180" if label == "B174" else label[0]
        hinges.append((labels.index(parent), i))
    net = develop_tree(xy, faces, hinges)
    stats = [0, 0]
    lo, hi = (rational(Fraction(k, 1000)**2) for k in (19, 21))
    net.verify_range(lo.lo, hi.hi, pairs, stats)
    print(f"At {PRECISION} bits, certified {len(pairs)} face pairs throughout "
          f"19/1000 <= h <= 21/1000 ({stats[0]} interval checks).")


def strict_overlap(pos, faces, i, j):
    for p, q in ((i, j), (j, i)):
        for a, b in edges(faces[p]):
            origin = pos[p][a]
            edge = sub(pos[p][b], origin)
            if not any(det(edge, sub(pos[q][c], origin)).lo > 0 for c in faces[q]):
                return False
    return True


def verify_bands(xy, faces, labels, pairs):
    t = rational(Fraction(1, 2500))
    sides = tuple(range(2, len(faces)))
    good, bad = 0, 0
    for seam in range(len(sides)):
        rail = [(sides[j-1], side) for j, side in enumerate(sides) if j != seam]
        for base in (i for i in sides if labels[i][0] == "B"):
            for lid in (i for i in sides if labels[i][0] == "A"):
                net = develop_tree(xy, faces, rail + [(0, base), (1, lid)])
                pos = net.develop(t)
                unresolved = False
                for i, j in pairs:
                    if net.separated(pos, (i, j), False):
                        continue
                    if strict_overlap(pos, faces, i, j):
                        bad += 1
                        break
                    unresolved = True
                else:
                    assert not unresolved, (seam, labels[base], labels[lid])
                    good += 1
                net.coefficients.cache_clear()
                net.axes.cache_clear()
    assert (good, bad) == (1044, 414)
    print(f"At h=1/50, certified {good} complete-band nets and {bad} overlaps.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bands", action="store_true", help="also check every complete band")
    args = parser.parse_args()
    xy, faces, labels = geometry()
    pairs = list(combinations(range(len(faces)), 2))
    verify_bridge(xy, faces, labels, pairs)
    if args.bands:
        verify_bands(xy, faces, labels, pairs)
