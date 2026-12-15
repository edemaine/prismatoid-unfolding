"""Certify the sharp quarter-turn suffix overlap for 0 < h <= 1/4."""

from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations

from dyadic import Interval, UNIT
from net import develop_tree

if not __debug__:
    raise RuntimeError("Run without -O or -OO to enable the certificate checks")


# Footprint coordinates in thousandths, listed counterclockwise.
BOTTOM = ((22000, -15200), (22000, -200), (0, 0),
          (10800, -14400), (11408, -15194))
TOP = ((13500, -2000), (12800, -400), (5000, -5000), (13400, -15600))


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def dot(p, q):
    return p[0]*q[0] + p[1]*q[1]


def det(p, q):
    return p[0]*q[1] - p[1]*q[0]


def side_tests(triangle, point):
    return [det(sub(triangle[(i+1) % 3], v), sub(point, v))
            for i, v in enumerate(triangle)]


def support(poly, n):
    return max(dot(n, v) for v in poly)


def normal_order(u, v):
    # Compare nonzero normals counterclockwise from (1, 0).
    def half(w):
        return int(w[1] < 0 or (w[1] == 0 and w[0] < 0))

    if half(u) != half(v):
        return half(u) - half(v)
    return -det(u, v)


def check_geometry():
    normals = {}
    for cap, poly in (("B", BOTTOM), ("A", TOP)):
        for i, p in enumerate(poly):
            q = poly[(i+1) % len(poly)]
            dx, dy = sub(q, p)
            n = (dy, -dx)
            normals[f"{cap}{i}"] = n
            assert all(dot(n, z) < dot(n, p) for z in poly if z not in (p, q))
            gap = support(TOP, n) - support(BOTTOM, n)
            if cap == "A":
                assert gap < 0
            elif i == 0:
                assert n[1] == 0 and n[0] > 0 and gap == -8500*n[0]
            else:
                assert gap >= 0 or gap**2 < 2000**2 * dot(n, n)
    last = normals["B4"]
    assert support(TOP, last) > support(BOTTOM, last)  # The top protrudes here.
    normals["quarter"] = (0, 1)
    ordered = sorted(normals, key=cmp_to_key(lambda a, b: normal_order(normals[a], normals[b])))
    assert ordered == ["B0", "A0", "B1", "quarter", "A1", "B2", "B3", "A2", "B4", "A3"]
    for name, ray in (("A0", (16, 7)), ("B1", (1, 110)), ("B2", (-4, -3))):
        assert det(normals[name], ray) == 0 and dot(normals[name], ray) > 0
    # Each open event gap has a fixed support pair. The support gap there
    # interpolates its two endpoint values with positive sine weights.
    for name in ordered[:7]:
        n = normals[name]
        assert support(TOP, n) < support(BOTTOM, n)
    assert TOP[0][1] < BOTTOM[1][1]  # Favorable root endpoint.
    for name, a in (("quarter", TOP[1]), ("B2", TOP[2]), ("B3", TOP[2])):
        assert dot(normals[name], a) == support(TOP, normals[name])
    assert dot(normals["quarter"], BOTTOM[2]) == support(BOTTOM, normals["quarter"])

    # Check the data used for the three hinge placements in the (n_R,t_R) frame.
    def in_frame(point):
        return tuple(Fraction(dot(point, w), 5000) for w in ((-4, -3), (3, -4)))

    assert list(map(in_frame, TOP[1:3])) == [(-10, 8), (-1, 7)]
    assert list(map(in_frame, BOTTOM[2:])) == [(0, 0), (0, 18), (-Fraction(1, 100), 19)]
    flat_tip = Fraction(12199, 10001), Fraction(70229, 10001)
    assert side_tests(((0, 0), (10, 8), (1, 7)), flat_tip) == [
        Fraction(k, 10001) for k in (604698, 200, 15164)]


def developed_side_tests(t):
    # t = h^2. The right base triangle puts its upper tip at (u,7).
    # The other upper vertex has squared norm 164+t, inner product
    # 66+t with (u,7), and lies clockwise of it about the pivot.
    exact = Interval.integer
    u = (exact(1) + t).sqrt()
    inner = exact(66) + t
    area = (exact(3844) + exact(82)*t).sqrt()
    denom = exact(50) + t
    other = ((inner*u + exact(7)*area)/denom, (exact(7)*inner - area*u)/denom)
    # The neighboring base face has outward unit normal (100,1)/sqrt(10001)
    # and signed support gap -111/sqrt(10001).
    shift = ((exact(12321) + exact(10001)*t).sqrt() + exact(111))/exact(10001)
    tip = exact(-1) + exact(100)*shift, exact(7) + shift
    return side_tests(((exact(0), exact(0)), other, (u, exact(7))), tip)


def check_earlier_stop():
    # Number the two caps first, then the five lower and four upper faces.
    faces = [(4, 3, 2, 1, 0), (5, 6, 7, 8)]
    for polygon, other, offset, other_offset in (
            (BOTTOM, TOP, 0, len(BOTTOM)), (TOP, BOTTOM, len(BOTTOM), 0)):
        for i, vertex in enumerate(polygon):
            j = (i+1) % len(polygon)
            dx, dy = sub(polygon[j], vertex)
            tip = other_offset + max(range(len(other)), key=lambda k: dot((dy, -dx), other[k]))
            p, q = offset+i, offset+j
            faces.append((q, p, tip) if offset else (p, q, tip))

    # Every lower face stays on B. A0 hinges to the lid and B0.
    # A1, A2 and A3 hinge to B1, B4 and B0 respectively.
    hinges = [(0, i) for i in range(2, 7)] + [(1, 7), (2, 7), (3, 8), (6, 9), (2, 10)]
    xy = [(Interval.integer(x), Interval.integer(y)) for x, y in BOTTOM + TOP]
    net = develop_tree(xy, faces, hinges)
    pairs = list(combinations(range(len(faces)), 2))
    net.verify_range(0, 250**2 * UNIT, pairs, [0, 0])  # Coordinates are in thousandths.
    return len(pairs)


def main():
    check_geometry()
    pending = [(0, UNIT//16)]
    count = 0
    while pending:
        lo, hi = pending.pop()
        if all(test.lo > 0 for test in developed_side_tests(Interval(lo, hi))):
            count += 1
        else:
            mid = (lo + hi)//2
            assert lo < mid < hi, "strict containment failed"
            pending.extend(((lo, mid), (mid, hi)))
    print(f"Verified the support data and strict overlap for 0 < h <= 1/4 "
          f"using {count} intervals in h^2.")
    print(f"The earlier stop separates all {check_earlier_stop()} face pairs on the same interval.")


if __name__ == "__main__":
    main()
