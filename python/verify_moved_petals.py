"""Check strict overlap of a moved base triangle and a one-hinge repair."""

from itertools import combinations

from dyadic import Interval, UNIT
from net import Q, check_hull, det, develop_tree, edges, sub


BOTTOM = ((0, -1), (0, 1), (-6, 20), (-9, 28), (-18, 27),
          (-18, -27), (-9, -28), (-6, -20))
UPPER_HALF = ((-22, 0), (-23, 3), (-33, 29), (-36, 30), (-40, 27), (-43, 0))
TOP = UPPER_HALF + tuple((x, -y) for x, y in UPPER_HALF[-2:0:-1])
LABELS = ("B", "A", "B0", "B1", "A0", "B2", "A1", "A2", "B3", "A3",
          "A4", "B4", "A5", "A6", "B5", "A7", "A8", "B6", "A9", "B7")
FACES = ((7, 6, 5, 4, 3, 2, 1, 0), tuple(range(8, 18)),
         (0, 1, 8), (1, 2, 8), (9, 8, 2), (2, 3, 9), (10, 9, 3),
         (11, 10, 3), (3, 4, 11), (12, 11, 4), (13, 12, 4), (4, 5, 13),
         (14, 13, 5), (15, 14, 5), (5, 6, 15), (16, 15, 6), (17, 16, 6),
         (6, 7, 17), (8, 17, 7), (7, 0, 8))
LEVELS = (0,) * len(BOTTOM) + (1,) * len(TOP)


def check_support_minimum():
    # Compare each signed record with -22 before normalizing the integer normal.
    def support(polygon, nx, ny):
        return max(nx*x + ny*y for x, y in polygon)

    for polygon, sign in ((BOTTOM, 1), (TOP, -1)):
        for i, ((x, y), (xx, yy)) in enumerate(edges(polygon)):
            nx, ny = yy-y, x-xx
            record = sign*(support(TOP, nx, ny) - support(BOTTOM, nx, ny))
            if polygon is BOTTOM and i == 0:
                assert (nx, ny, record) == (2, 0, -44)
            else:
                assert record >= 0 or record**2 < 22**2 * (nx*nx + ny*ny)
            px, py = polygon[i-1]
            assert (x-px)*(xx-x) + (y-py)*(yy-y) > 0  # strictly obtuse corner
    assert max(x for x, y in TOP) < min(x for x, y in BOTTOM)


def tree(xy, repaired):
    # Keep the prescribed three-face bridge and the semicircle fan splits.
    parent = {"A": "A0", "A0": "B1", "B1": "B0",
              "A1": "B2", "A2": "A1", "A3": "B3", "A4": "A3",
              "A5": "A6", "A6": "B5", "A7": "A8", "A8": "B6", "A9": "B7"}
    if repaired:
        parent["B2"] = "A0"
    hinges = [(LABELS.index(parent.get(label, "B")), i)
              for i, label in enumerate(LABELS) if i]
    return develop_tree(xy, FACES, hinges)


def certify_containment(net, height_bound, witness, faces):
    stack = [(0, height_bound**2 * UNIT)]
    while stack:
        lo, hi = stack.pop()
        pos = net.develop(Interval(lo, hi))
        point = witness(pos)
        good = True
        for face in faces:
            f = LABELS.index(face)
            for a, b in edges(FACES[f]):
                p = pos[f][a]
                if det(sub(pos[f][b], p), sub(point, p)).lo <= 0:
                    good = False
        if not good:
            mid = (lo+hi)//2
            assert lo < mid < hi, "witness failed strict containment"
            stack.extend(((lo, mid), (mid, hi)))


def rib_midpoint(pos):
    # B2's left rib joins b2 to a1. Every point strictly inside B1 gives
    # strict overlap with any nondegenerate face incident to this rib.
    points = pos[LABELS.index("B2")]
    return tuple((x+y)/Q(2) for x, y in zip(points[2], points[9]))


def main():
    xy = [(Q(x), Q(y)) for x, y in BOTTOM + TOP]
    check_hull(xy, LEVELS, FACES, (13, 14, 15, 6, 7, 0, 1, 2, 3, 11, 12))
    check_support_minimum()
    native = tree(xy, False)
    root = native.develop(Q(1))[LABELS.index("B0")][len(BOTTOM)]
    # The root altitude at h=1 is sqrt(22^2+1), strictly above its flat value.
    squared_altitude = root[0]*root[0]
    assert root[0].lo > 22*UNIT and squared_altitude.lo <= 485*UNIT <= squared_altitude.hi
    # In net.py the base is reflected in the horizontal axis.
    point = (Q(6), Interval(-39*UNIT//2, -39*UNIT//2))
    certify_containment(native, 8, lambda pos: point, ("B1", "B2"))
    print("For 0 < h <= 8, (6, 39/2) is strictly inside moved B1 and native B2."
          " Reflection gives the reverse walk.")
    certify_containment(native, 4, rib_midpoint, ("B1",))
    print("The midpoint of the native B2 rib is strictly inside B1 for 0 <= h <= 4.")
    net = tree(xy, True)
    pairs = list(combinations(range(len(FACES)), 2))
    net.verify_range(0, 16*UNIT, pairs, [0, 0])
    print(f"Reattaching B2 to A0 separates all {len(pairs)} face pairs for 0 < h <= 4.")


if __name__ == "__main__":
    main()
