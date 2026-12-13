"""An integer-coordinate prismatoid with no complete band unfolding at h=15.

The same coordinates admit a single petal tree at every positive height.
Run with Python 3.8 or later and no third-party packages.
"""

from itertools import combinations

from dyadic import Interval, PRECISION, UNIT
from net import Development, check_hull, check_tall_bound, det, edges, sub


A = ((100, 0), (27, 47), (-50, 87), (-55, 0), (-50, -87), (27, -47))
B = ((292, -13), (134, 96), (-35, 187), (-49, -4), (-45, -196), (128, -113))
RADIUS = UNIT // 2**25
XY = [tuple(Interval(x*UNIT - RADIUS, x*UNIT + RADIUS) for x in point)
      for point in A + B]
LEVELS = [1] * 6 + [0] * 6
# a_i has index i, b_i index 6+i. B is the bottom root in development.
FACES = [(11, 10, 9, 8, 7, 6), (0, 1, 2, 3, 4, 5),
         (0, 6, 7), (1, 0, 7), (1, 7, 8), (2, 1, 8), (2, 8, 9),
         (3, 2, 9), (3, 9, 10), (4, 3, 10), (4, 10, 11), (5, 4, 11),
         (5, 11, 6), (0, 5, 6)]


def face_edges(face):
    return {tuple(sorted(e)) for e in edges(face)}


def interiors_overlap(pos, i, j):
    # Convex-polygon separating axis theorem: exclude every weak edge
    # separator. A strict positive determinant puts a vertex on the
    # interior side of that directed side of a CCW polygon.
    for p, q in ((i, j), (j, i)):
        for a, b in edges(FACES[p]):
            origin = pos[p][a]
            edge = sub(pos[p][b], origin)
            if not any(det(edge, sub(pos[q][v], origin)).lo > 0 for v in FACES[q]):
                return False
    return True


def verify_obstruction():
    top = face_edges(FACES[1])
    bottom = face_edges(FACES[0])
    ribs = set.union(*(face_edges(f) for f in FACES[2:])) - top - bottom
    assert len(ribs) == 12 and len(top) == 6
    # The bottom attachment only fixes planar coordinates for the band.
    # Its choice leaves the relative positions of the band and A unchanged.
    bottom_cuts = bottom - {(6, 7)}
    checked = 0
    for rib in sorted(ribs):
        for attachment in sorted(top):
            cuts = {rib} | (top - {attachment}) | bottom_cuts
            pos = Development(XY, LEVELS, FACES, cuts).develop(Interval.integer(15**2))
            assert any(interiors_overlap(pos, 1, j) for j in range(2, len(FACES))), (
                rib, attachment)
            checked += 1
    return checked


if __name__ == "__main__":
    check_hull(XY, LEVELS, FACES, (3, 10, 11, 6, 7, 8, 2))
    for a, b, c in combinations(XY, 3):
        area = det(sub(b, a), sub(c, a))
        assert area.lo > 0 or area.hi < 0
    checked = verify_obstruction()
    print(f"At {PRECISION} bits and throughout the 2**-25 coordinate box, "
          f"certified strict interior overlap of A with a lateral triangle "
          f"in each of {checked} band placements at h=15.")
    # Each B vertex has one cut lateral edge. A is hinged only along a0-a1.
    cuts = face_edges(FACES[1]) - {(0, 1)}
    cuts.update((i, 6+i) for i in range(1, 6))
    cuts.add((5, 6))
    check_tall_bound(XY, FACES, perimeter_bound=522, diameter_bound=450,
                     turn_reciprocal=11, height_cutoff=65536)
    pairs, evaluations, depth = Development(XY, LEVELS, FACES, cuts).verify_heights(0, 32)
    print(f"Certified the petal tree for {pairs} face pairs and 0 < h <= 65536 "
          f"using {evaluations} interval evaluations (maximum depth {depth}).")
    print("The tall-prismatoid bound covers h >= 65536.")
