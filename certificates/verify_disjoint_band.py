"""Disjoint footprints at height 14 for which every complete band hits the top."""

from itertools import combinations

from dyadic import Interval, PRECISION, UNIT
from net import Development, check_hull, det, edges, sub
from verify_band_obstruction import face_edges


BOTTOM = ((-78, -123), (0, -127), (-11, 148))
TOP = ((1, -7), (14, -15), (16, -16), (13, -2), (11, 1), (3, -5))
FACES = ((2, 1, 0), (3, 4, 5, 6, 7, 8),
         (1, 2, 5), (6, 5, 2), (7, 6, 2), (8, 7, 2), (3, 8, 2),
         (2, 0, 3), (4, 3, 0), (5, 4, 0), (0, 1, 5))
LEVELS = (0,) * len(BOTTOM) + (1,) * len(TOP)
RADIUS = UNIT // 2**30


def enclose(value):
    return Interval(value * UNIT - RADIUS, value * UNIT + RADIUS)


def overlap(positions, first, second):
    for owner, other in ((first, second), (second, first)):
        for start, end in edges(FACES[owner]):
            origin = positions[owner][start]
            edge = sub(positions[owner][end], origin)
            if not any(det(edge, sub(positions[other][v], origin)).lo > 0
                       for v in FACES[other]):
                return False
    return True


def verify():
    xy = [(enclose(x), enclose(y)) for x, y in BOTTOM + TOP]
    height = enclose(14)
    height_squared = height * height
    check_hull(xy, LEVELS, FACES, (2, 0, 1, 5))
    assert max(x.hi for x, _ in xy[:3]) < min(x.lo for x, _ in xy[3:])
    bottom, top = map(face_edges, FACES[:2])
    ribs = set.union(*(face_edges(face) for face in FACES[2:])) - top - bottom
    assert len(ribs) == 9 and len(top) == 6

    tested = 0
    for seam in sorted(ribs):
        for hinge in sorted(top):
            cuts = {seam} | (top - {hinge}) | (bottom - {(0, 1)})
            positions = Development(xy, LEVELS, FACES, cuts).develop(height_squared)
            assert any(overlap(positions, 1, face) for face in range(2, len(FACES))), (
                seam, hinge)
            tested += 1

    # Retain every native cap hinge and only the rib common to B1 and A2.
    net = Development(xy, LEVELS, FACES, ribs - {(2, 5)})
    positions = net.develop(height_squared)
    pairs = list(combinations(range(len(FACES)), 2))
    for pair in pairs:
        assert net.separated(positions, pair, False), pair
    print(f"At {PRECISION} fractional bits, certified disjoint footprints, "
          f"top-band overlap in all {tested} seam/hinge choices, and "
          f"{len(pairs)} nonoverlapping face pairs for the B1-A2 bridge. "
          "Every coordinate and the height may vary independently by 2^-30.")


if __name__ == "__main__":
    verify()
