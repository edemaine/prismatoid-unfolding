"""Certify the forced cap-edge cuts and one completion of the same bridge."""
from itertools import combinations

from dyadic import Interval, PRECISION, UNIT
from net import Development, check_hull, check_tall_bound, det, edges, sub

B = ((1, 0), (2, -7), (3, -8), (3, 8))
A = ((-6, 5), (-5, 2), (8, -2), (-6, 6))
# Base indices 0..3 and top indices 4..7 follow the listed cyclic orders.
FACES = ((3, 2, 1, 0), (4, 5, 6, 7),
         (3, 0, 7), (4, 7, 0), (0, 1, 4), (5, 4, 1),
         (1, 2, 5), (6, 5, 2), (2, 3, 6), (7, 6, 3))
LEVELS = (0,) * 4 + (1,) * 4
OUTLINE = (4, 5, 1, 2, 6, 3, 7)
RADIUS = UNIT // 2**19
XY = [tuple(Interval(v * UNIT - RADIUS, v * UNIT + RADIUS) for v in p)
      for p in B + A]
HEIGHT = Interval(UNIT - RADIUS, UNIT + RADIUS)


def make_net(hinges):
    directed = {(a, b): i for i, face in enumerate(FACES) for a, b in edges(face)}
    cuts = {(a, b) for (a, b), i in directed.items()
            if a < b and tuple(sorted((i, directed[b, a]))) not in hinges}
    return Development(XY, LEVELS, FACES, cuts)


def check_interiors(placements, cap, triangle, tip):
    for a, b in edges(FACES[cap]):
        p, q = placements[cap][a], placements[cap][b]
        sign = det(sub(q, p), sub(placements[triangle][tip], p))
        assert sign.lo > 0


def verify():
    check_hull(XY, LEVELS, FACES, OUTLINE)
    # Transverse crossings of the two projected polygons, even after perturbation.
    def turn(a, b, c):
        return det(sub(XY[b], XY[a]), sub(XY[c], XY[a]))
    assert turn(2, 3, 5).lo > 0 and turn(2, 3, 6).hi < 0
    assert turn(5, 6, 2).hi < 0 and turn(5, 6, 3).lo > 0
    # Retain the four-face bridge 0--4--5--1.
    common = {(0, 4), (4, 5), (1, 5), (0, 2), (1, 7), (0, 8), (1, 9)}
    native = make_net(common | {(1, 3), (0, 6)})
    positions = native.develop(HEIGHT * HEIGHT)
    check_interiors(positions, 1, 6, 5)
    check_interiors(positions, 0, 3, 0)

    # Join the two offending triangles across the other sides of the bridge.
    completed = make_net(common | {(3, 4), (5, 6)})
    positions = completed.develop(HEIGHT * HEIGHT)
    pairs = list(combinations(range(len(FACES)), 2))
    for pair in pairs:
        assert completed.separated(positions, pair, False), pair

    # With the same bridge, use this completion through h=16. The
    # independent variable in verify_range is t=h*h, including the
    # right-hand limit at zero handled by exact labels and derivatives.
    small_counts = [0, 0]
    endpoints = [0] + [UNIT * 2**p for p in range(9)]
    for lo, hi in zip(endpoints, endpoints[1:]):
        completed.verify_range(lo, hi, pairs, small_counts)

    # Beyond h=16 keep every B hinge, with D on C as before. Verify
    # through h=1024 and then apply Section 4 of edge-unfolding.tex.
    petal = make_net({(0, 2), (0, 4), (0, 6), (0, 8), (1, 5),
                      (3, 4), (4, 5), (6, 7), (8, 9)})
    large_counts = [0, 0]
    for p in range(8, 20):
        petal.verify_range(UNIT * 2**p, UNIT * 2**(p+1), pairs, large_counts)
    check_tall_bound(XY, FACES, perimeter_bound=34, diameter_bound=17,
                     turn_reciprocal=5, height_cutoff=1024)
    print(f'At {PRECISION} fractional bits, certified both forced cuts near '
          f'h=1 and the same bridge at every h>0 across the coordinate box. '
          f'Checked all {len(pairs)} face pairs with {small_counts[0]} and '
          f'{large_counts[0]} interval evaluations, plus the tall-petal bound.')


if __name__ == '__main__':
    verify()
