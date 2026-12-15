"""Certify a common edge unfolding for a neighborhood of the decagon.

Run with Python 3.8 or later: python verify_decagon.py (standard library only).
The 40 planar coordinates may each vary independently by up to 2**-14.
The height parameter is t=h*h. For t in [0,128**2] the script checks
all face pairs by separating axes. For larger h it checks the hypotheses
of the replacement bound in Section 4 of edge-unfolding.tex. No samples or
floating-point signs are used to certify a separation.
"""

from dyadic import Interval, UNIT, PRECISION
from net import Development, check_hull, check_tall_bound, edges

Q = Interval.integer


def footprint():
    # tau=2 cos(pi/10), with tau**4-5*tau**2+5=0.
    tau = ((Q(5) + Q(5).sqrt()) / Q(2)).sqrt()
    cosine = (tau * tau - Q(2)) / Q(2)
    sine = (tau * tau * tau - Q(3) * tau) / Q(2)
    vertices = [(Q(1), Q(0))]
    for _ in range(9):
        x, y = vertices[-1]
        vertices.append((cosine * x - sine * y, sine * x + cosine * y))
    inner = [
        tuple((Q(74) * vertices[i][j] + Q(25) * vertices[i-1][j]
               + vertices[(i+1) % 10][j]) / Q(100) for j in range(2))
        for i in range(10)
    ]
    radius = UNIT // 2**14
    return [tuple(Interval(x.lo-radius, x.hi+radius) for x in p)
            for p in vertices + inner]


XY = footprint()
LEVEL = [i % 2 for i in range(10)] + [1 - i % 2 for i in range(10)]


def cap(level):
    return tuple(i if LEVEL[i] == level else i + 10 for i in range(10))


FACES = [cap(0)[::-1], cap(1)]
for i in range(10):
    for sign in (-1, 1):
        face = (i, i + 10, (i + sign) % 10)
        FACES.append(face if (i % 2 == 0) == (sign < 0) else face[::-1])


if __name__ == "__main__":
    cuts = {tuple(sorted((i, i + 10))) for i in range(10)}
    cuts.update(tuple(sorted(p)) for p in edges(cap(1)) if set(p) != {1, 10})
    check_hull(XY, LEVEL, FACES, tuple(range(10)))
    check_tall_bound(XY, FACES, perimeter_bound=7, diameter_bound=3,
                     turn_reciprocal=3, height_cutoff=128)
    pairs, evaluations, depth = Development(XY, LEVEL, FACES, cuts).verify_heights(-15, 14)
    print(f"At {PRECISION} bits, verified {pairs} face pairs for "
          f"all coordinate perturbations up to 2**-14 and 0 < h <= 128 "
          f"using {evaluations} interval evaluations (maximum depth {depth}).")
    print("The tall-prismatoid bound covers h >= 128.")
