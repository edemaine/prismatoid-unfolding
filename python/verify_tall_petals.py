"""Exact witness above the published tall-prismatoid threshold.

The first check uses only integer square roots and rational arithmetic.
A separate development checks every petal tree for both bases. Further
examples check cancellation within a petal and the sharp small-turn limit.
Run python verify_tall_petals.py without -O.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


BOTTOM = ((310, -180), (310, 180), (0, 0))
TOP = ((2, 0), (6, -1), (10, 0))
HEIGHT = 400
POINT = (F(24, 25), F(73, 100))  # origin at the developed tip (810, 0)
LINKS = (("B", "B0"), ("B", "B1"), ("B", "B2"),
         ("B0", "A1"), ("A1", "A0"), ("B0", "A2"), ("A0", "A"))
# Nearest 0.00001 to a1 and a0 on the hinge, a2 on the lid, a0 in A2.
CENTERS = ((304197, -278324), (656798, -492035), (93648, 76174), (648595, 468320))


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def sub(p, q):
    return p[0]-q[0], p[1]-q[1]


def dot(p, q):
    return p[0]*q[0]+p[1]*q[1]


def det(p, q):
    return p[0]*q[1]-p[1]*q[0]


def orientation(p, q, r):
    return det(sub(q, p), sub(r, p))


def edges(poly):
    return zip(poly, poly[1:]+poly[:1])


def supports():
    # Opposite supporting vertices are exactly the third vertices of
    # the six side triangles. The lid projects strictly inside the base.
    for cap, other, tips in [(BOTTOM, TOP, (2, 0, 0)), (TOP, BOTTOM, (0, 0, 1))]:
        for (p, q), tip in zip(edges(cap), tips):
            scores = [orientation(p, q, v) for v in other]
            require(scores.count(min(scores)) == 1 and scores.index(min(scores)) == tip, "support")
            if cap == BOTTOM:
                require(min(scores) > 0, "nesting")
    for p, q in combinations(BOTTOM+TOP, 2):
        require(dot(sub(p, q), sub(p, q)) <= 360**2, "diameter")
    for i, q in enumerate(BOTTOM):
        u, v = sub(q, BOTTOM[i-1]), sub(BOTTOM[(i+1)%3], q)
        require(dot(u, v) < 0 and 10000*dot(u, v)**2 > 49**2*dot(u, u)*dot(v, v), "cosine")
    # cos(turn) < -49/100 < 1-2+2/3-4/45 < cos(2). Also pi < 22/7.
    require(-F(49, 100) < 1-2+F(2, 3)-F(4, 45), "angle")
    require(17 < F(25, 6)**2, "perimeter")
    upper = 360+3*F(22, 7)*(8+2*F(25, 6))/4
    require(upper < HEIGHT, "published threshold")
    print("Six supports, strict nesting, published threshold <", upper, "<", HEIGHT)


def combinations_of_roots():
    # Rational corner bounds for the three radicals in the direct placement.
    def enclose(k):
        scale = 10**8
        n = isqrt(k*scale**2)
        return F(n, scale), F(n+1, scale)
    return product(*(enclose(k) for k in (3760400, 2889744, 12313600)))


def combine(p, a, b, denominator):
    """(a p + b Jp) / denominator."""
    return (F(a*p[0]-b*p[1], denominator), F(a*p[1]+b*p[0], denominator))


def direct():
    p, q = (-500, -180), (-500, 180)
    require(300**2+HEIGHT**2 == 500**2 and dot(p, p) == dot(q, q) == 282400, "base development")
    require(17*282400-1020**2 == 3760400 and 64*282400-2400**2 == 12313600, "first two hinges")
    require(282400+17+2*1020 == 284457 and 17*284457-1395**2 == 2889744, "last rib")
    # Every expression is affine in each radical separately. Denominators
    # are exact squared lengths, held fixed over the enclosing boxes.
    unit = 100000
    for l, m, n in combinations_of_roots():
        x = combine(p, -1020, l, 282400)
        w = combine(sub(p, x), -1395, m, 284457)
        y = tuple(a+b for a, b in zip(x, w))
        z = tuple(a+b for a, b in zip(x, combine(w, -15, 8, 17)))
        v = combine(q, -2400, -n, 282400)
        for point, center in zip((x, y, z, v), CENTERS):
            require(all(abs(r*unit-c) < 1 for r, c in zip(point, center)), "coordinate box")

    # The orientation is affine in either endpoint with the other fixed.
    def box(center):
        return [(F(center[0]+i, unit), F(center[1]+j, unit)) for i, j in product((-1, 1), repeat=2)]
    x, y, z, v = map(box, CENTERS)
    margins = [min(orientation(a, b, POINT) for a, b in product(lft, rgt))
               for cycle in ((y, z, x), ([(0, 0)], v, [q])) for lft, rgt in edges(cycle)]
    require(min(margins) > F(1, 100), "common interior point")
    print("Six strict determinants > 1/100 at (24/25, 73/100), minimum box bound", min(margins))


def enumerate_petals():
    from exact_development import Prismatoid, Radical, overlaps
    from open_petal import petal_trees
    from unfold_prismatoid import Directions, choose_prescribed, develop, verify

    d = Directions(BOTTOM, TOP)
    cycle = tuple(edges(tuple(d.sides)))
    ix = d.names.index
    given = {frozenset((ix(i), ix(j))) for i, j in LINKS}
    # c_* D < 537 for this bottom. The other term is below 385.
    require(F(3, 2) < (F(537, 360)**2-1)**2, "new coefficient")
    for base, height in [(0, 400), (0, 537), (0, 648), (1, 400), (1, 9000)]:
        lid = 1-base
        solid = Prismatoid(BOTTOM, TOP, height**2)
        require(solid.names == d.names, "independent face labels")
        fixed = tuple((base, i) for i in d.sides if base in d.native[i])
        good, bad, named = 0, 0, 0
        for keep in combinations(cycle, len(d.facets)-2-len(fixed)):
            for carrier in (i for i in d.sides if lid in d.native[i]):
                links = fixed + keep + ((lid, carrier),)
                try:
                    tree, = petal_trees(d, base, links)
                except ValueError as err:
                    if str(err) == "Disconnected face graph":
                        continue
                    raise
                polys = develop(solid, tree)
                hits = [(i, j) for i, j in combinations(range(len(polys)), 2)
                        if overlaps(polys[i], polys[j])]
                if hits:
                    bad += 1
                else:
                    verify(solid, tree)
                    good += 1
                if set(map(frozenset, links)) == given:
                    named += 1
                    if height == 400:
                        require(hits == [(1, ix("A2"))], "overlap pattern")
                        # This development reflects y. Translate the exact witness.
                        point = (Radical.rational(810+POINT[0]), Radical.rational(-POINT[1]))
                        for poly in (polys[1], polys[ix("A2")]):
                            for p, q in edges(poly):
                                gap = orientation(p, q, point)-Radical.rational(F(1, 100))
                                require(gap.sign() > 0, "independent point test")
        require(named == int(base == 0), "missing witness tree")
        require(good+bad == 18 and bad == int(base == 0 and height == 400), "enumeration")
        verify(solid, choose_prescribed(d, base))
        print("Base", "BA"[base], "height", height, "nets", good, "overlaps", bad)


def threshold():
    """Enclose the exact transition by two signs. Uniqueness is analytic."""
    from exact_development import Prismatoid, overlaps
    from open_petal import petal_trees
    from unfold_prismatoid import Directions, develop, verify

    d = Directions(BOTTOM, TOP)
    ix = d.names.index
    tree, = petal_trees(d, 0, tuple((ix(i), ix(j)) for i, j in LINKS))
    lo, hi = "420.0415924923", "420.0415924924"
    for h, sign in [(lo, 1), (hi, -1)]:
        solid = Prismatoid(BOTTOM, TOP, F(h)**2)
        polys = develop(solid, tree)
        target = ix("A2")
        side = dict(zip(solid.faces[target], polys[target]))
        lid = dict(zip(solid.faces[1], polys[1]))
        # Tip e and z are the two copies of a2 (vertex 5). v is a0
        # on the target (vertex 3). Reverse orientation in this frame.
        e, z, v = side[5], lid[5], side[3]
        require(orientation(e, z, v).sign() == sign, "critical height")
        if sign == 1:
            for a, b in edges(polys[target]):
                require(orientation(a, b, z).sign() > 0, "strictly inside A2")
            require(overlaps(polys[1], polys[target]), "expected overlap")
        else:
            require(verify(solid, tree) == 28, "above transition")
    print(lo, "< critical height <", hi, "(exact opposite signs)")


def compensation():
    """A negative summand in the lid comparison at a certified height."""
    from exact_development import Prismatoid, Radical
    from open_petal import petal_trees
    from unfold_prismatoid import Directions, develop, verify

    top = ((2, 0), (6, -2), (11, -4), (19, 0), (11, 4))
    h = 540
    # D = 360, Delta > 2 as above. Perimeter < 40 and c_* < 3/2.
    for p, q in edges(BOTTOM):
        require(all(orientation(p, q, v) > 0 for v in top), "pentagon nesting")
    edges_a = [sub(q, p) for p, q in edges(top)]
    for e, upper in zip(edges_a, (5, 6, 9, 9, 10)):
        require(dot(e, e) < upper**2, "pentagon perimeter")
    require((2*360+3*40) < 2*h and F(3, 2) < (F(h, 360)**2-1)**2, "height")
    d = Directions(BOTTOM, top)
    ix = d.names.index
    chain = ("A0", "A1", "A2", "B0", "A3", "A4")
    names = (("B", "B0"), ("B", "B1"), ("B", "B2"), ("A", "A0")) + tuple(zip(chain, chain[1:]))
    tree, = petal_trees(d, 0, tuple((ix(i), ix(j)) for i, j in names))
    solid = Prismatoid(BOTTOM, top, h*h)
    require(solid.names == d.names, "pentagon labels")
    pairs = verify(solid, tree)
    polygons = develop(solid, tree)
    u = []
    for i in range(5):
        j = ix("A"+str(i))
        xy = dict(zip(solid.faces[j], polygons[j]))
        u.append(sub(xy[3+(i+1)%5], xy[3+i]))
    # Placement reverses orientation. These are sin(T), cos(T)
    # multiplied by the product of the lengths of edges 0 and 4.
    st, ct = det(u[0], u[4]), dot(u[0], u[4])
    require(st.sign() > 0 and ct.sign() < 0, "T above a quarter-turn")
    e0, e4 = edges_a[0], edges_a[4]
    proj = []
    for i in (1, 2, 3):
        c = det(u[i], u[4])
        sn, cs = det(e0, edges_a[i]), dot(e0, edges_a[i])
        if i < 3:
            require(sn > 0 and cs > 0, "x < pi/2 < T")
            c = c - (st.scale(cs)-ct.scale(sn)).scale(F(1, dot(e0, e0)))
        else:
            require(sn == 0 and cs < 0, "x = pi > T")
        proj.append(c)
    # Entries are the three length-weighted summands times |e4|.
    length = Radical.sqrt(F(dot(e4, e4)))
    total = proj[0]+proj[1]+proj[2]
    for x, lo, hi in zip(proj+[total], (-28, 2709, 2372, 5055), (-27, 2710, 2373, 5056)):
        require((x-length.scale(F(lo, 1000))).sign() > 0 and
                (x-length.scale(F(hi, 1000))).sign() < 0, "projection interval")
    print("Pentagon, h = 540, first loss difference < -0.027, sum > 5.055,", pairs, "face pairs verified")


def small_turn():
    """Witnesses very close to the optimal limiting coefficient of D_A / Delta."""
    from exact_development import Prismatoid, Radical
    from open_petal import petal_trees
    from unfold_prismatoid import Directions, develop, verify

    s = F(1, 100000)
    bottom = ((0, -1), (0, 0), (-s*s, s))
    # Only the turn at b1 is acute, with tangent s.
    for i in (0, 2):
        require(dot(sub(bottom[i], bottom[i-1]), sub(bottom[(i+1)%3], bottom[i])) < 0,
                "other turns obtuse")
    turn_min = s-s**3/3
    total, pairs = 0, 0
    for r in (F(1, 3), F(2, 3), F(1)):
        k = F(999, 1000)*r
        ell = (k+r)/2
        q = 1+ell-r
        mu = (k+ell*(1-q+k)/r)/2
        h = k/s
        other_h = r/s+5
        for split in (False, True):
            tip = (-ell*s*s, r-1)
            top = ((0, -1), (0, -q), tip)
            if split:
                top = ((-2*s**12, -1+3*s**10), (-s**12, -q), tip)
            for a, b in edges(bottom):
                turns = [orientation(a, b, v) for v in top]
                require(min(turns) >= 0 and (not split or min(turns) > 0), "nesting")
            for cap, bound in ((bottom, 1+2*s), (top, r+s*s)):
                for a, b in edges(cap):
                    require(dot(sub(a, b), sub(a, b)) < bound**2, "diameter")
            require(h*turn_min > F(998, 1000)*(r+s*s), "ratio below")
            require(other_h > max(7*(1+2*s), 2*(1+2*s)+(r+s*s)/turn_min), "ratio above")
            d = Directions(bottom, top)
            ix = d.names.index
            names = [("B", "B1"), ("B", "B2"), ("B1", "A1"), ("B2", "A2")]
            if split:
                names += [("B", "B0"), ("B0", "A0"), ("A0", "A")]
            else:
                names += [("B", "B0/A0"), ("B0/A0", "A")]
            tree = petal_trees(d, 0, tuple((ix(i), ix(j)) for i, j in names))[0]
            solid = Prismatoid(bottom, top, h*h)
            require(d.names == solid.names, "near-parallel face labels")
            polygons = develop(solid, tree)
            triangle = ix("A1")
            z = polygons[triangle][solid.faces[triangle].index(4)]
            # The free rib is [0,z]. Test w = (X/z[0]) z, clearing the
            # positive denominator in each directed edge determinant.
            X = h+mu*s*s
            require((z[0]-Radical.rational(X)).sign() > 0, "rib length")
            for a, b in edges(polygons[1]):
                num = (z[0].scale(X)-z[0]*a[0], z[1].scale(X)-z[0]*a[1])
                require(det(sub(b, a), num).sign() > 0, "rib point in lid")
            total += 1
            pairs += verify(Prismatoid(bottom, top, other_h**2), tree)
    print("Small turn, h Delta / lid diameter > 0.998,", total,
          "overlaps including strict nesting,", pairs, "face pairs clear at the larger heights")


if __name__ == "__main__":
    supports()
    direct()
    enumerate_petals()
    threshold()
    compensation()
    small_turn()
