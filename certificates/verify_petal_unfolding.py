"""Exact tests of the marked-edge theorem in petal-unfolding.tex.

The tests use rational input and squared heights. The independent face
builder and exact development are in exact_development.py.
"""

from collections import Counter
from fractions import Fraction

from exact_development import Prismatoid, sub
from unfold_prismatoid import Directions, Walk, choose_petal, develop, verify
from verify_prismatoid_unfolding import (
    CROSSING, check_printed_cases, examples, require,
)


OPENING = (((2, 0), (3, 0), (12, 6), (2, 11)), ((6, 7), (12, 13), (6, 12)))
WIDE_HINGE = (((1, 6), (5, 1), (6, 5)), ((1, 2), (5, 2), (1, 3)))
TRANSITION = (((0, -5), (0, 0), (-3, -4)), ((-2, -2), (-4, -4), (-3, -5)))
# Here the following marked normal in the reverse frame is before pi/2.
TILT = (((1, 9), (3, 1), (6, 2), (11, 5), (8, 12), (1, 10)),
        ((6, 7), (10, 0), (11, 6), (8, 7)))
SHARED_TILT = (((0, 0), (12, 5), (13, 6), (12, 10), (11, 12), (1, 12)),
               ((1, 7), (2, 5), (8, 3), (7, 7)))


def footprint_pairs():
    for _, bottom, top in examples():
        yield bottom, top
    yield CROSSING
    yield OPENING
    yield WIDE_HINGE
    yield TILT
    yield SHARED_TILT
    # Equal scores on the bridge, with eta below, at and above pi/2.
    yield ((0, 0), (1, 0), (1, 1)), ((0, 0), (1, 1), (0, 2))
    yield ((0, 0), (1, 0), (1, 1)), ((0, 0), (1, 1), (0, 1))
    yield ((0, 0), (1, 0), (1, 2)), ((0, 0), (1, 2), (0, 1))
    # A clockwise bridge, several upper triangles and a shared face.
    yield ((1, 6), (11, 2), (12, 12), (12, 13), (6, 13)), (
        (1, 4), (4, 2), (7, 8), (8, 11), (4, 11))


def check_structure(solid, d, tree):
    require((d.names, d.native) == (solid.names, solid.native), "Face labels")
    i, c = tree.root, tree.base
    require(d.marked(i), "Root is unmarked")
    require(all(d.score((i, c)) <= d.score((k, j)) for k in solid.sides
                if d.marked(k) for j in solid.native[k]), "Root score")
    links = {frozenset(pair) for pair in tree.hinges}
    for k in solid.sides:
        require((frozenset((c, k)) in links) == (c in solid.native[k]),
                "Missing base hinge")
        require((frozenset((1-c, k)) in links) == (k == tree.lid_face),
                "Wrong lid hinge")
        if c in solid.native[k] and not d.marked(k):
            for sign in (-1, 1):
                j = d.neighbor(k, sign)
                require(frozenset((k, j)) not in links, "Fan on an unmarked edge")
            # Walk to each end using the actual spatial vertex names.
            opposite, = [v for v in solid.faces[k] if solid.levels[v] != c]
            for sign in (-1, 1):
                j = k
                while not d.marked(j):
                    j = d.neighbor(j, sign)
                    require(c in solid.native[j] and opposite in solid.faces[j],
                            "The bounding marks must share the same opposite vertex")
    w = Walk(d, c, i, tree.direction)
    if len(solid.native[i]) == 2:
        require(tree.lid_face == i, "Trapezoid bridge")
    else:
        require(w.f[1] == tree.lid_face and not w.bottom[1] and
                frozenset((i, w.f[1])) in links, "Adjacent triangle bridge")
        if d.score((i, c)) == d.score((tree.lid_face, 1-c)):
            return (w.eta > w.Q) - (w.eta < w.Q)
    return None


def check_tilt(caps, short):
    """Certify that a bottom tip is beyond x=E. Check the tilted direction."""
    d = Directions(*caps)
    tree = choose_petal(d)
    require(tree.base == 0, "Expected selected base B")
    solid = Prismatoid(*caps, 4)
    polygons = develop(solid, tree)
    x0, y0 = d.rays[d.rank[tree.root]]
    # Development is in a reflected copy of the input bottom plane.
    def projection(point, n):
        x, y = point
        return x.scale(n[0])-y.scale(n[1])
    E = projection(polygons[tree.root][-1], (x0, y0))
    require(all((projection(v, (x0, y0))-E).sign() >= 0 for v in polygons[1]),
            "Incorrect reference line")
    for i in solid.sides:
        if d.marked(i) or solid.native[i] != (0,):
            continue
        tip = projection(polygons[i][-1], (x0, y0))
        if (tip-E).sign() <= 0:
            continue
        # Compute min(R,Q)-theta by comparing cyclic ranks, then form
        # the ray by a complex product of rational vectors, without trig.
        total = 4*d.Q
        clockwise = (d.rank[i]-d.rank[tree.root]) % total > 2*d.Q
        sign = -1 if clockwise else 1
        def distance(k):
            return (sign*(d.rank[k]-d.rank[tree.root])) % total
        j = i
        while not d.marked(j):
            j = d.neighbor(j, sign)
        require(0 < distance(i) < d.Q and distance(j) > distance(i),
                "Incorrect enclosing marks")
        if (distance(j) < d.Q) != short:
            continue
        x1, y1 = d.rays[d.rank[i]]
        far = (d.rank[tree.root]+sign*min(distance(j), d.Q)) % total
        x2, y2 = d.rays[far]
        co, si = x1*x2+y1*y2, y1*x2-x1*y2
        n = (x0*co-y0*si, y0*co+x0*si)
        require(co > 0 and all((projection(a, n)-projection(b, n)).sign() > 0
                               for a in polygons[1] for b in polygons[i]),
                "Tilted separator failed")
        return
    raise ArithmeticError("Expected a tip beyond the lid's support line")


def check_transition(caps, squares):
    """Verify the exact squared height at which the hinge lies on the ray."""
    d = Directions(*caps)
    t = choose_petal(d)
    require(t.case == "adjacent-wide" and t.base == 0 and t.direction == 1,
            "Unexpected wide hinge")
    x, y = d.rays[d.rank[t.root]]
    count = 0
    for h2, sign in zip(squares, (-1, 0, 1), strict=True):
        solid = Prismatoid(*caps, h2)
        z, e, _ = develop(solid, t)[t.lid_face]
        dx, dy = sub(z, e)
        require((dx.scale(-y)-dy.scale(x)).sign() == sign, "Hinge tilt")
        count += verify(solid, t)
    return count


def run():
    heights_squared = (Fraction(1, 10**6), 1, 4, 100, 149, 10**6)
    cases = Counter()
    ties = set()
    pairs = 0
    for b, a in footprint_pairs():
        d = Directions(b, a)
        t = choose_petal(d)
        ties.add(check_structure(Prismatoid(b, a, 1), d, t))
        cases[t.case] += 1
        for h2 in heights_squared:
            pairs += verify(Prismatoid(b, a, h2), t)
    require(ties == {None, -1, 0, 1} and len(cases) == 3, "Incomplete coverage")
    check_tilt(OPENING, False)
    check_tilt(TILT, True)
    check_tilt(SHARED_TILT, True)
    print(f"{sum(cases.values())} footprint pairs, {dict(cases)}, {len(heights_squared)} heights")
    print(f"{pairs} face pairs verified exactly, including boundary contacts")
    print("Verified three tips past the lid line and both forms of tilted separator")
    print("Figure 4 below, on and above the ray,",
          check_transition(TRANSITION, (1, 4, 16)), "face pairs")
    print("Second transition at squared height 9/26,",
          check_transition(WIDE_HINGE, (Fraction(1, 4), Fraction(9, 26), 1)), "face pairs")
    print(f"Two published examples at the printed heights, {check_printed_cases(choose_petal)} face pairs")


if __name__ == "__main__":
    run()
