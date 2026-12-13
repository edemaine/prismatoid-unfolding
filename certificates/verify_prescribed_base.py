"""Verify the prescribed-cap choices, native tips, and all face contacts."""

from collections import Counter
from fractions import Fraction

from exact_development import Prismatoid, Radical, det, dot, edges, sub
from unfold_prismatoid import (
    Directions, Walk, choose_prescribed, develop, prescribed_at,
    prescribed_roots, prescribed_signs, verify,
)
from verify_petal_unfolding import footprint_pairs
from verify_prismatoid_unfolding import require


FIGURE = (((3, 2), (16, 15), (3, 15)),
          ((1, 2), (7, 3), (18, 10), (15, 17), (4, 18)))
ZERO_TURN = (((0, 5), (2, 1), (4, 0), (7, 1), (7, 5), (0, 7)),
             ((0, 1), (3, 0), (7, 2), (2, 7), (1, 6)))
EXTRA = [
    FIGURE, ZERO_TURN,
    (((1, 2), (3, 1), (5, 6)), ((0, 3), (2, 0), (6, 0), (6, 6), (2, 6))),
    (((5, 5), (9, 2), (7, 9)), ((1, 4), (2, 2), (7, 0), (9, 2), (9, 9), (1, 6))),
    (((5, 23), (13, 2), (21, 7), (17, 13), (16, 14)),
     ((0, 10), (12, 1), (21, 4), (15, 19), (2, 20), (0, 19))),
    (((110, 57), (108, 61), (85, 95), (-62, 78), (-102, 69), (-111, 60), (-120, 48)),
     ((130, -3), (103, 79), (74, 105), (-19, 131), (-81, 104), (-127, 39))),
]


# (variation, base, lid, struck face, strict interior point).
# The wrong direction and the two changes of split in prescribed-base.tex.
OBSTRUCTIONS = (
    ("direction", ((3, 6), (14, 16), (10, 16)), ((1, 4), (15, 17), (5, 10)),
     "A1", (4, Fraction(77, 4))),
    ("short", ((3, 0), (4, 3), (3, 7)), ((0, 0), (1, 0), (8, 2)),
     "A1", (Fraction(5, 2), -1)),
    ("long", ((2, 16), (17, 0), (14, 10)), ((1, 14), (2, 13), (13, 4), (15, 16)),
     "A2", (10, 2)),
)


def check_obstructions():
    checked = determinants = 0
    for kind, bottom, top, face, point in OBSTRUCTIONS:
        d = Directions(bottom, top)
        t = choose_prescribed(d)
        require(t.case == "adjacent-positive" and t.direction == 1, "Reference choice")
        solid = Prismatoid(bottom, top, Fraction(1, 4))
        checked += verify(solid, t)
        direction = -1 if kind == "direction" else 1
        w = Walk(d, 0, t.root, direction)
        last = w.bottom.index(True, 1)-1
        if kind == "direction":
            require(direction not in prescribed_signs(d, t.root, 0), "Wrong direction")
            bad = w.tree(kind, min(last, w.last(w.eta+w.Q)))
        elif kind == "short":
            require(w.eta == w.Q and w.Q < w.x[2] < 2*w.Q, "Quarter-turn split")
            bad = w.tree(kind)
        else:
            require(w.x[last] > w.eta+w.Q, "Excessive initial fan")
            bad = w.tree(kind, last)
        polygons = develop(solid, bad)
        # The independent development starts from a reflection of B.
        z = (Radical.rational(point[0]), Radical.rational(-point[1]))
        for i in (1, d.names.index(face)):
            for p, q in edges(polygons[i]):
                value = det(sub(q, p), sub(z, p))
                require((value-Radical.rational(Fraction(1, 2))).sign() > 0,
                        f"Incorrect overlap witness in {kind}")
                determinants += 1
    print(f"Three strict overlap witnesses, {determinants} determinants above 1/2")
    print(f"Corresponding prescribed trees verified on {checked} face pairs")


def structure(d, solid, tree):
    b, i, j = tree.base, tree.root, tree.lid_face
    require(d.names == solid.names, "Faces")
    require(d.marked(i) and b in d.native[i], "Marked root")
    require(all(d.score((k, b)) >= d.score((i, b))
                for k in solid.sides if b in solid.native[k] and d.marked(k)), "Root score")
    links = {frozenset(e) for e in tree.hinges}
    for k in solid.sides:
        require((frozenset((b, k)) in links) == (b in solid.native[k]), "Base edge")
        require((frozenset((1-b, k)) in links) == (k == j), "Lid edge")
    if i == j:
        require(len(solid.native[i]) == 2, "Trapezoid")
        return
    w = Walk(d, b, i, tree.direction)
    require(j == w.f[1] and not w.bottom[1] and frozenset((i, j)) in links, "Rib")
    if tree.case != "adjacent-positive":
        require(d.score((j, 1-b)) >= d.score((i, b)), "Expected a nonpositive turn")
        return
    require(d.score((j, 1-b)) < d.score((i, b)), "Expected a positive turn")
    require(all(d.score((k, b)) >= d.score((i, b)) > 0
                for k in solid.sides if b in solid.native[k]), "All bottom events")
    # Use actual vertex indices to check q independently of the normal calculation.
    a, p = sorted(solid.hinges[i, j], key=lambda v: solid.levels[v] == b)
    other, = set(solid.hinges[b, i]) - {p}
    require(dot(sub(solid.xy[a], solid.xy[p]), sub(solid.xy[p], solid.xy[other])) <= 0,
            "Direction of travel")
    for k in range(1, w.bottom.index(True, 1)):
        neighbor = w.f[k-1] if w.x[k] <= w.eta+w.Q else w.f[k+1]
        require(frozenset((neighbor, w.f[k])) in links, "Initial fan assignment")


def geometry(solid, tree, figure=False):
    """Recompute the turn and projection in the independently developed net."""
    b, i, j = tree.base, tree.root, tree.lid_face
    if i == j:
        return None
    positions = [dict(zip(face, pts, strict=True)) for face, pts in
                 zip(solid.faces, develop(solid, tree), strict=True)]

    def inward(parent, child):
        first, last = solid.hinges[parent, child]
        x, y = sub(positions[child][last], positions[child][first])
        return y.scale(-1), x

    n0, n = inward(b, i), inward(j, 1-b)
    co, si = dot(n0, n), det(n0, n).scale((2*b-1)*tree.direction)
    if tree.case != "adjacent-positive":
        require(si.sign() <= 0, "Nonpositive turn")
        return si.sign()
    require(si.sign() > 0 and co.sign() > 0, "Strictly between zero and a quarter-turn")
    e, = (v for v in solid.faces[i] if solid.levels[v] != b)
    K = dot(n, positions[i][e])
    for k in (b, *solid.sides):
        if k != b and b not in solid.native[k]:
            continue
        for v, p in positions[k].items():
            if (k, v) != (i, e):
                require((K-dot(n, p)).sign() > 0, "Native face meets the hinge line")
    for v, p in positions[1-b].items():
        sign = (dot(n, p)-K).sign()
        require(sign == int(v not in solid.hinges[j, 1-b]), "Lid support")
    if figure:
        require(((si*si).scale(37*solid.h2+4)-(co*co).scale(144)).sign() == 0,
                "Displayed formula for beta")
    return 1


def run():
    check_obstructions()
    counts = Counter()
    pairs = 0
    cases = list(footprint_pairs())+EXTRA
    squares = (Fraction(1, 10**6), Fraction(1, 4), 1, 16, 149, 10**6)
    for caps in cases:
        d = Directions(*caps)
        for base in (0, 1):
            tree = choose_prescribed(d, base)
            require(tree.base == base, "Prescribed base changed")
            structure(d, Prismatoid(*caps, 1), tree)
            counts[tree.case] += 1
            fig = caps == FIGURE and not base
            if fig:
                require(tree.case == "adjacent-positive" and tree.direction == 1 and
                        (d.names[tree.root], d.names[tree.lid_face]) == ("B2", "A0"),
                        "Figure tree")
            for h2 in squares:
                solid = Prismatoid(*caps, h2)
                geometry(solid, tree, fig)
                pairs += verify(solid, tree)
    require(len(counts) == 4, "Missing case")
    print(f"{len(cases)} footprint pairs, both prescribed bases, {len(squares)} heights")
    print(f"{dict(counts)}, {pairs} face pairs verified exactly, including boundary contacts")
    bottom, top = ZERO_TURN
    d = Directions(bottom, top)
    root, = prescribed_roots(d, 0)
    solid = Prismatoid(bottom, top, Fraction(1, 10**8))
    turns = set()
    extra = 0
    for sign in prescribed_signs(d, root, 0):
        tree = prescribed_at(d, root, 0, sign)
        turns.add(geometry(solid, tree))
        extra += verify(solid, tree)
    require(turns == {-1, 0}, "Expected an exact zero turn and a negative turn")
    print(f"Exact zero turn and second direction at height 1/10000, {extra} face pairs")


if __name__ == "__main__":
    run()
