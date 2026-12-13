"""Regression cases for all branches of the height-independent construction.

These checks concern the specified examples and heights. The proof of
height independence is in prismatoid-unfolding.tex.
"""

from fractions import Fraction

from exact_development import Prismatoid, dot, sub
from unfold_prismatoid import Directions, Walk, choose_tree, develop, verify
import verify_bridge_cuts as crossing
import verify_disjoint_band as band
import verify_moved_petals as moved
import verify_stopping_obstruction as stopping


SQUARE = ((0, 0), (3, 0), (3, 3), (0, 3))
CROSSING = (((1, 3), (6, 0), (10, 0), (11, 9), (11, 11), (5, 11)),
            ((0, 6), (1, 2), (6, 2), (7, 9)))
LATE = ((8, 78), (6, 64), (12, 16), (24, 44), (28, 60), (20, 72))
SPILL = (((16, 40), (36, 0), (40, 4), (48, 16)),
         ((0, 8), (24, 16), (13, 24), (4, 24)))
WIDE = (((5, 50), (10, 50), (110, 60), (160, 100), (30, 70), (3, 52)),
        ((30, 160), (100, 170), (110, 240)))


def examples():
    # Some tests reuse obstructions to earlier, more restrictive choices.
    yield "shared", SQUARE, SQUARE
    yield "adjacent", crossing.B, crossing.A
    yield "adjacent", band.BOTTOM, band.TOP
    yield "adjacent", stopping.BOTTOM, stopping.TOP
    yield "first-zero", moved.BOTTOM, moved.TOP
    yield "adjacent-wide", ((1, 2), (5, 2), (1, 3)), ((1, 6), (5, 1), (6, 5))
    yield "quarter", ((0, 3), (1, 2), (3, 3)), ((4, 15), (9, 6), (15, 0), (18, 7), (15, 11))
    yield "long", *SPILL
    yield "long-zero", ((0, 2), (7, 7), (1, 13), (0, 6)), ((5, 7), (12, 12), (8, 13))
    yield "long-zero", ((0, 1), (1, 0), (1, 3), (0, 2)), ((0, 5), (8, 6), (8, 7), (7, 9), (6, 10))
    yield "late-rebase", LATE, ((12, 32), (20, 4), (24, 12))
    yield "late-rebase", LATE, ((12, 32), (16, 0), (24, 12))
    yield "early-rebase", *WIDE
    yield ("early-rebase", ((0, 1), (2, 1), (13, 4), (13, 18), (2, 5)),
           ((2, 5), (8, 10), (11, 13), (11, 17), (9, 15)))
    yield ("reverse-quarter", ((0, 0), (12, 1), (12, 10), (10, 11), (9, 11)),
           ((5, 4), (6, 2), (6, 4)))
    yield ("reverse-zero", ((-31, -20), (3, -50), (1, 44)),
           ((-994, -702), (-953, -758), (-877, -829), (-775, -923),
            (-694, -946), (-879, -789), (-968, -714), (-993, -694)))
    # First zero on a bottom face, an upper face, or a shared face.
    yield ("first-zero", ((4, -10), (12, -9), (13, -6), (13, -4), (1, 0)),
           ((3, -4), (4, -4), (4, -2), (1, 0)))
    yield ("first-zero", ((4, 0), (5, 2), (4, 1)),
           ((4, 5), (5, 3), (15, 2), (17, 17), (12, 16), (8, 15)))
    yield ("first-zero", ((0, 0), (3, 0), (4, 4), (3, 4), (0, 1)),
           ((6, 1), (13, 4), (9, 4)))
    # First zero exactly at the quarter-turn, inside a gap or at an event.
    yield "first-zero", ((0, 2), (1, 0), (3, 2)), ((4, 3), (6, 4), (7, 6), (6, 7), (5, 7))
    yield ("first-zero", ((0, 1), (5, 4), (1, 2)),
           ((4, 4), (6, 1), (9, 1), (10, 8), (9, 9), (7, 8)))


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def check_opening_figure():
    d = Directions(*CROSSING)
    tree = choose_tree(d)
    expected = (("B", "B3"), ("B3", "B4"), ("B4", "A3"), ("A3", "A"),
                ("B", "B0"), ("B0", "A0"), ("B", "B1/A1"), ("B", "B2"),
                ("B2", "A2"), ("B", "B5"))
    require({frozenset(pair) for pair in tree.named(d)["hinges"]} ==
            {frozenset(pair) for pair in expected}, "Crossing example hinges")
    return sum(verify(Prismatoid(*CROSSING, h*h), tree) for h in (2, 12))


def check_spill():
    """Both A2 in the strip and A0 in a reverse fan enter x>E, y<0."""
    solid = Prismatoid(*SPILL, 36)
    d = Directions(*SPILL)
    tree = choose_tree(d)
    result = tree.named(solid)
    require((result["base"], result["root"], result["lid_face"], result["direction"])
            == ("B", "B2", "A1", "ccw"), "Unexpected frame for the long sweep")
    pos = develop(solid, tree)
    tip = pos[tree.root][-1]
    nx, ny = d.rays[d.rank[tree.root]]

    def beyond(v):
        # The development routine reflects the input base in the x axis.
        dx, dy = sub(v, tip)
        x = dx.scale(nx) - dy.scale(ny)
        y = dx.scale(-ny) - dy.scale(nx)
        return x.sign() > 0 and y.sign() < 0

    for face in ("A2", "A0"):
        require(any(beyond(v) for v in pos[solid.names.index(face)]), face)


def check_wide_gap():
    d = Directions(*WIDE)
    tree = choose_tree(d)
    w = Walk(d, tree.base, tree.root, tree.direction)
    first = w.last(d.Q)+1
    right = w.bottom.index(True, first)
    require(first < right and w.x[right] > 2*d.Q, "Expected a wide terminal interval")
    require(w.x[right]-w.x[first] < d.Q, "Remaining upper edges too far from right root")
    require(w.gap(d.Q) < 0, "Wrong sign at the quarter-turn")


def check_printed_cases(selector=choose_tree):
    """Bian, Demaine, Madhukara (CCCG 2021), Tables 1 and 2.

    Use the printed decimals exactly, with a common scale factor for each
    prismatoid. The first bottom edge goes from the left vertex to the lower
    vertex and all indices start at zero.
    """
    pairs = 0
    for left, half, right, tip, x, y, height in (
            (-95, 300, 600, -90, 30, 10, 145),
            (-15633, 37169, 88372, -15581, 2225, 299, 16435)):
        bottom = ((left, 0), (0, -half), (right, 0), (0, half))
        top = ((tip, 0), (x, -y), (x, y))
        d = Directions(bottom, top)
        tree = selector(d)
        require((d.names[tree.root], d.names[tree.lid_face]) == ("B2", "A2"),
                "Unexpected cap hinges for printed examples")
        pairs += verify(Prismatoid(bottom, top, height**2), tree)
    return pairs


def run():
    check_spill()
    check_wide_gap()
    squares = (Fraction(1, 10**6), 1, 36, 149, 10**6)
    count = pairs = 0
    cases, zero_events, quarter_zeros = set(), set(), set()
    for expected, bottom, top in examples():
        solid = Prismatoid(bottom, top, 1)
        d = Directions(bottom, top)
        require(d.names == solid.names and d.native == solid.native, "Lateral incidences")
        for rank, n in enumerate(d.rays):
            require(d.rays[(rank+d.Q) % len(d.rays)] == (-n[1], n[0]), "Quarter-turn ranks")
            b, a = (max(dot(n, solid.xy[v]) for v in solid.faces[c]) for c in (0, 1))
            require(d.gap(rank) == a-b, "Support difference")
        tree = choose_tree(d)
        require(tree.case == expected, (expected, tree.case))
        cases.add(tree.case)
        if tree.case == "first-zero":
            w = Walk(d, tree.base, tree.root, tree.direction)
            j = w.crossing(d.Q)+1
            if w.x[j] <= d.Q and w.gap(w.x[j]) == 0:
                zero_events.add((w.bottom[j], w.upper[j]))
            if w.x[j] >= d.Q and w.gap(d.Q) == 0:
                quarter_zeros.add(w.x[j] == d.Q)
        for h2 in squares:
            # Use the very same hinges at all five heights.
            pairs += verify(Prismatoid(bottom, top, h2), tree)
        count += 1
    require(zero_events == {(True, True), (True, False), (False, True)}, zero_events)
    require(quarter_zeros == {False, True}, quarter_zeros)
    print(f"{count} footprint pairs, {len(cases)} branches, {len(squares)} heights each")
    print(f"{pairs} face pairs verified exactly, including boundary contacts")
    print(f"Opening figure at both heights, {check_opening_figure()} face pairs verified")
    print(f"Two additional published examples, {check_printed_cases()} face pairs verified")


if __name__ == "__main__":
    run()
