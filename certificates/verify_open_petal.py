"""Check the two-position criterion for opening a supplied petal net.

With --grid compare it to a separate test at every critical position of
every moving vertex, for all inward fan choices on the 3 by 3 grid.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from exact_development import Prismatoid, Radical, det, dot, edges, sub
from open_petal import analyze, fan_data, inspect_fan
from unfold_prismatoid import Directions, convex_hull
from verify_prismatoid_unfolding import require


LATE = dict(bottom=[[0, 0], [6, 0], [6, 6], [0, 6]],
            top=[[1, 1], [4, 2], [5, 5], [2, 4]], height=2, base="B",
            hinges=[["B", "B0"], ["B", "B1"], ["B", "B2"], ["B", "B3"],
                    ["B0", "A0"], ["A0", "A1"], ["A1", "A"],
                    ["B2", "A2"], ["A2", "A3"]])
DIP = dict(bottom=[[1, -3], [4, -1], [0, 0]],
           top=[[-8, -5], [-1, -4], [-7, -1]], base="B",
           hinges=[["B", "B1"], ["A", "A1"], ["B1", "A1"],
                   ["B", "B0"], ["B0", "A0"], ["B", "B2"], ["B1", "A2"]])
LONG = dict(bottom=[[3, 2], [16, 15], [3, 15]],
            top=[[1, 2], [7, 3], [18, 10], [15, 17], [4, 18]], base="B",
            hinges=[["B", "B2"], ["A", "A2"], ["B2", "A0"], ["A0", "A1"],
                    ["B", "B0"], ["A3", "A2"], ["B1", "A3"], ["B", "B1"], ["B2", "A4"]])


def check_examples():
    report = analyze(LATE)
    require(report["method"] == "normal spans" and report["verified_pairs"] == 45, "Square example")
    require([s["moving"] for s in report["opening"] if s["action"] == "roll"] == ["B0", "A0", "A1"],
            "Lid on the second triangle")
    for h, sign in [(2, -1), (3, 0), (4, 1)]:
        report = analyze(dict(DIP, height=h))
        fan, = [f for f in report["fans"] if f["home"] == "B1"]
        require(fan["tip_signs"] == [1, sign] and fan["above"] == (sign > 0), "Tangency")
        require(report["method"] == "normal spans" and report["verified_pairs"] == 28, "Dip example")
    high, low = [analyze(dict(LONG, height_squared=t)) for t in (64, 16)]
    require(high["method"] == "above the table" and high["verified_pairs"] == 45, "Long example")
    require(low["method"] == "undecided" and "opening" not in low, "Inconclusive test")
    # A shared normal, both cap labels and both directions of the input links.
    for base, lid in [("A", "B"), ("B", "A")]:
        sides = ["B"+str(i)+"/A"+str(i) for i in range(4)]
        links = [(i, base) for i in sides] + [(lid, sides[2])]
        ans = analyze(dict(LATE, top=LATE["bottom"], base=base, hinges=links))
        require(len(ans["opening"]) == 5 and ans["root"] == sides[2], "Trapezoid")
    for links in [LATE["hinges"][:-1], LATE["hinges"][:-1]+[["B0", "B"]],
                  LATE["hinges"][:-1]+[["B0", "B2"]]]:
        try:
            analyze(dict(LATE, hinges=links))
        except ValueError:
            continue
        raise ArithmeticError("Invalid hinges accepted")
    print("Later lid, both trapezoid bases, long inward fan and inconclusive case passed")
    print("Interior test signs at heights 2, 3, 4 are negative, zero, positive")


def all_positions(solid, base, home, orientation, fan):
    """Check all upper vertices at both ends and every vertical supporting plane.

    Independently develop the whole fan by ordinary face attachments.
    At each step write a moving point in the frame of the hinge as
    a*r + b*J(r) in the developed plane. Its spatial height is
    h*(a-b*q/H), and d(q/H)/dx = p*|r|^2/H^3. So the sign is determined
    at the two ends of this step and wherever the hinge projects onto
    the supporting line. Check these directly for every moving vertex.
    """
    def event(face, cap):
        i, j = next((i, j) for i, j in edges(solid.faces[face])
                    if solid.levels[i] == solid.levels[j] == cap)
        x, y = sub(solid.xy[j], solid.xy[i])
        return (y, -x) if cap == 0 else (-y, x)

    zero, one = Radical.rational(F(0)), Radical.rational(F(1))
    pivot, = set(solid.faces[base]) & set(solid.faces[fan[0]])
    edge = solid.hinges[home, fan[0]]
    sense = 1 if edge[0] == pivot else -1
    first, = set(edge) - {pivot}
    coords = {pivot: (zero, zero), first: (one, zero)}
    ids, normals, parent = [first], [event(home, base)], home
    for i in fan:
        coords.update(solid.attach(parent, coords, i))
        nxt, = set(solid.faces[i]) - {pivot, ids[-1]}
        ids.append(nxt)
        normals.append(event(i, 1-base))
        parent = i

    tip_signs = []
    for j, vertex in enumerate(ids[:-1]):
        a = sub(solid.xy[vertex], solid.xy[pivot])
        left, right = normals[j:j+2]
        candidates = [left, right]
        for n in [(a[1], -a[0]), (-a[1], a[0])]:
            if orientation*det(left, n) > 0 and orientation*det(n, right) > 0:
                candidates.append(n)
        for normal in candidates:
            H = Radical.sqrt(dot(normal, a)**2 + solid.h2*dot(normal, normal))
            q = orientation*det(normal, a)
            for tip in ids[j+1:]:
                A = dot(coords[vertex], coords[tip])
                B = det(coords[vertex], coords[tip]).scale(sense)
                tip_signs.append((H*A - B.scale(q)).sign())
    return min(tip_signs), len(tip_signs)


def check_grid():
    points = tuple(product(range(3), repeat=2))
    hulls = sorted({tuple(convex_hull(s)) for n in range(3, 10) for s in combinations(points, n)
                    if len(convex_hull(s)) >= 3})
    seen, counts = set(), Counter()
    candidates = 0
    for b, a in product(hulls, repeat=2):
        d = Directions(b, a)
        for home in d.sides:
            if 0 not in d.native[home]:
                continue
            for orient in (1, -1):
                fan, i = (), d.neighbor(home, orient)
                while d.native[i] == (1,):
                    fan += (i,)
                    i = d.neighbor(i, orient)
                    ribs, normals = fan_data(d, 0, home, fan)
                    key = orient, tuple(ribs), tuple(normals)
                    if key in seen:
                        continue
                    seen.add(key)
                    for h2 in [F(1, 16), F(1), F(3), F(25)]:
                        s = Prismatoid(b, a, h2)
                        require(s.names == d.names, "Event names")
                        exact, num = all_positions(s, 0, home, orient, fan)
                        candidates += num
                        report = inspect_fan(d, 0, h2, home, orient, fan)
                        require(min(report["tip_signs"]) == exact, (b, a, h2, report, exact))
                        counts[exact] += 1
    print(len(seen), "distinct fans, four squared heights,", candidates, "exact vertex tests")
    print("Signs of the minimum height", dict(sorted(counts.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true", help="include all grid fans")
    args = parser.parse_args()
    check_examples()
    if args.grid:
        check_grid()
