"""Exact counterexamples to the universal petal conjecture.

Run python verify_acute_petals.py. Uses only Python's standard library.
The coordinate boxes below have integral centers in units of 10^-5.
"""

from fractions import Fraction as F
from itertools import combinations, product

from exact_development import Prismatoid, Radical, det, dot, edges, overlaps, sub
from unfold_prismatoid import (
    Directions, Tree, check_contacts, choose_prescribed, develop, verify,
)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def cyclic(k):
    t = F(1, k)
    x = (1 - 9*t*t) / (1 + 16*t*t)
    b = ((-3, 0), (0, 0), (x, 4*t*x), (-F(3, 2), k))
    a = ((-t*t/4, t/4), (2 - 18*t*t, 33*t/4), (-8*t*t, 5*t))
    for u, v in b:
        require(u*u + v*v + 3*u == (k - 9*t/4)*v, "Circle equation")
    return b, a


# B, A, height, point of overlap, determinant lower bound,
# centers of the boxes for e0, e2, e1, f0, f1 in that order.
QUAD = (((44, -89), (2, 1), (-8, 20), (-58, -28)),
        ((0, 0), (-16, 28), (-2, -1)), 15, (9, 37), F(1, 2),
        ((1576839, 735858), (1791703, 797772), (857166, 3879434),
         (1067342, 3844732), (-2117704, 3339275)))
PENT = (((0, -17), (1, 0), (0, 14), (-2, 16), (-9, 0)),
        ((0, 0), (-2, 15), (-8, -1)), 5, (13, 11), 1,
        ((608644, -35803), (1327487, -400855), (1304878, 1307796),
         (1439583, 1029053), (207071, 1907071)))
HEX = (((-3, -16), (3, -1), (6, 15), (3, 33), (-36, 27), (-19, -3)),
       ((0, 0), (0, 16), (-14, 1)), 1, (15, 5), 4,
       ((600561, -240225), (1675163, -1143127), (1714489, 908325),
        (1659033, 275888), (1143643, 1790607)))
CIRCLE = (*cyclic(200), 1, (F(103, 100), -F(137, 100)), F(3, 500),
          ((-1, -100000), (-768, -102248), (188483, -166873),
           (102583, -139367), (241362, 4643)))


def check_faces(s, b, a):
    """Find all tip vertices by strict supporting-line tests."""
    m = len(b)
    b_tips = {4: (0, 0, 1, 2), 5: (0, 0, 1, 1, 2), 6: (0, 0, 1, 1, 2, 2)}[m]
    a_tips = (2, 3 if m == 4 else 4, 0)
    for label, cap, other, tips in (("B", b, a, b_tips), ("A", a, b, a_tips)):
        for i, (p, q) in enumerate(edges(cap)):
            vals = [det(sub(q, p), sub(z, p)) for z in other]
            require(vals.count(min(vals)) == 1 and vals.index(min(vals)) == tips[i],
                    f"Incorrect support at {label}{i}")
            if label == "B" and m > 4:
                require(min(vals) > 0, "Nesting")
            if label == "B" and m == 4 and i == 2:
                require(min(vals) < 0, "Expected protrusion")

    require(len(s.faces) == m + 5, "Unexpected lateral face count")
    least = None
    for face in s.faces[1:]:
        require(len(face) == 3, "Expected triangle")
        for p, q, r in (face, face[1:]+face[:1], face[2:]+face[:2]):
            z = dot(sub(s.xy[q], s.xy[p]), sub(s.xy[r], s.xy[p]))
            if m == 6:
                require(z > 0, "Projected triangle must be acute")
            value = z + s.h2*(s.levels[q] - s.levels[p])*(s.levels[r] - s.levels[p])
            require(value > 0, "Nonacute angle")
            least = value if least is None else min(value, least)
    return least


def certify(s, polygons, witness, lower, centers):
    # The general-purpose code starts from a reflection of B. Undo that
    # reflection and take the CCW cycles e0,e2,e1 and f0,f1,b2.
    def unreflect(p):
        return p[0], p[1].scale(-1)

    e0, e1, e2 = map(unreflect, polygons[1])
    f1, f0, b2 = map(unreflect, polygons[s.names.index("A0")])
    triangles = ((e0, e2, e1), (f0, f1, b2))
    z = tuple(map(Radical.rational, witness))
    for tri in triangles:
        for p, q in edges(tri):
            value = det(sub(q, p), sub(z, p))
            require((value - Radical.rational(lower)).sign() > 0, "Interior witness")

    # Independently check that the rounded boxes alone imply the same
    # six inequalities. The determinant is affine in each endpoint.
    unit = 100000
    corners = []
    for p, center in zip((e0, e2, e1, f0, f1), centers):
        for coord, c in zip(p, center):
            error = coord.scale(unit) - Radical.rational(c)
            one = Radical.rational(1)
            require((one + error).sign() > 0 and (one - error).sign() > 0, "Box")
        x, y = center
        corners.append([(F(x+i, unit), F(y+j, unit))
                        for i, j in product((-1, 1), repeat=2)])
    corners.append([s.xy[2]])
    for tri in (corners[:3], corners[3:]):
        for left, right in edges(tri):
            for p, q in product(left, right):
                require(det(sub(q, p), sub(witness, p)) > lower, "Box margin")


def check_case(name, case):
    b, a, h, witness, lower, centers = case
    s = Prismatoid(b, a, h*h)
    least = check_faces(s, b, a)
    # Here each of the three lid-edge triangles lies between two
    # base-edge triangles. Every petal tree makes one binary choice per
    # such triangle and chooses one of the three hinges for the lid.
    ix = s.names.index
    native = [ix(f"B{i}") for i in range(len(b))]
    fans = [ix(f"A{i}") for i in range(3)]
    choices = [[j for j in native if (i, j) in s.hinges] for i in fans]
    require(all(len(c) == 2 for c in choices), "Nonsingleton fan")
    good = bad = 0
    for joins in product(*choices):
        for lid in range(3):
            hinges = [(0, i) for i in native] + list(zip(joins, fans)) + [(fans[lid], 1)]
            tree = Tree("test", 0, 1, joins[lid], fans[lid], tuple(hinges))
            polygons = develop(s, tree)
            hits = [(i, j) for i, j in combinations(range(len(polygons)), 2)
                    if overlaps(polygons[i], polygons[j])]
            if lid == 2 and joins[0] == ix("B2") and joins[2] == ix("B0"):
                require(hits == [(1, ix("A0"))], "Unexpected intersection pattern")
                certify(s, polygons, witness, lower, centers)
                bad += 1
            else:
                require(not hits, "Unexpected overlap")
                check_contacts(s, tree, polygons)
                good += 1
    require((bad, good) == (2, 22), "Petal count")
    d = Directions(b, a)
    chosen = choose_prescribed(d)
    require(d.names == s.names, "Face order")
    verify(s, chosen)
    if name == "pentagon":
        pairs = {frozenset(pair) for pair in chosen.hinges}
        require(all(frozenset((ix(u), ix(v))) in pairs for u, v in
                    (("A2", "A"), ("B0", "A2"), ("B3", "A1"), ("B1", "A0"))),
                "One-rib repair in figure")
    print(f"{name}: least corner dot product {least}, {bad} overlaps, {good} nets,"
          f" six determinants > {lower}")


def flat_hexagon():
    b, a, _, witness, _, _ = HEX

    def reflect(i):
        p, q = b[i:i+2]
        v = sub(q, p)
        u = sub(witness, p)
        t = 2*F(dot(u, v), dot(v, v))
        return tuple(p[j] - u[j] + t*v[j] for j in (0, 1))

    for i, tri, point in ((0, a, (-F(45, 29), F(337, 29))),
                          (2, (a[0], b[2], a[1]), (F(27, 37), F(97, 37)))):
        require(reflect(i) == point, "Flat reflection")
        for p, q in edges(tri):
            require(det(sub(q, p), sub(point, p)) > 0, "Flat witness")
    print("Flat hexagon: both reflected points strictly inside")


if __name__ == "__main__":
    flat_hexagon()
    for label, data in (("quadrilateral", QUAD), ("pentagon", PENT),
                        ("hexagon", HEX), ("cyclic quadrilateral", CIRCLE)):
        check_case(label, data)

