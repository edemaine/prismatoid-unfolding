"""Independent checks of two-plane recognition and spatial developments."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from unfold_vertices import cross, dot, plane_normals, primitive, sub, unfold


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def exhaustive(vertices):
    """Find all two-level directions by testing all pairs of chord directions.

    Every full-dimensional example has two nonparallel chords joining
    points at the same level as their respective other endpoints.
    """
    candidates = set()
    chords = [sub(a, b) for a, b in combinations(vertices, 2)]
    for a, b in combinations(chords, 2):
        n = cross(a, b)
        if not any(n):
            continue
        n = primitive(n)
        if next(x for x in reversed(n) if x) < 0:
            n = tuple(-x for x in n)
        candidates.add(n)
    return {n for n in candidates if len({dot(n, v) for v in vertices}) == 2}


def check_cube():
    """Include every affine type of cube subset of rank three and every plane choice."""
    cube = list(product(range(2), repeat=3))
    counts, maxima = Counter(), {}
    pairs = 0
    for size in range(4, 9):
        for subset in combinations(cube, size):
            if not any(dot(cross(sub(a, d), sub(b, d)), sub(c, d))
                       for a, b, c, d in combinations(subset, 4)):
                continue
            tilted = [(2*x+y-z+7, -x+3*y+2*z-5, x-y+5*z-2) for x, y, z in subset]
            found = set(plane_normals(tilted))
            require(found == exhaustive(tilted), "Plane enumeration")
            maxima[size] = max(maxima.get(size, 0), len(found))
            answers = unfold(tilted, every=True, check=True, order=True)
            require(len(answers) == len(found), "Plane count")
            for result in answers:
                require(result["normal"] in found, "Unexpected normal")
                require(len(result["cuts"]) == size-1, "Cut count")
                require(len(result["opening"]) == len(result["facets"])-1, "Hinge count")
                counts[size] += 1
                pairs += result["verified_pairs"]
    require(maxima == {4: 7, 5: 5, 6: 4, 7: 3, 8: 3}, "Sharp bounds")
    print("Tilted cube subsets, number of solutions by vertex count", dict(counts))
    print(f"Maximum number of plane pairs {maxima}, {pairs} face pairs verified exactly")


def rotate_and_shear():
    """The specified plane and its reverse must both work, including irrational heights."""
    from draw_prismatoid import examples
    cases = pairs = 0
    # Two rational changes of coordinates. The first is a similarity. The
    # second skews the planar metric and also changes the relative translation.
    transforms = [((2, -2, -1), (2, 1, 2), (-1, -2, 2)),
                  ((2, -1, 1), (1, 3, -1), (-1, 2, 5))]
    for u, v, w in transforms:
        normal = cross(u, v)
        require(dot(normal, w) > 0, "Orientation")
        for _, b, a, h in examples():
            xyz = [tuple(x*u[i]+y*v[i]+z*w[i]+F(i+1, 5) for i in range(3))
                   for cap, z in ((b, 0), (a, h)) for x, y in cap]
            points = list(reversed(xyz[::2]))+xyz[1::2]
            expected = F(h)**2*dot(normal, w)**2/dot(normal, normal)
            require(primitive(normal) in plane_normals(points), "Chosen pair missing")
            for n in (normal, tuple(-x for x in normal)):
                for base in (0, 1) if min(len(a), len(b)) > 2 else (None,):
                    ans = unfold(points, n, base=base, check=True, order=True)
                    require(F(ans["height_squared"]) == expected, "Wrong plane separation")
                    require(len(ans["cuts"]) == len(points)-1, "Missing extreme point")
                    pairs += ans["verified_pairs"]
                    cases += 1
    print(f"Transformed examples, {cases} choices, {pairs} face pairs verified exactly")


def boundary():
    data = ((2, 0, 0), (0, 3, 0), (0, 0, 6), (6, 0, 0), (0, 9, 0), (0, 0, 18))
    result = unfold(data, check=True)
    require(result["normal"] == (3, 2, 1) and result["height_squared"] == "72/7", "Tilt")
    require(result["verified_pairs"] == 10, "Trapezoids")
    more = data+((2, 0, 0), (1, F(3, 2), 0), (2, 3, 6))
    require(unfold(more, check=True) == result, "Redundant vertices on the planes")
    invalid = [[], [(0, 0, 0)]*5, [(x, y, x+y) for x, y in product(range(3), repeat=2)],
               [(x, x*x, x*x*x) for x in range(7)]]
    for ps in invalid:
        try:
            unfold(ps)
        except ValueError:
            continue
        raise ArithmeticError("Degenerate or nonprismatoid input accepted")
    print("Redundant entries, coplanarity and nonprismatoid inputs passed")


if __name__ == "__main__":
    boundary()
    check_cube()
    rotate_and_shear()

