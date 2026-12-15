"""Check an existing petal net and look for a monotone one-hinge opening.

Run python open_petal.py [input.json]. Supply two counterclockwise polygons,
a positive height or squared height, the name of the base and all retained
face pairs in 'hinges'. See Appendix C of edge-unfolding.tex for the two tests.
Failure of both sufficient conditions leaves the motion undecided.
"""

import argparse
from fractions import Fraction
import json
import sys

from exact_development import Radical, det, dot, sub
from unfold_prismatoid import (
    Directions, Tree, development_input, incident_edges, name_steps,
    petal_schedule, physical_edges, short_fan, verify,
)


def petal_trees(d, base, links):
    """Validate the supplied tree and recover its path between the caps."""
    if len(d.bases) != 2 or base not in d.bases:
        raise ValueError("Expected two polygonal caps")
    if len(links) != len(d.facets)-1:
        raise ValueError("The number of hinges must be one less than the number of faces")
    adjacent = incident_edges(d.faces, d.facets)
    neighbors = {i: [] for i in d.facets}
    for i, j in links:
        if (i, j) not in adjacent or j in neighbors[i]:
            raise ValueError("Expected distinct original hinges")
        neighbors[i].append(j)
        neighbors[j].append(i)
    lid = 1-base
    if len(neighbors[base]) != len(d.caps[base]) or len(neighbors[lid]) != 1:
        raise ValueError("Keep every edge of the base and one lid edge")
    order, parent = [base], {base: None}
    for i in order:
        for j in neighbors[i]:
            if j not in parent:
                order.append(j)
                parent[j] = i
    if len(order) != len(d.facets):
        raise ValueError("Disconnected face graph")
    path = [parent[lid]]
    while parent[path[-1]] != base:
        path.append(parent[path[-1]])
    root = path[-1]
    # With a trapezoid between the caps we can roll out either fan.
    return [Tree("given", base, sign, root, path[0], links)
            for sign in (1, -1) if len(path) == 1 or d.neighbor(root, sign) == path[-2]]


def fan_data(d, base, home, fan):
    """Rib offsets relative to the pivot, and unnormalized event normals."""
    pivot, = set(d.faces[fan[0]]).intersection(d.faces[base])
    xy = d.caps[0] + d.caps[1]
    first, = (set(d.faces[home]) & set(d.faces[fan[0]])) - {pivot}
    ids = [first]
    for i in fan:
        tip, = set(d.faces[i]) - {pivot, ids[-1]}
        ids.append(tip)
    ribs = [sub(xy[i], xy[pivot]) for i in ids]
    normals = [d.rays[d.rank[i]] for i in (home, *fan)]
    return ribs, normals


def positions(ribs, normals):
    """Maxima of the last rib angle can occur only here, or at the free end.

    The free end in its original position is automatically above the table.
    Consecutive event normals are less than a half-turn apart, so a change
    from positive to nonpositive gives a unique exit ray by interpolation.
    """
    yield 0, normals[0]
    for i, a in enumerate(ribs[:-1]):
        left, right = normals[i:i+2]
        l, r = -dot(a, left), -dot(a, right)
        if l > 0 >= r:
            if r or i+2 < len(normals):  # Skip the automatic free-end check.
                yield i, tuple(l*y-r*x for x, y in zip(left, right))
            return


def tip_signs(ribs, sign, h2, tests):
    """Compute the sign of u of the last upper vertex for each test (i,n).

    At step i the first rib is represented by H+i*q in the auxiliary plane.
    Each subsequent rib is obtained by multiplying by a complex number with
    real part the 3D dot product and imaginary part the cross product length,
    divided by the squared length of the previous rib. All omitted scale
    factors are positive. No trigonometric evaluation or rounding is needed.
    """
    by_step = {}
    for k, (i, n) in enumerate(tests):
        by_step.setdefault(i, []).append((k, n))
    results = [None]*len(tests)
    re, im = Radical.rational(1), Radical.rational(0)
    for i in reversed(range(len(ribs)-1)):
        a, b = ribs[i:i+2]
        delta = sub(b, a)
        scalar = dot(a, b)+h2
        area = Radical.sqrt(det(a, b)**2+h2*dot(delta, delta))
        re, im = re.scale(scalar)-im*area, im.scale(scalar)+re*area
        for k, n in by_step.get(i, ()):
            H = Radical.sqrt(dot(a, n)**2+h2*dot(n, n))
            q = sign*det(n, a)
            results[k] = (H*re-im.scale(q)).sign()
    return results


def inspect_fan(d, base, h2, home, sign, fan):
    ribs, normals = fan_data(d, base, home, fan)
    tests = list(positions(ribs, normals))
    signs = tip_signs(ribs, sign, h2, tests)
    return dict(home=d.names[home], triangles=[d.names[i] for i in fan],
                quarter_turn_or_less=short_fan(d, home, sign, fan),
                above=all(s > 0 for s in signs), tip_signs=signs)


def analyze(data):
    d = Directions(data["bottom"], data["top"])
    base = ("B", "A").index(data["base"])
    if ("height" in data) == ("height_squared" in data):
        raise ValueError("Supply exactly one of height and height_squared")
    if "height" in data:
        h = Fraction(data["height"])
        if h <= 0:
            raise ValueError("Height must be positive")
        h2 = h*h
    else:
        h2 = Fraction(data["height_squared"])
        if h2 <= 0:
            raise ValueError("Squared height must be positive")
    ids = {s: i for i, s in enumerate(d.names)}
    links = tuple((ids[i], ids[j]) for i, j in data["hinges"])
    trees = petal_trees(d, base, links)
    pairs = verify(*development_input(d, trees[0], h2))
    attempts = []
    for tree in trees:
        steps, inward = petal_schedule(d, tree)
        fans = [inspect_fan(d, base, h2, *f) for f in inward]
        if all(f["quarter_turn_or_less"] for f in fans):
            method = "normal spans"
        elif all(f["above"] for f in fans):
            method = "above the table"
        else:
            attempts.append(dict(direction=tree.named(d)["direction"], fans=fans))
            continue
        return dict(**tree.named(d), **physical_edges(d, tree), verified_pairs=pairs,
                    method=method, fans=fans, opening=name_steps(d, steps))
    return dict(verified_pairs=pairs, method="undecided", attempts=attempts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=argparse.FileType("r"), nargs="?", default=sys.stdin)
    args = parser.parse_args()
    try:
        print(json.dumps(analyze(json.load(args.input, parse_float=Fraction)), indent=2))
    except (ArithmeticError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))
