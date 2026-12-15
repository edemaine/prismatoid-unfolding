"""Choose an all-height petal unfolding, then optionally check exact developments.

Run python unfold_prismatoid.py [input.json] [--cuts]. Give counterclockwise
polygon corners, segment endpoints or a single point per level. Use integers
or rational strings. Use --hull for arbitrary nonempty point sets.
"""

import argparse
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import cmp_to_key
from heapq import merge
from itertools import combinations, groupby
from typing import Optional
import json
import sys

from exact_development import (
    Prismatoid, Radical, det, direction_order, dot, edges, overlaps, sub,
)


angle = cmp_to_key(direction_order)


def points(poly):
    return tuple((Fraction(str(x)), Fraction(str(y))) for x, y in poly)


def convex_hull(poly):
    """Extreme points of a nonempty finite set, starting at its least point."""
    ordered = sorted(set(points(poly)))
    if len(ordered) <= 2:
        return ordered
    result = []
    for order in (ordered, reversed(ordered)):
        chain = []
        for p in order:
            while len(chain) >= 2 and det(sub(chain[-1], chain[-2]), sub(p, chain[-2])) <= 0:
                chain.pop()
            chain.append(p)
        result.extend(chain[:-1])
    return result


def unit_ray(x, y):
    """Choose the same rational representative for all positive multiples."""
    scale = max(abs(x), abs(y))
    if not scale:
        raise ValueError("Repeated vertex")
    return x/scale, y/scale


def normal_lists(polygon, cap, metric=1):
    """Return four sorted lists of (ray, cap, edge index, quarter-turns)."""
    if not polygon:
        raise ValueError("Each level needs at least one point")
    if len(polygon) == 1:
        for _ in range(4):
            yield []
        return
    # A segment has two antipodal events, one for each directed copy.
    normals = []
    for p, q in edges(polygon):
        dx, dy = sub(q, p)
        # With squared lengths x² + metric*y² this is the outward normal.
        normals.append(unit_ray(metric*dy, -dx))
    # A closed chain is strictly convex CCW if all turns are in (0,pi)
    # and its normal directions make exactly one positive revolution.
    if len(polygon) > 2 and (any(det(a, b) <= 0 for a, b in edges(normals))
            or sum(direction_order(a, b) > 0 for a, b in edges(normals)) != 1):
        raise ValueError("Supply strictly convex counterclockwise polygons")
    for j in range(4):
        start = min(range(len(normals)), key=lambda i: angle(normals[i]))
        yield [(normals[i % len(normals)], cap, i % len(normals), j)
               for i in range(start, start+len(normals))]
        if metric == 1:
            normals = [(-y, x) for x, y in normals]
        else:
            normals = [unit_ray(-metric*y, x) for x, y in normals]


class Directions:
    """Cyclic ranks of events and their quarter-turns.

    Differences of ranks are used only for order, or compared with multiples
    of Q. Rotation by a quarter-turn is exactly addition of Q modulo 4Q.
    """

    def __init__(self, bottom, top, *, metric=1):
        # The spatial selector can use an orthogonal basis of unequal lengths.
        if metric <= 0:
            raise ValueError("The squared basis length ratio must be positive")
        self.metric = metric
        self.caps = caps = (points(bottom), points(top))
        self.bases = tuple(c for c in (0, 1) if len(caps[c]) >= 3)
        if not self.bases and (not all(len(p) == 2 for p in caps)
                               or not det(*(sub(p[1], p[0]) for p in caps))):
            raise ValueError("The two levels must span a three-dimensional solid")
        n = len(caps[0])
        vertices = (tuple(range(n)), tuple(range(n, n+len(caps[1]))))
        # Slots 0 and 1 are reserved even for levels that are not facets.
        self.faces = [vertices[0][::-1], vertices[1]]
        streams = [stream for c in (0, 1) for stream in normal_lists(caps[c], c, metric)]
        # The tail of the first edge supports its cap up to that edge's normal.
        active = [streams[4*c][0][2] if streams[4*c] else 0 for c in (0, 1)]
        self.names = ["B", "A"]
        self.rays, self.gaps = [], []
        self.rank, self.native = {}, {}
        ordered = merge(*streams, key=lambda rec: angle(rec[0]))
        for n, group in groupby(ordered, key=lambda rec: rec[0]):
            b, a = (caps[c][active[c]] for c in (0, 1))
            rank = len(self.rays)
            self.rays.append(n)
            self.gaps.append(self.inner(n, sub(a, b)))
            owners = {c: i for _, c, i, j in group if not j}
            if not owners:
                continue
            face = len(self.names)
            self.rank[face] = rank
            self.native[face] = tuple(sorted(owners))
            self.names.append("/".join(self.names[c]+str(owners[c]) for c in self.native[face]))
            # On the lower plane the edge runs forward, on the upper backward.
            sections = [[vertices[c][active[c]]] for c in (0, 1)]
            for c, index in owners.items():
                active[c] = (index+1) % len(caps[c])
                sections[c].append(vertices[c][active[c]])
            self.faces.append(tuple(sections[0]+sections[1][::-1]))
        self.Q = len(self.rays) // 4
        self.sides = range(2, len(self.names))
        self.facets = self.bases + tuple(self.sides)

    def inner(self, u, v):
        if self.metric == 1:
            return dot(u, v)
        return u[0]*v[0] + self.metric*u[1]*v[1]

    def gap(self, rank):
        """Support difference with an unnormalized normal. Only its sign matters."""
        return self.gaps[rank]

    def neighbor(self, i, sign):
        return self.sides[(self.sides.index(i) + sign) % len(self.sides)]

    def marked(self, i):
        """A trapezoid, or a triangle bordering a triangle of the other cap."""
        if len(self.native[i]) == 2:
            return True
        opposite = (1-self.native[i][0],)
        return any(self.native[self.neighbor(i, s)] == opposite for s in (1, -1))

    def score(self, record):
        i, c = record
        r = self.rank[i]
        n = self.rays[r]
        g = (1 - 2*c) * self.gap(r)
        return g * abs(g) / self.inner(n, n)  # Strictly increasing signed square.

    def least(self, marked_only=False):
        return min(((i, c) for i in self.sides if not marked_only or self.marked(i)
                    for c in self.native[i]), key=self.score)


@dataclass(frozen=True)
class Tree:
    case: str
    base: int
    direction: Optional[int]
    root: int
    lid_face: Optional[int]
    hinges: tuple

    def named(self, solid):
        return dict(case=self.case, base=solid.names[self.base],
                    direction={1: "ccw", -1: "cw", None: None}[self.direction],
                    root=solid.names[self.root],
                    lid_face=None if self.lid_face is None else solid.names[self.lid_face],
                    hinges=[[solid.names[i], solid.names[j]] for i, j in self.hinges])


class Walk:
    """Events measured from a chosen base edge in either direction."""

    def __init__(self, directions, base, root, sign):
        self.d = directions
        self.Q = directions.Q
        self.base, self.sign = base, sign
        self.start = directions.rank[root]
        sides = directions.sides
        k = sides.index(root)
        self.f = [sides[(k + sign*i) % len(sides)] for i in range(len(sides)+1)]
        self.x = [(sign*(directions.rank[i]-self.start)) % (4*self.Q)
                  for i in self.f[:-1]] + [4*self.Q]
        self.bottom = [base in directions.native[i] for i in self.f]
        self.upper = [1-base in directions.native[i] for i in self.f]
        self.first = self.upper.index(True) if any(self.upper) else None
        self.eta = self.x[self.first] if self.first is not None else None

    def gap(self, x):
        return (1-2*self.base)*self.d.gap((self.start+self.sign*x) % (4*self.Q))

    def last(self, x):
        return max(i for i, a in enumerate(self.x) if a <= x)

    def crossing(self, x):
        """Return the last event strictly before the first zero, if any.

        Between consecutive tests the gap is a sinusoid on less than a
        half-turn. Two strictly negative endpoints exclude a zero inside.
        """
        for i, a in enumerate(self.x):
            if a > x:
                return i-1 if self.gap(x) >= 0 else None
            if self.gap(a) >= 0:
                return i-1
        raise ValueError("Sweep outside one revolution")

    def tree(self, case, stop=None, lid_face=None):
        """Join a prefix, its terminal fan if present, and all complete gaps."""
        f, x, q = self.f, self.x, self.Q
        hinges = [(self.base, f[0])]
        if 1-self.base in self.d.bases:
            if lid_face is None:
                lid_face = f[self.first]
            hinges.append((1-self.base, lid_face))
        if stop is not None:
            hinges.extend((f[j-1], f[j]) for j in range(1, stop+1))
            left = self.bottom.index(True, stop+1)
            hinges.extend((f[j+1], f[j]) for j in range(stop+1, left))
        else:
            left = 0
        while left < len(f)-1:
            if left:
                hinges.append((self.base, f[left]))
            right = self.bottom.index(True, left+1)
            lo, hi = max(x[left], x[right]-q), min(x[right], x[left]+q)
            split = max(lo, min(2*q, hi))
            for j in range(left+1, right):
                # At the initial quarter-turn assign the hinge edge to zero.
                prefix = x[j] < split or (x[j] == split and split <= 2*q)
                hinges.append((f[j-1 if prefix else j+1], f[j]))
            left = right
        return Tree(case, self.base, self.sign, f[0], lid_face, tuple(hinges))


def petal_at(d, root, base, sign):
    """Build the petal tree at a minimizing marked edge in a valid direction."""
    w = Walk(d, base, root, sign)
    if w.upper[0]:
        return w.tree("shared")
    if w.first != 1 or w.bottom[1]:
        raise ValueError("The next face must be an upper triangle")
    if w.eta > d.Q:
        # Only this upper triangle is assigned to the initial bottom face.
        return w.tree("adjacent-wide", 1)
    return w.tree("adjacent")


def choose_petal(d):
    """The marked-edge construction. Every edge of the selected base stays."""
    if len(d.bases) == 1:
        return choose_prescribed(d, d.bases[0])
    if not d.bases:
        # Two skew segments give a tetrahedron. Take any triangular base.
        base, *others = d.sides
        return Tree("tetrahedron", base, None, others[0], None,
                    tuple((base, i) for i in others))
    root, base = d.least(marked_only=True)
    sign = 1 if d.native[d.neighbor(root, 1)] == (1-base,) else -1
    return petal_at(d, root, base, 1 if len(d.native[root]) == 2 else sign)


def prescribed_roots(d, base):
    """All highest-scoring marked roots on the prescribed cap."""
    marked = [i for i in d.sides if base in d.native[i] and d.marked(i)]
    best = min(d.score((i, base)) for i in marked)
    return [i for i in marked if d.score((i, base)) == best]


def prescribed_signs(d, root, base):
    """Admissible walks. A positive turn needs a nonpositive tangent q."""
    if len(d.native[root]) == 2:
        return [1, -1]
    x = d.rank[root]
    v = d.rays[x]
    result = []
    for sign in (1, -1):
        neighbor = d.neighbor(root, sign)
        if d.native[neighbor] != (1-base,):
            continue
        y = d.rank[neighbor]
        # This is q sin(eta) times |v|^2 times the other normal's length.
        value = (1-2*base)*(d.gap(y)*d.inner(v, v) - d.gap(x)*d.inner(v, d.rays[y]))
        if value <= 0 or d.score((neighbor, 1-base)) >= d.score((root, base)):
            result.append(sign)
    return result


def prescribed_at(d, root, base, sign):
    """Height-independent petal tree at an admissible root and direction."""
    if sign not in prescribed_signs(d, root, base):
        raise ValueError("Expected an admissible prescribed-base direction")
    neighbor = d.neighbor(root, sign)
    if (len(d.native[root]) == 2
            or d.score((neighbor, 1-base)) >= d.score((root, base))):
        return petal_at(d, root, base, sign)
    w = Walk(d, base, root, sign)
    # Attach the first fan through angle eta+pi/2. The first bottom face
    # beyond that fan still attaches to the base, even if it lies closer.
    right = w.bottom.index(True, 1)
    stop = min(right-1, w.last(w.eta+w.Q))
    return w.tree("adjacent-positive", stop)


def choose_prescribed(d, base=0):
    if base not in d.bases:
        raise ValueError("A prescribed base must be a polygon")
    if len(d.bases) == 1:
        # There is no lid. Use only ordinary fan splits.
        root = min((i for i in d.sides if base in d.native[i]),
                   key=lambda i: d.score((i, base)))
        case = "pyramid" if len(d.caps[1-base]) == 1 else "segment"
        return Walk(d, base, root, 1).tree(case)
    root = prescribed_roots(d, base)[0]
    signs = prescribed_signs(d, root, base)
    if not signs:
        raise ArithmeticError("No admissible direction at a maximizing mark")
    return prescribed_at(d, root, base, signs[0])


def choose_tree(d):
    """The alternative strip construction, which can release base edges."""
    if len(d.bases) < 2:
        raise ValueError("The strip construction requires two polygons")
    q = d.Q
    root, base = d.least()
    walks = [Walk(d, base, root, s) for s in (1, -1)]
    if walks[0].upper[0]:
        return walks[0].tree("shared")
    for w in walks:
        if w.first == 1 and not w.bottom[1]:
            if w.eta <= q:
                return w.tree("adjacent")
            return w.tree("adjacent-wide", 1)

    w, reverse = walks
    if w.crossing(w.eta) is not None:
        w, reverse = reverse, w
    if w.crossing(w.eta) is not None:
        raise ArithmeticError("Neither walk reaches its first upper edge negatively")
    z = max(w.eta, q)
    stop = w.crossing(z)
    if stop is not None:
        return w.tree("first-zero", stop)
    m = max(i for i in range(w.last(z)+1) if w.bottom[i])
    right = w.x[w.bottom.index(True, m+1)]
    if right <= 3*q and right <= 2*q+w.eta:
        c = max(z, right-q)
        stop = w.crossing(c)
        if stop is not None:
            return w.tree("long-zero", stop)
        return w.tree("quarter" if c == q else "long", w.last(c))

    back = Walk(d, base, w.f[m], -w.sign)
    if w.eta > q:
        # The first forward upper edge belongs to the ordinary fan from
        # the new root. The backward prefix contains just bottom triangles
        # after the root. Its terminal fan is empty.
        return back.tree("late-rebase", back.last(q), w.f[w.first])
    if reverse.eta <= q-w.eta:
        stop = reverse.crossing(q)
        if stop is not None:
            return reverse.tree("reverse-zero", stop)
        return reverse.tree("reverse-quarter", reverse.last(q))
    return back.tree("early-rebase", back.last(q))


def incident_edges(faces, indices):
    """For each ordered pair of adjacent faces, orient the edge as in the second."""
    incident = {(a, b): i for i in indices for a, b in edges(faces[i])}
    return {(incident[b, a], i): (a, b) for (a, b), i in incident.items()}


def petal_schedule(d, tree):
    """List candidate rotations and the fans requiring an inward rotation.

    For an arbitrary petal tree, verify the embedding and the conditions of
    the motion proposition before using this schedule (see open_petal.py).

    Each tuple is (action, fixed face, moving face). The moving face carries
    its entire subtree. Positive rotation uses the directed edge on that face.
    """
    base = tree.base
    neighbors = {i: [] for i in d.facets}
    for i, j in tree.hinges:
        neighbors[i].append(j)
        neighbors[j].append(i)
    if not d.bases:  # Tetrahedron given by two skew segments.
        return [("petal", base, i) for i in neighbors[base]], []
    lid = 1-base if tree.lid_face is not None else None
    steps, inward = [], []
    petals = [i for i in neighbors[base] if lid is None or i != tree.root]
    if lid is not None:
        petals.append(tree.root)  # The reverse fan of the bridge must also wait.
    for face in petals:
        forward = None
        bridge = lid is not None and face == tree.root
        for first in neighbors[face]:
            if first in (base, lid):
                continue
            sign = 1 if d.neighbor(face, 1) == first else -1
            chain = []
            parent, child = face, first
            while True:
                if d.neighbor(parent, sign) != child or d.native[child] != (1-base,):
                    raise ValueError("Expected a fan of consecutive upper triangles")
                chain.append((parent, child))
                rest = [k for k in neighbors[child] if k not in (parent, lid)]
                if not rest:
                    break
                parent, (child,) = child, rest
            if bridge and sign == tree.direction:
                forward = chain
            else:
                inward.append((face, sign, tuple(j for _, j in chain)))
                steps.extend(("fan", i, j) for i, j in reversed(chain))
        if not bridge:
            steps.append(("petal", base, face))
        else:
            steps.append(("roll", base, face))
            chain = forward or []
            if tree.lid_face != face:
                count = [child for _, child in chain].index(tree.lid_face) + 1
                steps.extend(("roll", i, j) for i, j in chain[:count])
                chain = chain[count:]
            steps.append(("lid", tree.lid_face, lid))
            steps.extend(("roll", i, j) for i, j in chain)
    if (len(steps) != len(tree.hinges) or
            {frozenset((i, j)) for _, i, j in steps} != set(map(frozenset, tree.hinges))):
        raise ValueError("Steps do not open exactly the retained hinges")
    return steps, inward


def short_fan(d, face, sign, fan):
    return sign*(d.rank[fan[-1]]-d.rank[face]) % (4*d.Q) <= d.Q


def opening_steps(d, tree):
    """The prescribed-base and free-choice constructions use only short inward fans."""
    steps, inward = petal_schedule(d, tree)
    if not all(short_fan(d, *f) for f in inward):
        raise ValueError("Expected all inward fans to span at most a quarter-turn")
    return steps


def name_steps(d, steps, labels=None):
    """Name each move and its oriented hinge in terms of input vertices."""
    if labels is None:
        labels = vertex_labels(d)
    links = incident_edges(d.faces, d.facets)
    return [dict(action=action, fixed=d.names[i], moving=d.names[j],
                 axis=[labels[v] for v in links[i, j]])
            for action, i, j in steps]


def opening_order(d, tree, labels=None):
    return name_steps(d, opening_steps(d, tree), labels)


def vertex_labels(d):
    return [name+str(i) for name, cap in zip("ba", d.caps) for i in range(len(cap))]


def physical_edges(d, tree, labels=None):
    """List the original facets and all physical hinges and cuts in linear time."""
    if labels is None:
        labels = vertex_labels(d)
    links = incident_edges(d.faces, d.facets)
    kept = set(tree.hinges)
    return dict(facets={d.names[i]: [labels[v] for v in d.faces[i]] for i in d.facets},
                uncut=[[labels[v] for v in links[link]] for link in tree.hinges],
                cuts=[[labels[a], labels[b]] for (i, j), (a, b) in links.items()
                      if i < j and (i, j) not in kept and (j, i) not in kept])


class ThinSolid(Prismatoid):
    """Use only the genuine facets when one or both levels have zero area."""

    def __init__(self, d, h2):
        self.h2 = Fraction(str(h2))
        if self.h2 <= 0:
            raise ValueError("The squared height must be positive")
        self.xy = d.caps[0] + d.caps[1]
        self.levels = (0,)*len(d.caps[0]) + (1,)*len(d.caps[1])
        self.faces = [d.faces[i] for i in d.facets]
        self.names = [d.names[i] for i in d.facets]
        self.hinges = incident_edges(self.faces, range(len(self.faces)))

    def root(self):
        a, b, *others = self.faces[0]
        u = sub(self.xy[b], self.xy[a])
        length = Radical.sqrt(dot(u, u) + self.h2 * (self.levels[b]-self.levels[a])**2)
        zero = Radical.rational(Fraction(0))
        position = {a: (zero, zero), b: (length, zero)}
        for v in others:
            along, across = self.coefficients(a, b, v)
            position[v] = (length.scale(along), across * length)
        return position


def development_input(d, tree, h2):
    """Reindex the tree on actual facets, independently reconstructing polygon pairs."""
    if d.metric != 1:
        raise ValueError("Use the spatial vertices for a non-unit metric")
    if len(d.bases) == 2:
        solid = Prismatoid(*d.caps, h2)
        if (solid.names != d.names or solid.native != d.native or
                any(set(edges(a)) != set(edges(b)) for a, b in zip(solid.faces, d.faces))):
            raise ArithmeticError("Inconsistent oriented facets")
        return solid, tree
    index = {face: i for i, face in enumerate(d.facets)}
    return ThinSolid(d, h2), replace(tree, base=index[tree.base], root=index[tree.root],
                                     hinges=tuple((index[i], index[j]) for i, j in tree.hinges))


def develop(solid, tree):
    """Develop the actual 3D faces starting from the first facet."""
    neighbors = [[] for _ in solid.faces]
    if len(tree.hinges) != len(solid.faces)-1:
        raise ValueError("Wrong number of hinges")
    for i, j in tree.hinges:
        if (i, j) not in solid.hinges:
            raise ValueError("Hinge is not a polyhedron edge")
        neighbors[i].append(j)
        neighbors[j].append(i)
    positions = {0: solid.root()}
    order = [0]
    for i in order:
        for j in neighbors[i]:
            if j not in positions:
                positions[j] = solid.attach(i, positions[i], j)
                order.append(j)
    if len(order) != len(solid.faces):
        raise ValueError("Disconnected face tree")
    return [tuple(positions[i][v] for v in face) for i, face in enumerate(solid.faces)]


def check_contacts(solid, tree, polygons):
    """Once interiors are disjoint, any extra contact includes a vertex.

    Intersection of two such convex polygons is empty, a point or a segment.
    Every endpoint of a nonempty intersection is a vertex of one polygon.
    """
    parent = {(i, v): (i, v) for i, f in enumerate(solid.faces) for v in f}

    def find(key):
        while parent[key] != key:
            parent[key] = parent[parent[key]]
            key = parent[key]
        return key

    for i, j in tree.hinges:
        for v in solid.hinges[i, j]:
            parent[find((i, v))] = find((j, v))
    for i, polygon in enumerate(polygons):
        lines = [(a, sub(b, a)) for a, b in edges(polygon)]
        for j, other in enumerate(polygons):
            if i == j:
                continue
            for v, p in zip(solid.faces[j], other):
                if (i, v) in parent and find((i, v)) == find((j, v)):
                    continue
                if all(det(direction, sub(p, origin)).sign() >= 0 for origin, direction in lines):
                    raise ArithmeticError(f"Extra contact between {solid.names[i]} and {solid.names[j]}")


def verify(solid, tree):
    """Exact separating-axis and vertex incidence tests at one height."""
    polygons = develop(solid, tree)
    count = 0
    for i, j in combinations(range(len(polygons)), 2):
        if overlaps(polygons[i], polygons[j]):
            raise ArithmeticError(f"Overlap of {solid.names[i]} and {solid.names[j]}")
        count += 1
    check_contacts(solid, tree, polygons)
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=argparse.FileType("r"), nargs="?", default=sys.stdin)
    parser.add_argument("--height", action="append", type=Fraction, default=[],
                        help="also check this positive rational height, repeatable")
    parser.add_argument("--cuts", action="store_true",
                        help="list facets, retained edges and cuts by original vertex names")
    parser.add_argument("--order", action="store_true",
                        help="list the hinge rotations for opening the petal net")
    parser.add_argument("--hull", action="store_true",
                        help="take the convex hull of each input list of points first")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--strip", action="store_true",
                      help="use the longer strip construction instead of petals")
    mode.add_argument("--base", choices=("B", "A"),
                      help="keep all edges of the named cap (B is bottom, A is top)")
    args = parser.parse_args()
    if args.order and args.strip:
        parser.error("--order requires the petal construction")
    try:
        data = json.load(args.input, parse_float=Fraction)
        caps = (points(data["bottom"]), points(data["top"]))
        d = Directions(*map(convex_hull, caps)) if args.hull else Directions(*caps)
        if args.base:
            tree = choose_prescribed(d, ("B", "A").index(args.base))
        else:
            tree = choose_tree(d) if args.strip else choose_petal(d)
        answer = tree.named(d)
        if args.hull:
            labels = []
            for name, cap, hull in zip("ba", caps, d.caps):
                original = {p: i for i, p in reversed(list(enumerate(cap)))}
                labels.append([name+str(original[p]) for p in hull])
            answer["hulls"] = dict(zip("BA", labels))
        vertices = labels[0]+labels[1] if args.hull else None
        if args.cuts:
            answer.update(physical_edges(d, tree, vertices))
        if args.order:
            answer["opening"] = opening_order(d, tree, vertices)
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as error:
        parser.error(f"invalid input ({error})")
    heights = args.height
    try:
        if "height" in data:
            heights.append(Fraction(data["height"]))
        if any(h <= 0 for h in heights):
            parser.error("heights must be positive")
        squares = [h*h for h in heights]
        if "height_squared" in data:
            squares.append(Fraction(data["height_squared"]))
            if squares[-1] <= 0:
                parser.error("the squared height must be positive")
    except (TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(f"invalid height ({error})")
    if squares:
        checked = {}
        for h2 in dict.fromkeys(squares):
            checked[str(h2)] = verify(*development_input(d, tree, h2))
        answer["verified_pairs_by_squared_height"] = checked
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
