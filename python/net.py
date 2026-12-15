"""Certified developments and separating-axis checks for convex prismatoids."""

from functools import lru_cache
from itertools import combinations

from dyadic import Interval, Jet, UNIT

if not __debug__:
    raise RuntimeError("Run without -O or -OO: the verifier requires assertions")
Q = Interval.integer


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def edges(face):
    return zip(face, face[1:] + face[:1])


def check_hull(xy, levels, faces, outline):
    # Strictly expose each listed face at unit height. All positive heights
    # preserve the incidences by invertible vertical scaling.
    for face in faces:
        a, b, c = face[:3]
        u, v = sub(xy[b], xy[a]), sub(xy[c], xy[a])
        dz, ez = Q(levels[b] - levels[a]), Q(levels[c] - levels[a])
        nx, ny, nz = u[1]*ez - v[1]*dz, v[0]*dz - u[0]*ez, det(u, v)
        for k in range(len(xy)):
            if k not in face:
                d = sub(xy[k], xy[a])
                assert (nx*d[0] + ny*d[1] + nz*Q(levels[k] - levels[a])).hi < 0
    # Faces 0 and 1 are respectively the clockwise bottom and CCW top.
    assert {levels[v] for v in faces[0]} == {0}
    assert {levels[v] for v in faces[1]} == {1}
    for f, points in ((faces[0][::-1], faces[0]), (faces[1], faces[1]),
                      (outline, range(len(xy)))):
        for a, b in edges(f):
            for c in points:
                if c not in (a, b):
                    assert det(sub(xy[b], xy[a]), sub(xy[c], xy[a])).lo > 0
    directed = {(a, b) for f in faces for a, b in edges(f)}
    assert len(directed) == sum(map(len, faces))
    assert all((b, a) in directed for a, b in directed)
    assert len({levels[v] for v in outline}) == 2


def tree(faces, cuts):
    opposite = {(a, b):k for k, f in enumerate(faces) for a, b in edges(f)}
    assert all((a, b) in opposite for a, b in cuts)
    queue, hinges, visited = [0], [], {0}
    copies = {(k, v):(k, v) for k, f in enumerate(faces) for v in f}

    def root(tag):
        while copies[tag] != tag:
            tag = copies[tag]
        return tag

    for k in queue:
        for a, b in edges(faces[k]):
            child = opposite[b, a]
            if tuple(sorted((a, b))) in cuts or child in visited:
                continue
            visited.add(child)
            queue.append(child)
            # (b,a) appears in the CCW boundary of the developed child.
            hinges.append((k, child, b, a))
            for v in (a, b):
                copies[root((child, v))] = root((k, v))
    assert len(visited) == len(faces)
    assert (sum(map(len, faces)) // 2) - len(cuts) == len(hinges)
    return hinges, {tag:root(tag) for tag in copies}


def develop_tree(xy, faces, hinges):
    """Construct a prismatoid development from its retained face adjacencies."""
    face_edges = [{tuple(sorted(e)) for e in edges(face)} for face in faces]
    kept = set()
    for i, j in hinges:
        common, = face_edges[i] & face_edges[j]
        kept.add(common)
    top_vertices = set(faces[1])
    levels = tuple(int(v in top_vertices) for v in range(len(xy)))
    return Development(xy, levels, faces, set.union(*face_edges) - kept)


class Development:
    def __init__(self, xy, levels, faces, cuts):
        self.xy = xy
        self.levels = levels
        self.faces = faces
        self.hinges, self.copies = tree(faces, cuts)
        self.flat = self.flat_labels()

    @lru_cache(None)
    def coefficients(self, a, b, c):
        u, v = sub(self.xy[b], self.xy[a]), sub(self.xy[c], self.xy[a])
        d, e = self.levels[b]-self.levels[a], self.levels[c]-self.levels[a]
        cross = det(u, v)
        dz = (u[0]*Q(e)-v[0]*Q(d), u[1]*Q(e)-v[1]*Q(d))
        assert cross.lo > 0 or cross.hi < 0
        return (dot(u, u), Q(d*d), dot(u, v), Q(d*e),
                cross if cross.lo > 0 else -cross, dot(dz, dz))

    def develop(self, t):
        jet = isinstance(t, Jet)
        lift = Jet.constant if jet else lambda x:x
        output = [{v:(lift(self.xy[v][0]), lift(-self.xy[v][1])) for v in self.faces[0]}]
        output.extend({} for _ in self.faces[1:])
        for parent, child, a, b in self.hinges:
            A, B = output[parent][a], output[parent][b]
            u = sub(B, A)
            child_pts = output[child]
            child_pts[a], child_pts[b] = A, B
            for c in self.faces[child]:
                if c in (a, b):
                    continue
                d0, d1, s0, s1, k0, k1 = self.coefficients(a, b, c)
                D, S = lift(d0)+t*lift(d1), lift(s0)+t*lift(s1)
                K = (lift(k0*k0)+t*lift(k1)).sqrt()
                scalar, area = S/D, K/D
                child_pts[c] = (A[0]+scalar*u[0]-area*u[1],
                                A[1]+scalar*u[1]+area*u[0])
        return output

    def flat_labels(self):
        # A flat placed face is the root isometry followed (in composition
        # order) by reflections in selected original footprint edge lines.
        # Crossing a hinge changes this word iff the projected orientations
        # differ. If v is on the last reflection line, that reflection fixes v.
        positive = []
        for face in self.faces:
            a, b, c = face[:3]
            area = det(sub(self.xy[b], self.xy[a]), sub(self.xy[c], self.xy[a]))
            assert area.lo > 0 or area.hi < 0
            positive.append(area.lo > 0)
        words = {0:()}
        for i, j, a, b in self.hinges:
            words[j] = words[i]
            if positive[i] != positive[j]:
                words[j] += (tuple(sorted((a, b))),)
        labels = {}
        for i, face in enumerate(self.faces):
            for v in face:
                w = words[i]
                while w and v in w[-1]:
                    w = w[:-1]
                labels[i, v] = (v, w)
        return labels

    @lru_cache(None)
    def flat_zero(self, i, a, b, j, c):
        return self.flat[j, c] in (self.flat[i, a], self.flat[i, b])

    @lru_cache(None)
    def axes(self, i, j):
        axes_list = []
        for p, q in ((i, j), (j, i)):
            for a, b in edges(self.faces[p]):
                # A glued copy at a hinge endpoint lies exactly on this edge line.
                relevant = tuple(c for c in self.faces[q]
                                 if self.copies[q, c] not in (self.copies[p, a], self.copies[p, b]))
                axes_list.append((p, a, b, q, relevant))
        return axes_list

    def separated(self, pos, ij, near_zero):
        for p, a, b, q, relevant in self.axes(*ij):
            orig = pos[p][a]
            edge = sub(pos[p][b], orig)
            for c in relevant:
                sign = det(edge, sub(pos[q][c], orig))
                if near_zero:
                    if sign.value.hi < 0:
                        continue
                    if sign.derivative.hi < 0 and self.flat_zero(p, a, b, q, c):
                        continue
                elif sign.hi < 0:
                    continue
                break
            else:
                return True
        return False

    def verify_range(self, lo, hi, pairs, stats, depth=0):
        stats[0] += 1
        stats[1] = max(stats[1], depth)
        t = Interval(lo, hi)
        pos = self.develop(Jet(t, Q(1)) if lo==0 else t)
        unresolved = [ij for ij in pairs if not self.separated(pos, ij, lo==0)]
        if unresolved:
            mid = (lo+hi)//2
            assert lo < mid < hi, (lo, hi, unresolved)
            self.verify_range(lo, mid, unresolved, stats, depth+1)
            self.verify_range(mid, hi, unresolved, stats, depth+1)

    def verify_heights(self, min_exponent, max_exponent):
        """Cover t=h*h from zero through 2**max_exponent."""
        pairs = list(combinations(range(len(self.faces)), 2))
        stats = [0, 0]
        bounds = [0] + [UNIT * 2**p if p >= 0 else UNIT // 2**(-p)
                        for p in range(min_exponent, max_exponent+1)]
        for lo, hi in zip(bounds, bounds[1:]):
            self.verify_range(lo, hi, pairs, stats)
        return len(pairs), stats[0], stats[1]


def check_tall_bound(xy, faces, perimeter_bound, diameter_bound, turn_reciprocal,
                     height_cutoff):
    # The diameter is attained at a vertex pair. The positive exterior turn
    # of each base corner is at least its sine. The top supplies the perimeter.
    for a, b in combinations(xy, 2):
        u = sub(a, b)
        assert (Q(diameter_bound**2) - dot(u, u)).lo > 0
    perimeter = Q(0)
    for a, b in edges(faces[1]):
        u = sub(xy[b], xy[a])
        perimeter = perimeter + dot(u, u).sqrt()
    assert (Q(perimeter_bound) - perimeter).lo > 0
    base = faces[0][::-1]
    for n, b in enumerate(base):
        a, c = base[n-1], base[(n+1) % len(base)]
        u, v = sub(xy[b], xy[a]), sub(xy[c], xy[b])
        assert (Q(turn_reciprocal)*det(u, v) - dot(u, u).sqrt()*dot(v, v).sqrt()).lo > 0
    # Section 4 of edge-unfolding.tex. Both tests hold throughout the box.
    # h/D > sqrt(1 + sqrt(3/2)), with positive integer bounds.
    assert 0 < diameter_bound < height_cutoff
    assert 2*(height_cutoff**2-diameter_bound**2)**2 > 3*diameter_bound**4
    assert (2*diameter_bound + 3*perimeter_bound)*turn_reciprocal < height_cutoff
