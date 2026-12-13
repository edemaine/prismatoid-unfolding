"""Check the seed's flat slit and split endpoints for unbounded refinements."""

from collections import defaultdict
from itertools import combinations

from net import Q, det, edges, sub
from verify_bridge_cuts import A, B, FACES, LEVELS, make_net

POINTS = B + A
SMALL = {(0, 4), (4, 5), (1, 5), (0, 2), (1, 7), (0, 8), (1, 9),
         (3, 4), (5, 6)}
LARGE = {(0, 2), (0, 4), (0, 6), (0, 8), (1, 5),
         (3, 4), (4, 5), (6, 7), (8, 9)}
SMALL_SPLITS = {(0, 2): 3, (0, 4): 1, (0, 8): 2,
                (1, 5): 4, (1, 7): 6, (1, 9): 7}
LARGE_SPLITS = {(0, 2): 3, (0, 4): 0, (0, 6): 2,
                (0, 8): 3, (1, 5): 5}


def check_flat():
    """The two copies of a3 are the only new coincident vertex copies."""
    net = make_net(SMALL)
    copies = defaultdict(set)
    for tag, label in net.flat.items():
        copies[label].add(net.copies[tag])
    repeats = [z for z in copies.values() if len(z) > 1]
    assert repeats == [{net.copies[2, 7], net.copies[3, 7]}]
    assert {tag for tag, c in net.copies.items() if c in repeats[0]} == {
        (2, 7), (3, 7)}
    assert net.copies[2, 0] == net.copies[3, 0]
    pos = net.develop(Q(0))
    for i, j in combinations(range(len(FACES)), 2):
        # Strict on every opposite vertex except those certified to equal
        # an endpoint of the supporting edge by the reflection words.
        ok = False
        for p, q in ((i, j), (j, i)):
            for a, b in edges(FACES[p]):
                u = sub(pos[p][b], pos[p][a])
                if all(det(u, sub(pos[q][c], pos[p][a])).hi < 0
                       for c in FACES[q]
                       if net.flat[q, c] not in (net.flat[p, a], net.flat[p, b])):
                    ok = True
                    break
            if ok:
                break
        assert ok, (i, j)
    return net


def sector_faces(tree, initial, forbidden, v):
    """Connected hinge fan at v on one side of the designated cap edge."""
    seen = {initial}
    todo = [initial]
    while todo:
        i = todo.pop()
        for a, b in tree:
            j = b if i == a else a if i == b else None
            if j is not None and j not in seen and j != forbidden and v in FACES[j]:
                todo.append(j)
                seen.add(j)
    return tuple(sorted(seen))


def angle_data(face, v):
    """Squared lengths, dot product and squared cross product, affine in h^2."""
    cycle = FACES[face]
    i = cycle.index(v)
    a, b = cycle[i-1], cycle[(i+1) % len(cycle)]
    (x, y), (z, w) = (sub(POINTS[k], POINTS[v]) for k in (a, b))
    d, e = LEVELS[a]-LEVELS[v], LEVELS[b]-LEVELS[v]
    norms = sorted(((x*x+y*y, d*d), (z*z+w*w, e*e)))
    dot = (x*z+y*w, d*e)
    cross2 = ((x*w-y*z)**2, (e*x-d*z)**2+(e*y-d*w)**2)
    return norms, dot, cross2


def acute(face, v, tmin):
    _, (d, e), _ = angle_data(face, v)
    # D(t)=d+e*t is strictly positive on [tmin,infinity).
    return e >= 0 and d + e*tmin > 0


def check_splits(tree, splits, tmin):
    assert set(splits) == {ij for ij in tree if ij[0] in (0, 1)}
    triples = set()
    for (cap, side), v in splits.items():
        assert v in FACES[cap] and v in FACES[side]
        for group in (sector_faces(tree, cap, side, v),
                      sector_faces(tree, side, cap, v)):
            if len(group) == 3:
                triples.add((v, group))
            else:
                # Every individual angle is <pi. For two angles it suffices
                # for one to be acute to guarantee their total is <3pi/2.
                assert len(group) == 1 or (len(group) == 2 and
                                           any(acute(f, v, tmin) for f in group))
    return triples


def verify():
    check_flat()
    # At b0, the F2 and F3 blocks both point into the forward half-plane
    # of the limiting slit direction. This just needs two strict acute angles.
    assert acute(2, 0, 0) and acute(3, 0, 0)

    small = check_splits(SMALL, SMALL_SPLITS, 0)
    assert small == {(1, (4, 5, 6)), (4, (3, 4, 5))}
    # At b1, F4 < pi/3 through t=256, F5 < pi/6 for every t>=0.
    n4, d4, _ = angle_data(4, 1)
    assert n4 == [(50, 0), (208, 1)] and d4 == (92, 0)
    assert 4*92**2 > 50*(208+256)
    _, d5, c5 = angle_data(5, 1)
    assert d5 == (164, 1) and c5 == (144, 10)
    assert 164**2 > 3*144 and 2*164 > 3*10
    # At a0 the obtuse F3 angle and the acute F5 angle sum to <pi.
    n3, d3, _ = angle_data(3, 4)
    n5, d5, _ = angle_data(5, 4)
    assert n3 == [(1, 0), (74, 1)] and d3 == (-5, 0)
    assert n5 == [(10, 0), (208, 1)] and d5 == (44, 0)
    assert 25*10*208 < 44**2*74 and 25*10 < 44**2
    assert acute(4, 4, 0)

    large = check_splits(LARGE, LARGE_SPLITS, 256)
    assert large == {(3, (0, 8, 9))}
    assert all(acute(f, 3, 256) for f in (0, 8, 9))
    # The short-bridge alternative keeps the subedges incident to b1-a0.
    short_splits = {**SMALL_SPLITS, (0, 4): 0, (1, 5): 5}
    assert check_splits(SMALL, short_splits, 0) == set()
    # Strict orientation signs for the split flat slit, in the base
    # development (x,y) -> (x,-y).
    base_frame = [(x, -y) for x, y in POINTS]
    from_b0 = [sub(p, base_frame[0]) for p in base_frame]
    slit = from_b0[7]
    tangent = from_b0[1]
    outward = (-tangent[1], tangent[0])
    assert (det(slit, from_b0[4]), det(slit, from_b0[3]),
            det(slit, outward)) == (-7, 68, -49)
    # Both actual subedges through b0 have positive limiting support
    # difference, and the limiting side normals span positive area.
    normals = []
    for i, j, apex, value in ((3, 0, 7, 68), (0, 1, 4, 44)):
        dx, dy = sub(POINTS[j], POINTS[i])
        n = (dy, -dx)
        r = sub(POINTS[apex], POINTS[i])
        assert n[0]*r[0]+n[1]*r[1] == value
        normals.append(n)
    assert det(*normals) == 22
    _, (d, e), _ = angle_data(4, 0)
    assert d < 0 and e == 0

    print('Verified all 45 flat face pairs, the sole slit b0-a3, the '
          'endpoint sectors on both height ranges, and the signs '
          'preserving the two-triangle bridge.')


if __name__ == '__main__':
    verify()
