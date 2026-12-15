"""Check the order and axes of the one-hinge-at-a-time motions.

The checks are combinatorial and use exact arithmetic. The optional --viewer
test also samples the actual JavaScript rotations and checks the flat endpoint
against a separate exact development. The continuous argument is in Section 3 of edge-unfolding.tex.
"""

import argparse
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
import json
import subprocess

from draw_prismatoid import examples, page, record
from exact_development import Radical
from unfold_prismatoid import (
    Directions, choose_petal, choose_prescribed, convex_hull, develop,
    development_input, incident_edges, opening_steps,
)
from verify_prismatoid_grid import trees_for


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def difference(a, b):
    return tuple(x-y for x, y in zip(a, b))


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def scalar(a, b):
    return sum(x*y for x, y in zip(a, b))


def check_axes(d):
    """Positive right-hand rotations about each directed hinge open the dihedral."""
    # At height one. The sign is invariant under positive vertical scaling.
    points = [(*p, z) for z, cap in enumerate(d.caps) for p in cap]
    normals = {}
    for i in d.facets:
        a, b, c = (points[k] for k in d.faces[i][:3])
        n = cross(difference(b, a), difference(c, a))
        require(all(scalar(n, difference(p, a)) <= 0 for p in points), "Inward face")
        normals[i] = n
    for (i, j), (a, b) in incident_edges(d.faces, d.facets).items():
        axis = difference(points[b], points[a])
        require(scalar(axis, cross(normals[j], normals[i])) > 0, "Incorrect hinge orientation")


def check_schedule(d, tree):
    """Reconstruct the tree without any orientation from the schedule."""
    neighbors = {i: [] for i in d.facets}
    for a, b in tree.hinges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    base = tree.base
    order = [base]
    path = {base: ()}
    for a in order:
        for b in neighbors[a]:
            if b not in path:
                path[b] = path[a]+((a, b),)
                order.append(b)
    require(len(path) == len(d.facets), "Tree connectivity")
    steps = opening_steps(d, tree)
    done, all_steps = set(), {path[i][-1] for i in order[1:]}
    lid = 1-base if tree.lid_face is not None else None
    for kind, a, b in steps:
        hinge = (a, b)
        require(hinge in all_steps-done, "Each step must open a new parent-child edge")
        inside = {e for e in all_steps if hinge in path[e[0]]}
        outside = all_steps - inside - {hinge}
        if kind in ("petal", "fan"):
            require(inside <= done, "The moving patch must be flat")
            require(not done.intersection(path[b]), "Pivot must be in its original position")
            if kind == "petal":
                require(a == base and lid != b, "A petal must attach to the base")
            else:
                require(base != a and d.native[b] == (1-base,), "A fan step must move a triangle")
                home = path[b][0][1]
                for child in [b] + [j for _, j in inside]:
                    span = abs(d.rank[home]-d.rank[child])
                    require(min(span, 4*d.Q-span) <= d.Q, "Inward fan exceeds a quarter-turn")
        elif kind == "roll":
            require(outside <= done, "Stationary pieces must be on the table")
            carried = inside & done
            require(not carried or (a == base and b == tree.root), "Unexpected carried fan")
            for _, j in carried:
                require(set(path[j][1:]) <= done, "Carried fan must be flat against root")
            require(all(e not in path[j] for e in carried for _, j in inside-done),
                    "A folded face is attached through the carried fan")
        elif kind == "lid":
            require(b == lid and not inside and set(path[a]) <= done,
                    "Lid must swing down from the table as a leaf")
        else:
            raise ArithmeticError("Unknown opening step")
        done.add(hinge)
    require(done == all_steps, "Incomplete motion")
    return Counter(kind for kind, _, _ in steps)


def below_table():
    """The two exact signed distances in the example in Section 3 of edge-unfolding.tex."""
    name, b, a, h = next(case for case in examples() if case[0].startswith("Both fans"))
    d = Directions(b, a)
    t = choose_prescribed(d)
    require((d.names[t.root], d.names[t.lid_face]) == ("B1", "A2"), name)
    moves = [(d.names[i], d.names[j]) for _, i, j in opening_steps(d, t)]
    require(moves[:3] == [("B0/A0", "A1"), ("B0/A0", "A4"), ("B", "B0/A0")], name)
    solid, compact = development_input(d, t, h*h)
    coords = develop(solid, compact)
    for face, vertex, pivot, val, coeff, radicand, denominator in (
            ("A4", 4, 0, -29, 3, 2266, 94), ("A1", 2, 1, 11, -1, 13642, 78)):
        i = solid.names.index(face)
        p = coords[i][solid.faces[i].index(len(b)+vertex)]
        # The independent planar development reverses the sign of y.
        dist = (Radical.rational(sum(b[pivot]))-p[0]+p[1])*Radical.sqrt(Fraction(1, 2))
        expected = (Radical.sqrt(76).scale(val)+Radical.sqrt(radicand).scale(coeff))
        require((dist.scale(denominator)-expected).sign() == 0 and dist.sign() < 0, name)
    print("Verified both exact negative distances in the two-fan example")


def grid():
    points = tuple(product(range(3), repeat=2))
    hulls = sorted({tuple(convex_hull(subset))
                    for n in range(1, 10) for subset in combinations(points, n)})
    counts = Counter()
    choices = 0
    for b, a in product(hulls, repeat=2):
        try:
            d = Directions(b, a)
        except ValueError:
            if max(len(a), len(b)) > 2:
                raise
            continue
        check_axes(d)
        for tree in trees_for(d, "prescribed") if len(d.bases) == 2 else (choose_petal(d),):
            counts.update(check_schedule(d, tree))
            choices += 1
    print(f"Grid including ties and lower-dimensional sections: {choices} orders, {counts.total()} steps")
    print(dict(sorted(counts.items())))


def numeric(radical):
    with localcontext() as context:
        context.prec = 60
        return float(sum(Decimal(v.numerator)*Decimal(k).sqrt()/Decimal(v.denominator)
                         for k, v in radical.terms.items()))


def check_editor(geometry):
    """Compare the browser's hulls, cuts, and oriented motion with exact Python."""
    from random import Random
    rng = Random(411)
    square = [(0, 0), (32, 0), (32, 32), (0, 32)]
    samples = [(square, square), (square, [(1, 1), (20, 1), (10, 10)])]
    # Replay the actual Random example generator with a repeatable seed.
    generate = r"""
let seed=411;
const next=()=>((seed=Math.imul(seed,1664525)+1013904223)>>>0)/2**32;
console.log(JSON.stringify(Array.from({length:64},()=>randomFootprints(next))));
"""
    generated = json.loads(subprocess.check_output(
        ["node", "-e", geometry+generate], encoding="utf-8", timeout=15))
    for pair in generated:
        for poly in pair:
            assert len(poly) >= 3 and all(0 <= x <= 32 for p in poly for x in p)
            assert list(map(tuple, poly)) == convex_hull(poly)
    samples.extend(generated)
    for size in (4, 33):
        for _ in range(125):
            samples.append([rng.sample(list(product(range(size), repeat=2)), rng.randrange(3, 13))
                            for _ in range(2)])
    cases = []
    for clouds in samples:
        caps = [convex_hull(ps) for ps in clouds]
        if min(map(len, caps)) < 3:
            continue
        cases.append([clouds, record("custom", *caps, 6)])
    test = r"""
const assert = require("node:assert/strict");
const cases = JSON.parse(require("node:fs").readFileSync(0,"utf8"));
const keys = edges => edges.map(e=>pairKey(...e)).sort();
for (const [clouds,expected] of cases) {
  const item = customExample(clouds.map(hull));
  assert.deepEqual(item.xy,expected.xy);
  for (const [i,v] of item.views.entries()) {
    const ref = expected.views[i];
    for (const k of ["base","root","case","facets","lid_face","opening"])
      assert.deepEqual(v[k],ref[k],JSON.stringify(clouds)+" "+k);
    assert.deepEqual(keys(v.cuts),keys(ref.cuts));
    const m = mechanism(item,v,6);
    for (const p of Object.values(m.pose(m.steps.length)).flat()) assert(Math.abs(p[2])<1e-9);
  }
}
console.log("Editor matched the exact selector for",2*cases.length,"base choices");
"""
    subprocess.run(["node", "-e", geometry+test], input=json.dumps(cases),
                   encoding="utf-8", check=True)


def viewer():
    """Test the rotation code from the viewer without using a browser."""
    html = page([])
    geometry = html.split("const examples = [];", 1)[1].split("// The drawing uses", 1)[0]
    check_editor(geometry)
    cases = []
    for case in examples():
        name, b, a, h = case
        d = Directions(b, a)
        item = record(*case)
        trees = [choose_prescribed(d, base) for base in d.bases] or [choose_petal(d)]
        for view, tree in zip(item["views"], trees, strict=True):
            for m in (Fraction(1, 64), 1, 64):
                height = Fraction(h)*m
                solid, compact = development_input(d, tree, height*height)
                coords = develop(solid, compact)
                expected = {label: [list(map(numeric, poly[face.index(v)]))
                                    for v in d.faces[d.names.index(label)]]
                            for label, face, poly in zip(solid.names, solid.faces, coords, strict=True)}
                cases.append([item["xy"], view, float(height), expected])
    subprocess.run(["node", "-e", geometry+NODE_TEST], input=json.dumps(cases),
                   encoding="utf-8", check=True)


NODE_TEST = r"""
const cases=JSON.parse(require("node:fs").readFileSync(0,"utf8"));
let samples=0, pairs=0, worst=0, tested=0;
// Clip every edge against the plane and inward half-spaces of the other
// polygon. This also checks coplanar cases. A contact can only be a shared
// original vertex or edge whose copies have coincided since the start.
function testContacts(pos,view,scale,lost,tick) {
  const keys=Object.keys(pos), tol=2e-12, slack=2e-7;
  const polygons=mapValues(pos,(p,id)=>{
    const v=p.map(q=>times(q,1/scale)), n=normal(v);
    const half=v.map((a,i)=>[a,unit(cross(n,minus(v[(i+1)%v.length],a)))]);
    return {v,n,half,labels:view.facets[id]};
  });
  function testEdges(f,g,allowed,ids) {
    const a=g.v[0], n=g.n;
    for (let i=0;i<f.v.length;i++) {
      const p=f.v[i], q=f.v[(i+1)%f.v.length];
      const u=dot(n,minus(p,a)), v=dot(n,minus(q,a));
      if (Math.min(u,v)>tol || Math.max(u,v)<-tol) continue;
      let l=0, r=1;
      if (Math.max(Math.abs(u),Math.abs(v))>tol) {
        l=r=Math.abs(u)<=tol ? 0 : Math.abs(v)<=tol ? 1 : u/(u-v);
      }
      for (const [b,m] of g.half) {
        const s=dot(m,minus(p,b)), t=dot(m,minus(q,b));
        if (s < -tol && t < -tol) {l=1;r=0;break}
        if (s < -tol) l=Math.max(l,Math.abs(t)<=tol ? 1 : s/(s-t));
        if (t < -tol) r=Math.min(r,Math.abs(s)<=tol ? 0 : s/(s-t));
        if (l>r+tol) break;
      }
      if (l>r+tol) continue;
      for (const m of [l,r]) {
        const x=lerp(p,q,m);
        let d=Infinity;
        if (allowed.length===1) d=distance(x,allowed[0]);
        if (allowed.length===2) {
          const [a,b]=allowed, dir=minus(b,a);
          d=distance(x,lerp(a,b,clamp(dot(minus(x,a),dir)/dot(dir,dir),0,1)));
        }
        if (d>slack) throw Error("New contact "+ids+" tick "+tick+" distance "+d);
      }
    }
  }
  for(let i=0;i<keys.length;i++)for(let j=0;j<i;j++) {
    const a=polygons[keys[i]], b=polygons[keys[j]];
    const ids=keys[i]+" / "+keys[j];
    const allowed=[];
    for (const [k,name] of a.labels.entries()) {
      const idx=b.labels.indexOf(name);
      if(idx<0)continue;
      const key=ids+"/"+name, dist=distance(a.v[k],b.v[idx]);
      if(dist>tol)lost.add(key);
      if(!lost.has(key))allowed.push(a.v[k]);
    }
    testEdges(a,b,allowed,ids); testEdges(b,a,allowed,ids);
    tested++;
  }
}

function check(error,what) {
  if (!(Math.abs(error)<1e-9)) throw Error(what+" "+error);
}
function distance(p,q) {return Math.hypot(...minus(p,q))}
for (const [xy,view,height,expected] of cases) {
  const {pose,steps,xyz}=mechanism({xy},view,height);
  const start=pose(0), end=pose(steps.length);
  const p=Object.values(end).flat(), q=Object.keys(end).flatMap(id=>expected[id]);
  const scale=Math.max(...p.map(v=>Math.hypot(...v)));
  for (let i=0;i<p.length;i++) {
    check(p[i][2]/scale,"final height");
    for (let j=0;j<i;j++) {
      const err=Math.abs(distance(p[i],p[j])-distance(q[i],q[j]))/scale;
      check(err,"flat endpoint");
      worst=Math.max(worst,err);
      pairs++;
    }
  }
  const lost=new Set();
  for (let tick=0;tick<=12*steps.length;tick++) {
    const t=tick/12, pos=pose(t);
    testContacts(pos,view,scale,lost,tick);
    samples++;
    for (const [id,f] of Object.entries(view.facets)) {
      for (let i=0;i<f.length;i++) {
        if (id===view.base) check(distance(pos[id][i],start[id][i])/scale,"moving base");
        for (let j=0;j<i;j++) {
          check((distance(xyz[f[i]],xyz[f[j]])-distance(pos[id][i],pos[id][j]))/scale,"rigidity");
        }
      }
    }
    for (const {fixed,moving,axis,i,angle} of steps) {
      for (const v of axis) {
        check(distance(pos[fixed][view.facets[fixed].indexOf(v)],
                       pos[moving][view.facets[moving].indexOf(v)])/scale,"hinge");
      }
      const a=normal(pos[fixed]), b=normal(pos[moving]);
      const bend=Math.atan2(Math.hypot(...cross(a,b)),dot(a,b));
      check(bend-angle*(1-clamp(t-i,0,1)),"opening angle");
    }
  }
}
console.log(samples,"poses,",tested,"face pairs,",pairs,"final distances, largest relative-to-scale error",worst);
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true", help="include all grid choices of root and direction")
    parser.add_argument("--viewer", action="store_true", help="check sampled rotations using Node.js")
    args = parser.parse_args()
    below_table()
    total = Counter()
    for name, bottom, top, _ in examples():
        d = Directions(bottom, top)
        check_axes(d)
        for tree in [choose_prescribed(d, base) for base in d.bases] or [choose_petal(d)]:
            total.update(check_schedule(d, tree))
    print(f"Viewer examples: {total.total()} steps", dict(sorted(total.items())), flush=True)
    if args.viewer:
        viewer()
    if args.grid:
        grid()

