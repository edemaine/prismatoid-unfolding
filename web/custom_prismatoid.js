// The editor uses integer coordinates in [0,32]. Even the signed-square
// comparisons (at most 2048^3) fit exactly in JS integer precision.
function hull(points) {
  const sorted = [...points].sort(([x,y],[u,v]) => x-u || y-v);
  if (sorted.length < 2) return sorted;
  function chain(order) {
    const out = [];
    for (const p of order) {
      while (out.length >= 2) {
        const [x,y] = out.at(-2), [u,v] = out.at(-1);
        if ((u-x)*(p[1]-y) > (v-y)*(p[0]-x)) break;
        out.pop();
      }
      out.push(p);
    }
    out.pop();
    return out;
  }
  return chain(sorted).concat(chain(sorted.reverse()));
}

// Vary the size and position of each footprint independently. Keep only
// hull vertices, with enough space between handles to edit them.
function randomFootprints(random=Math.random) {
  const pick = n => Math.floor(random()*n);
  const caps = [];
  const handles = [];
  while (caps.length<2) {
    const width = 12+pick(17), height = 12+pick(17);
    const x = 2+pick(29-width), y = 2+pick(29-height);
    const cloud = Array.from({length:3+pick(14)},()=>
      [x+pick(width+1),y+pick(height+1)]);
    const poly = hull(cloud);
    const twiceArea = poly.reduce((sum,[u,v],i)=>{
      const [a,b] = poly[(i+1)%poly.length];
      return sum+u*b-v*a;
    },0);
    if (twiceArea<100) continue;
    const all = handles.concat(poly);
    if (all.some(([u,v],i)=>all.some(([a,b],j)=>j<i && (u-a)**2+(v-b)**2<9))) continue;
    caps.push(poly);
    handles.push(...poly);
  }
  return caps;
}

// Merge normal events including all quarter-turns, as in Directions in
// unfold_prismatoid.py. One rank interval Q is exactly a right angle.
function customExample(caps) {
  const xy = {}, facets = {}, rays = [];
  const names = ["B","A"];
  const labels = caps.map((poly,c) => poly.map(([x,y],i) => {
    const v = "ba"[c]+i, [u,w] = poly[(i+1)%poly.length];
    xy[v] = [x,y,c];
    let dx = w-y, dy = x-u;
    for (let turn=0; turn<4; turn++) {
      rays.push({dx,dy,c,i,turn});
      [dx,dy] = [-dy,dx];
    }
    return v;
  }));
  facets.B = [...labels[0]].reverse();
  facets.A = labels[1];
  const half = r => +(r.dy<0 || (r.dy===0 && r.dx<0));
  const compare = (a,b) => half(a)-half(b) || a.dy*b.dx-a.dx*b.dy;
  rays.sort(compare);
  const cycle = [];
  for (const r of rays) {
    if (!cycle.length || compare(cycle.at(-1),r))
      cycle.push({...r,rank:cycle.length,edges:[]});
    if (!r.turn) cycle.at(-1).edges[r.c] = r.i;
  }
  const sides = cycle.filter(r => r.edges.length);
  const active = caps.map((_,c) => sides.find(r=>r.edges[c]!=null).edges[c]);
  for (const r of sides) {
    const parts = labels.map((vs,c) => {
      const part = [vs[active[c]]];
      if (r.edges[c]!=null) {
        active[c] = (active[c]+1)%vs.length;
        part.push(vs[active[c]]);
      }
      return part;
    });
    r.id = names.flatMap((name,c)=>r.edges[c]==null ? [] : [name+r.edges[c]]).join("/");
    facets[r.id] = parts[0].concat(parts[1].reverse());
    const [x,y] = xy[parts[0][0]], [u,v] = xy[parts[1][0]];
    const delta = r.dx*(x-u)+r.dy*(y-v);
    r.score = delta*Math.abs(delta);
    r.norm = r.dx*r.dx+r.dy*r.dy;
  }
  const edges = new Map();
  for (const vs of Object.values(facets)) vs.forEach((v,i)=>{
    const u = vs[(i+1)%vs.length];
    edges.set(pairKey(v,u),[v,u]);
  });

  function select(base,c) {
    const lid = names[1-c], n = sides.length, Q = cycle.length/4;
    const bottom = r => r.edges[c]!=null;
    const upper = r => r.edges[1-c]!=null;
    const at = i => sides[(i+n)%n];
    const score = r => c ? -r.score : r.score;
    let root;
    for (const [i,r] of sides.entries()) {
      if (!bottom(r) || (!upper(r) && bottom(at(i-1)) && bottom(at(i+1)))) continue;
      if (!root || score(r)*root.norm > score(root)*r.norm) root = r;
    }
    const start = sides.indexOf(root);
    const positive = r => score(root)*r.norm + score(r)*root.norm < 0;
    let sign = 1;
    if (!upper(root)) {
      sign = [1,-1].find(s => {
        const next = at(start+s);
        if (bottom(next)) return false;
        const rib = facets[root.id].filter(v=>facets[next.id].includes(v));
        const [b,a] = names.map(name=>xy[rib.find(v=>v[0]===name.toLowerCase())]);
        return !positive(next) || s*(1-2*c)*((a[1]-b[1])*root.dx-(a[0]-b[0])*root.dy)<=0;
      });
    }
    const walk = Array.from({length:n+1},(_,i)=>at(start+sign*i));
    const x = walk.map(r=>(sign*(r.rank-root.rank)+4*Q)%(4*Q));
    x[n] = 4*Q;
    const carrier = upper(root) ? root : walk[1];
    const kind = upper(root) ? "shared" : positive(carrier) ? "adjacent-positive" :
      x[1]>Q ? "adjacent-wide" : "adjacent";
    const fans = new Map(sides.filter(bottom).map(r=>[r,[]]));
    for (let left=0,right; left<n; left=right) {
      right = left+1;
      while (!bottom(walk[right])) right++;
      let split = Math.max(x[left],x[right]-Q,Math.min(2*Q,x[right],x[left]+Q));
      const first = left===0 && carrier!==root;
      if (first) split = kind==="adjacent-positive" ? x[1]+Q : Math.max(Q,x[1]);
      let last = left;
      while (last+1<right && (x[last+1]<split ||
        (x[last+1]===split && (first || split<=2*Q)))) last++;
      if (last>left) fans.get(walk[left]).push(walk.slice(left+1,last+1));
      if (last+1<right) fans.get(walk[right]).push(walk.slice(last+1,right).reverse());
    }
    // Flatten ordinary fans leaf first. Leave the bridge for last, roll
    // onto the carrier, open the lid, then finish the forward fan.
    const opening = [], cuts = new Map(edges);
    function step(action,fixed,moving) {
      const vs = facets[moving], parent = facets[fixed];
      const i = vs.findIndex((v,j)=>parent.includes(v) && parent.includes(vs[(j+1)%vs.length]));
      const axis = [vs[i],vs[(i+1)%vs.length]];
      cuts.delete(pairKey(...axis));
      opening.push({action,fixed,moving,axis});
    }
    const petals = walk.slice(1).filter(bottom);
    for (const r of petals) {
      let forward = [];
      for (const fan of fans.get(r)) {
        if (r===root && fan[0]===walk[1]) { forward = fan; continue }
        for (let j=fan.length-1;j>=0;j--)
          step("fan",j ? fan[j-1].id : r.id,fan[j].id);
      }
      step(r===root ? "roll" : "petal",base,r.id);
      if (r!==root) continue;
      if (carrier!==root) step("roll",root.id,carrier.id);
      step("lid",carrier.id,lid);
      let parent = carrier;
      for (const child of forward) {
        if (child!==carrier) step("roll",parent.id,child.id);
        parent = child;
      }
    }
    return {base,facets,opening,cuts:[...cuts.values()],root:root.id,lid_face:carrier.id,case:kind};
  }
  return {xy,height:6,views:names.map(select)};
}
