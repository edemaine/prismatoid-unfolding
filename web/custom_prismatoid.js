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

// Generate a random strictly convex n-gon (or point/segment for n=1,2)
// on a power-of-2 grid inside [2,30]^2 so coordinates stay exact in JS.
function randomPolygon(n, random, handles, other=null) {
  const pick = m => Math.floor(random()*m);
  if (n===1) {
    for (let attempt=0; attempt<60; attempt++) {
      const p = [4+pick(25), 4+pick(25)];
      if (attempt<40 && handles.some(([a,b])=>(p[0]-a)**2+(p[1]-b)**2<9)) continue;
      return [p];
    }
    return [[16,16]];
  }
  if (n===2) {
    for (let attempt=0; attempt<120; attempt++) {
      const p = [2+pick(29), 2+pick(29)], q = [2+pick(29), 2+pick(29)];
      const dx = q[0]-p[0], dy = q[1]-p[1];
      if (dx*dx+dy*dy<100) continue;
      if (other && other.length===2) {
        const odx = other[1][0]-other[0][0], ody = other[1][1]-other[0][1];
        if (Math.abs(dx*ody-dy*odx)<(attempt<80 ? 60 : 1)) continue;
      }
      if (attempt<40 && [p,q].some(([u,v])=>handles.some(([a,b])=>(u-a)**2+(v-b)**2<9))) continue;
      return hull([p,q]);
    }
    return [[4,16],[28,16]];
  }
  const scale = n<=10 ? 1 : n<=20 ? 8 : n<=40 ? 32 : n<=70 ? 128 : 512;
  const half = ([x,y]) => +(y<0 || (y===0 && x<0));
  function diffs(span) {
    const a = Array.from({length:n},()=>pick(span+1)).sort((u,v)=>u-v);
    const min = a[0], max = a[n-1];
    if (min===max) return null;
    const out = [];
    let lo = min, hi = min;
    for (let i=1; i<n-1; i++) {
      if (random()<0.5) { out.push(a[i]-lo); lo = a[i]; }
      else { out.push(hi-a[i]); hi = a[i]; }
    }
    out.push(max-lo, hi-max);
    return out;
  }
  for (let attempt=0; attempt<400; attempt++) {
    const s = attempt<150 ? scale : Math.max(scale, 32);
    const w = (12+pick(17))*s, h = (12+pick(17))*s;
    const x0 = (2+pick(29-w/s))*s, y0 = (2+pick(29-h/s))*s;
    const dx = diffs(w), dy = diffs(h);
    if (!dx || !dy) continue;
    for (let i=n-1; i>0; i--) {
      const j = pick(i+1);
      [dy[i],dy[j]] = [dy[j],dy[i]];
    }
    const vecs = dx.map((x,i)=>[x,dy[i]]);
    if (vecs.some(([x,y])=>x===0 && y===0)) continue;
    vecs.sort((a,b)=>half(a)-half(b) || a[1]*b[0]-a[0]*b[1]);
    let strict = true;
    for (let i=0; i<n; i++) {
      const a = vecs[i], b = vecs[(i+1)%n];
      if (a[0]*b[1]-a[1]*b[0]<=0) { strict = false; break; }
    }
    if (!strict) continue;
    let cx = 0, cy = 0, minX = 0, minY = 0;
    const raw = vecs.map(([vx,vy])=>{
      const p = [cx,cy];
      cx += vx; cy += vy;
      if (cx<minX) minX = cx;
      if (cy<minY) minY = cy;
      return p;
    });
    const poly = hull(raw.map(([px,py])=>[(px-minX+x0)/s,(py-minY+y0)/s]));
    if (poly.length!==n) continue;
    const twiceArea = poly.reduce((sum,[u,v],i)=>{
      const [a,b] = poly[(i+1)%poly.length];
      return sum+u*b-v*a;
    },0);
    if (twiceArea<80) continue;
    if (s===1 && n<=8 && attempt<60) {
      if (poly.some(([u,v],i)=>poly.some(([a,b],j)=>j<i && (u-a)**2+(v-b)**2<9)) ||
          poly.some(([u,v])=>handles.some(([a,b])=>(u-a)**2+(v-b)**2<9))) continue;
    }
    return poly;
  }
  // Fallback: randomly rotated regular n-gon on a fine power-of-2 grid.
  const s = Math.max(scale, 512), phi = random()*2*Math.PI;
  return hull(Array.from({length:n},(_,i)=>{
    const t = phi + 2*Math.PI*i/n;
    return [Math.round((16+12*Math.cos(t))*s)/s, Math.round((16+12*Math.sin(t))*s)/s];
  }));
}

// Vary the size and position of each footprint independently. Keep only
// hull vertices, with enough space between handles to edit them.
function randomFootprints(random=Math.random, counts=[null,null]) {
  const pick = n => Math.floor(random()*n);
  const caps = [];
  const handles = [];
  let tries = 0;
  while (caps.length<2) {
    const target = counts[caps.length];
    if (Number.isInteger(target) && target>=1) {
      const poly = randomPolygon(target, random, handles, caps[0]);
      caps.push(poly);
      handles.push(...poly);
      tries = 0;
      continue;
    }
    tries++;
    const width = 12+pick(17), height = 12+pick(17);
    const x = 2+pick(29-width), y = 2+pick(29-height);
    const cloud = Array.from({length:3+pick(14)},()=>
      [x+pick(width+1),y+pick(height+1)]);
    const poly = hull(cloud);
    const twiceArea = poly.reduce((sum,[u,v],i)=>{
      const [a,b] = poly[(i+1)%poly.length];
      return sum+u*b-v*a;
    },0);
    if (twiceArea<100 && tries<200) continue;
    if (poly.length<3) continue;
    if (tries<120 && poly.some(([u,v],i)=>poly.some(([a,b],j)=>j<i && (u-a)**2+(v-b)**2<9))) continue;
    if (tries<60 && poly.some(([u,v])=>handles.some(([a,b])=>(u-a)**2+(v-b)**2<9))) continue;
    caps.push(poly);
    handles.push(...poly);
    tries = 0;
  }
  return caps;
}

// Merge normal events including all quarter-turns, as in Directions in
// unfold_prismatoid.py. One rank interval Q is exactly a right angle.
function customExample(caps) {
  const xy = {}, facets = {}, rays = [];
  const names = ["B","A"];
  let scale = 1;
  for (const poly of caps) for (const p of poly) for (const v of p)
    while (!Number.isInteger(v*scale) && scale<1048576) scale *= 2;
  const scale2 = scale*scale;
  const labels = caps.map((poly,c) => poly.map(([x,y],i) => {
    const v = "ba"[c]+i;
    xy[v] = [x,y,c];
    if (poly.length>=2) {
      const [u,w] = poly[(i+1)%poly.length];
      let dx = w-y, dy = x-u;
      for (let turn=0; turn<4; turn++) {
        rays.push({dx,dy,c,i,turn});
        [dx,dy] = [-dy,dx];
      }
    }
    return v;
  }));
  const bases = [0,1].filter(c => caps[c].length>=3);
  if (caps[0].length>=3) facets.B = [...labels[0]].reverse();
  if (caps[1].length>=3) facets.A = labels[1];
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
  const active = caps.map((_,c) => {
    const first = sides.find(r=>r.edges[c]!=null);
    return first ? first.edges[c] : 0;
  });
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
    const delta = BigInt(Math.round((r.dx*(x-u)+r.dy*(y-v))*scale2));
    r.score = delta*(delta<0n ? -delta : delta);
    r.norm = BigInt(Math.round((r.dx*r.dx+r.dy*r.dy)*scale2));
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
    const opening = [], cuts = new Map(edges);
    function step(action,fixed,moving) {
      const vs = facets[moving], parent = facets[fixed];
      const i = vs.findIndex((v,j)=>parent.includes(v) && parent.includes(vs[(j+1)%vs.length]));
      const axis = [vs[i],vs[(i+1)%vs.length]];
      cuts.delete(pairKey(...axis));
      opening.push({action,fixed,moving,axis});
    }
    if (!bases.length) {
      const b = sides[0].id;
      for (const r of sides.slice(1)) step("petal",b,r.id);
      return {base:b,facets,opening,cuts:[...cuts.values()],root:sides[1].id,lid_face:null,case:"tetrahedron"};
    }
    if (bases.length===1) {
      let root;
      for (const r of sides) {
        if (!bottom(r)) continue;
        if (!root || score(r)*root.norm > score(root)*r.norm) root = r;
      }
      const start = sides.indexOf(root);
      const walk = Array.from({length:n+1},(_,i)=>at(start+i));
      const x = walk.map(r=>(r.rank-root.rank+4*Q)%(4*Q));
      x[n] = 4*Q;
      const fans = new Map(sides.filter(bottom).map(r=>[r,[]]));
      for (let left=0,right; left<n; left=right) {
        right = left+1;
        while (!bottom(walk[right])) right++;
        const split = Math.max(x[left],x[right]-Q,Math.min(2*Q,x[right],x[left]+Q));
        let last = left;
        while (last+1<right && (x[last+1]<split || (x[last+1]===split && split<=2*Q))) last++;
        if (last>left) fans.get(walk[left]).push(walk.slice(left+1,last+1));
        if (last+1<right) fans.get(walk[right]).push(walk.slice(last+1,right).reverse());
      }
      for (const r of walk.slice(0,n).filter(bottom)) {
        for (const fan of fans.get(r)) {
          for (let j=fan.length-1;j>=0;j--)
            step("fan",j ? fan[j-1].id : r.id,fan[j].id);
        }
        step("petal",base,r.id);
      }
      const kind = caps[1-c].length===1 ? "pyramid" : "segment";
      return {base,facets,opening,cuts:[...cuts.values()],root:root.id,lid_face:null,case:kind};
    }
    let root;
    for (const [i,r] of sides.entries()) {
      if (!bottom(r) || (!upper(r) && bottom(at(i-1)) && bottom(at(i+1)))) continue;
      if (!root || score(r)*root.norm > score(root)*r.norm) root = r;
    }
    const start = sides.indexOf(root);
    const positive = r => score(root)*r.norm + score(r)*root.norm < 0n;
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
  const views = bases.length ? bases.map(c=>select(names[c],c)) : [select(null,0)];
  return {xy,height:6,views};
}
