// Exercise the actual embedded JS without a browser or npm dependencies.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {runInNewContext} from "node:vm";

const html = readFileSync(process.argv[2], "utf8");
const script = html.split("<script>")[1].split("</script>")[0];
const {examples, mechanism} = runInNewContext(
  script.slice(0, script.indexOf("const $ =")) + "\n({examples, mechanism})"
);
assert(examples.length > 0);
let count = 0;
for (const example of examples) {
  for (const view of example.views) {
    for (const h of [example.height / 64, example.height, example.height * 64]) {
      const {pose, steps, xyz} = mechanism(example, view, h);
      const eps = 1e-9 * Math.max(h, ...Object.values(xyz).flat().map(Math.abs));
      const distance = (p, q) => Math.hypot(...p.map((x, i) => x - q[i]));
      const check = err => assert(Math.abs(err) < eps,
        [example.name, view.base, h, err].join(" "));
      assert.equal(steps.length, Object.keys(view.facets).length - 1);
      for (let frame = 0; frame <= 2 * steps.length; frame++) {
        const polygons = pose(frame / 2);
        for (const {fixed, moving, axis} of steps) {
          for (const v of axis) {
            const point = face => polygons[face][view.facets[face].indexOf(v)];
            check(distance(point(fixed), point(moving)));
          }
        }
        for (const [face, vertices] of Object.entries(view.facets)) {
          const points = polygons[face];
          vertices.forEach((v, i) => {
            if (frame === 2 * steps.length) check(points[i][2]);
            for (let j = 0; j < i; j++) {
              check(distance(points[i], points[j]) - distance(xyz[v], xyz[vertices[j]]));
            }
          });
        }
      }
      count++;
    }
  }
}
console.log("Checked rigid faces, hinge continuity and final planarity for", count, "motions.");
