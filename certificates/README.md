# Prismatoid unfolding certificates and hinge selection

## One tree for every positive height

Start with the [merged manuscript](../output/pdf/edge-unfolding.pdf)
([TeX](../edge-unfolding.tex)). Choose either cap. The tree keeps all
edges of that cap and one edge of the other. It joins the caps through a
trapezoid or two adjacent triangles. Section 2 gives the construction.
Appendix A illustrates why three simpler choices can fail.

The [standalone Lean proof](../output/PrismatoidBloom.lean) verifies the
edge unfolding and a continuous rigid opening for every convex
prismatoid, including point and segment sections. It also verifies
the all-height choice of cuts for polygonal caps. The
[verification guide](FORMAL.md) links the precise statements and proofs.

Section 3 proves the height-independent order in which the hinges open.
The [interactive examples](../output/prismatoids.html) show the motion
and physical cuts.

The shorter [petal proof](../output/pdf/petal-unfolding.pdf)
([TeX](../petal-unfolding.tex)) lets the algorithm choose the base,
which avoids the positive hinge turn. The [strip proof](../output/pdf/prismatoid-unfolding.pdf)
([TeX](../prismatoid-unfolding.tex)) uses longer bridges and proves a
stopping rule. All three proofs are standalone drafts. Each construction
depends only on the footprints.

The separate [acute-face counterexamples](../output/pdf/acute-petals.pdf)
([TeX](../acute-petals.tex)) address the stronger conjecture that
**every** petal choice works for a convex base and nonobtuse triangular
remaining faces. Even cyclic quadrilaterals admit overlaps.

[Section 4](../output/pdf/edge-unfolding.pdf#nameddest=section.4)
gives a counterexample to the published numerical bound for every
petal choice and proves a replacement sufficient for an embedded
net and continuous opening.

### Mathematica

Open [Prismatoid.nb](../output/Prismatoid.nb) for a self-contained notebook
with the paper's worked examples and saved diagrams. Choose **Evaluation >
Evaluate Notebook** in a fresh kernel. The closed setup group contains the
package and example helpers. The overlap tests use 30-digit arithmetic.
The Python certificates below provide the exact checks.

To use the package separately, load [Prismatoid.wl](Prismatoid.wl) from
the project root. This example reproduces the two nets in Figure 1.

~~~wolfram
Get["certificates/Prismatoid.wl"];
b = {{3, 2}, {16, 15}, {3, 15}};
a = {{1, 2}, {7, 3}, {18, 10}, {15, 17}, {4, 18}};
tree = PrismatoidCuts[b, a];
Print[tree["Cuts"]];
GraphicsRow[Table[PrismatoidPlot[PrismatoidNet[tree, h]], {h, {1/2, 4}}]]
~~~

Supply the base first, then the lid. Each list must contain the strict
corners of a convex polygon in counterclockwise order. Omit the repeated
closing point. Use exact integers or rationals for ties and parallel
edges. The package applies `Rationalize[x, 0]` to approximate coordinates.
Swap the arguments to prescribe the other base.

* `"Cuts"`, `"CutRibs"`, and `"Hinges"` give pairs of **one-based vertex
  indices** into `Join[b, a]`. In this example the cut ribs are
  `{{1, 6}, {2, 6}, {3, 8}}`.
* `"Faces"` lists vertex indices around each facet. Faces 1 and 2 are the
  base and lid. `"Root"` and `"LidCarrier"` index this list. `"FaceTree"`
  gives the retained parent-child face pairs in development order.
* `net = PrismatoidNet[tree, h]` adds the spatial `"Vertices"`, the planar
  polygons `"FlatFaces"` in face order, and the segments `"FlatHinges"`.
  The plot shows the base in blue, the lid in green, and hinges dashed.

The selector sorts the normal events and sweeps both polygons. Its
angular key increases by one modulo four per quarter-turn. It implements
the ordinary and first-gap comparisons in Section 2.1 using rational
arithmetic on rational inputs. The paper's linear-time implementation
uses a cyclic merge.

### Selecting the hinges

Run the [selector](unfold_prismatoid.py) from this directory with
`python unfold_prismatoid.py input.json` or pipe the JSON to standard
input. The Python programs here use the standard library. For Figure 1
of the petal proof use

~~~json
{"bottom":[[2,0],[3,0],[12,6],[2,11]],
 "top":[[6,7],[12,13],[6,12]]}
~~~

For polygons, give genuine corners in counterclockwise order, without
repeating the first vertex. Each level can also consist of one point
or two distinct segment endpoints if the hull is three-dimensional.
Integers, decimal numbers and rational strings such as
`"3/7"` are supported. The two caps keep their input labels `B` and
`A` even when the algorithm takes `A` as its base. Edge indices start
at zero and refer to the starting vertices.

The output lists all **retained** hinges as pairs of face names.
Cut all other edges. In this example the path between the caps is
`B–B1–A0–A`. The remaining upper triangle `A1` goes on `B2`, and the
trapezoid `B3/A2` stays on `B`. The selector merges eight sorted
streams of directions, including quarter-turns. It uses a linear
number of exact arithmetic operations. Internally `Directions.score`
uses the negative of the signed square in the petal proof, so the
largest protrusion corresponds to the least internal score.

Use `--base B` to keep all bottom edges, or `--base A` to keep all
top edges. The prescribed cap must be a polygon. With two skew segments
the selector takes a triangular face of the tetrahedron as base.
For example, run
`python unfold_prismatoid.py input.json --base B --height 1/2`
with the following input from Figure 1 of the prescribed-base proof.

~~~json
{"bottom":[[3,2],[16,15],[3,15]],
 "top":[[1,2],[7,3],[18,10],[15,17],[4,18]]}
~~~

Here the lid hinge has a positive turn. The fan at `B2` takes
both `A0` and `A1`, and the lid stays on `A0`. Both upper normals
are more than a quarter-turn from the root normal.

Pass `--cuts` to include the oriented `facets`, the `uncut` edges
in hinge order, and the remaining `cuts`. The vertices `b0`, `b1`, … and
`a0`, `a1`, … are the bottom and top input points. With `--hull`, the
selector first finds the convex hull of each arbitrary point set in
O(n log n) time. Facet indices then refer to the listed hulls. Vertex
names still refer to original input indices, using the first occurrence
of each repeated point.

For the longer bridge construction on two polygons pass `--strip`. For example,

~~~json
{"bottom":[[16,40],[36,0],[40,4],[48,16]],
 "top":[[0,8],[24,16],[13,24],[4,24]]}
~~~

gives the strip `B2–B3–A1–A2` with `B–B2` and `A–A1` retained.

### Unordered spatial vertices

For vertices already in three-space, use
[unfold_vertices.py](unfold_vertices.py). For example, run
`python unfold_vertices.py input.json --check --order` on

~~~json
{"vertices":[[2,0,0],[0,3,0],[0,0,6],[6,0,0],[0,9,0],[0,0,18]]}
~~~

The two planes have normal (3, 2, 1) and levels 6 and 18. The squared
height is 72/7. Vertex names `v0`, `v1`, … index the input triples.
The script returns the hulls, facets and physical edges. Its `--check`
option reconstructs the supporting planes and computes the exact
development from the 3D dot and cross products.

All supplied points must lie on the two planes. Duplicates, collinear
edge points and points strictly inside either planar cap are allowed.
An optional `"normal"` triple in the JSON can specify the direction from
`B` to `A`. Otherwise the program tests the seven possible assignments of
four affinely independent vertices. Each candidate normal is oriented
with its last nonzero component positive. The level with smaller dot
product is `B`. With several solutions, it prefers two polygonal caps,
then a more balanced split. Pass `--all` for one tree per plane pair
and `--base B` or `--base A` to require a particular polygonal base.

`python verify_prismatoid_vertices.py` compares plane recognition against
a separate enumeration of cross products of vertex chords. It checks
797 plane choices on full-dimensional subsets of a tilted cube
(7,429 face pairs), plus 116 choices on rotated and sheared versions
of the gallery examples (3,940 face pairs).

### Opening the net

Use `python unfold_prismatoid.py input.json --base B --cuts --order`.
The `opening` list specifies a sequence of rigid rotations. At each step
rotate the `moving` face and all its descendants about the directed
`axis`, in the right-hand sense, until the moving face and the `fixed`
parent lie flat together. Use the current positions of the two axis
endpoints. The angle is the angle between the two original outward
normals. An inward fan step flattens a chain of triangles. A petal step
brings the entire flat petal to the plane of the base. The rolls move
the remaining folded faces together. The lid swings down as a leaf.
The order applies to petal trees only.

Open the [offline examples](../output/prismatoids.html), choose the
base, and select **Blooming** to play the motion or move a single hinge
with the slider. Drag to rotate the view. The third example has both
fans of a trapezoid below the base plane after the first two steps.
In **Flat net**, click a cut to see its two copies. To build a viewer
for other inputs run

~~~sh
python draw_prismatoid.py --out example.html input.json
~~~

Pass any number of files in the same corner format, or omit the input
files to rebuild the gallery. The output path must be new. Add `--check`
to verify each starting example's final net at its initial height.
The selector uses exact arithmetic. Drawing and motion playback use
floating point.

### Starting with a particular petal tree

For a given tree on two polygonal caps run
`python open_petal.py input.json` with a base label, a positive height or
squared height, and a list of the uncut face pairs. Use the same names
as in the selector's `hinges` output. For example,

~~~json
{"bottom":[[0,0],[6,0],[6,6],[0,6]],
 "top":[[1,1],[4,2],[5,5],[2,4]], "height":2, "base":"B",
 "hinges":[["B","B0"],["B","B1"],["B","B2"],["B","B3"],
           ["B0","A0"],["A0","A1"],["A1","A"],["B2","A2"],["A2","A3"]]}
~~~

The lid is on the second forward triangle. The last four steps roll
onto `B0`, then `A0`, then `A1`, and swing down the lid. The
[checker](open_petal.py) first verifies the final net exactly at
the specified height, including all boundary contacts. It then
applies the conditions in [Appendix C](../output/pdf/edge-unfolding.pdf#nameddest=appendix.C).

* `normal spans` means all inward fans span at most a quarter-turn.
  This includes every embedded petal net whose base angles are all
  at least 90 degrees.
* `above the table` means every inward-moving fan stays strictly
  above the base plane except at the pivot. This holds in particular
  when the height is at least the lid perimeter.
* `undecided` means the net is embedded but neither test proved a
  motion. Only certified cases have an `opening` list.

The field `tip_signs` gives the sign of the free tip's height when the
fan is flat against its bottom face and, when needed, at the common
support position.
The second position matters. In the gallery select **Disjoint polygons**,
base **A**, and step 4 of **Blooming**. Both ends of this rotation
are clear. The tip goes below the base plane at height 2, just touches
it at height 3, and stays above at height 4. The normal spans certify
the motion in all three cases.

Run [the independent test](verify_open_petal.py) with
`python verify_open_petal.py --grid` to compare the signs with a
calculation that checks every moving upper vertex at every critical
position. It includes long inward fans and exact tangencies. These
checks concern passage through the plane. They do not assume that a
crossing is a collision.

### Exact checks

For the first example, run
`python unfold_prismatoid.py input.json --height 2 --height 10`.
The input may also contain `height` or `height_squared`.
The [development routine](exact_development.py) independently constructs
the 3D faces and unfolds them along the selected hinges. The checks
compare exact sums of radicals. For every pair of faces they test
separation of interiors, then check that every vertex on another face
is already identified through hinges. For convex faces with disjoint
interiors, any additional contact would include a vertex of one face.
These optional checks can be much slower than selecting the tree.

* `python verify_petal_unfolding.py` checks the same tree for each of
  30 footprint pairs at heights \(1/1000,1,2,10,\sqrt{149},1000\).
  It verifies 8,568 face pairs. Separate tests cover both forms of
  the tilted separator and two wide hinges below, at and above
  the height at which each hinge lies on the initial ray.
* `python verify_prescribed_base.py` tests both choices of base on
  36 footprint pairs at heights \(1/1000,1/2,1,4,\sqrt{149},1000\).
  It checks 22,008 face pairs, and another 156 for two directions
  at a root allowing a zero turn. It also certifies the three
  overlap witnesses of Figure 5 in the prescribed-base proof and checks
  all 92 face pairs of the corrected trees.
* `python verify_prismatoid_unfolding.py` exercises all 11 branches of
  the strip construction on 21 footprint pairs at heights
  \(1/1000,1,6,\sqrt{149},1000\). It verifies 5,335 face pairs.
  All three test programs also check the two examples in
  [Bian, Demaine and Madhukara, Tables 1–2](https://arxiv.org/pdf/2106.14262#page=4)
  using the printed decimals exactly.
* `python verify_prismatoid_grid.py --method ties` tries every maximizing
  mark and every permitted direction on all 28,224 ordered pairs of
  convex polygons with vertices in \(\{0,1,2\}^2\) at height one.
  The 132,880 choices yield 6,209 distinct developments up to square
  symmetries and cap exchange, with 187,179 face pairs checked.
  Congruence is tested **after** choosing the tree and includes the
  retained edges. Use `--method petal` for the deterministic choice
  or `--method strip` for the strip construction. The strip test gives
  5,854 distinct developments and 174,341 face pairs.
* `python verify_prismatoid_grid.py --method prescribed --height 1/1000 --height 1 --height 1000`
  tries both prescribed bases on that grid, including every tied
  maximizing root and every admissible direction. The 171,456 choices
  yield 8,185 distinct hulls with hinges. The three heights give
  728,325 face pairs in total.
* `python verify_prismatoid_cuts.py --all --height 1/1000 --height 1 --height 1000`
  includes points and segments. It reconstructs the 3D facets by testing
  supporting planes through triples and checks that the physical cuts form
  a spanning tree. The 213 nonempty planar hulls give 957 flat inputs
  and 44,412 solids before symmetry reduction. With one choice per
  prescribed base there are 9,531 distinct solids with hinges up to
  symmetry and 766,281 face pairs at the three heights.
* `python verify_prismatoid_opening.py --grid` checks the orientations
  of the axes and prerequisites of the hinge order for all grid choices
  including ties, point and segment sections. There are 187,644 orders
  and 1,284,420 steps. The script also verifies the two negative
  distances in the blooming note exactly.

For a numerical check, `python verify_prismatoid_opening.py --viewer`
runs the viewer's rotation code with Node.js. It checks rigidity, hinges,
angles and contacts at 7,971 poses, and compares 33,477 distances in
the final nets against independent exact developments rounded for the
comparison. The intermediate contact tests use a tolerance. The paper
proofs cover all positive heights and the whole motion.

### Acute faces and a bad choice of hinges

Run [the acute-face verifier](verify_acute_petals.py) with
`python verify_acute_petals.py`. It checks the supports, the strict
angle inequalities, and the common interior point for each of four
examples. It also tests all 24 petal trees for each example. Exactly
two overlap in each. The six edge determinants for each witness stay
strictly positive throughout the coordinate boxes in the note.
For the hexagon the verifier checks the two limiting reflections.

For Figure 1 of the counterexample note run
`python unfold_prismatoid.py --base B` on

~~~json
{"bottom":[[0,-17],[1,0],[0,14],[-2,16],[-9,0]],
 "top":[[0,0],[-2,15],[-8,-1]],"height":5}
~~~

The selector retains `B1–A0`. Replacing it by `B2–A0` puts the point
\((13,11)\) strictly inside both the lid and `A0` when the development
starts from the input placement of the base.

### A height above the published threshold

Run [the height verifier](verify_tall_petals.py) with
`python verify_tall_petals.py`. It checks support, strict nesting
and the numerical hypothesis of
[Bian, Demaine and Madhukara, Theorem 1.2](https://erikdemaine.org/papers/Prismatoids_CCCG2021/paper.pdf#page=4).
An explicit development and rational enclosures certify that the lid
and `A2` share an interior point. The six edge determinants at that
point all exceed \(1/100\). The given height is 400.

~~~json
{"bottom":[[310,-180],[310,180],[0,0]],
 "top":[[2,0],[6,-1],[10,0]], "height":400, "base":"B",
 "hinges":[["B","B0"],["B","B1"],["B","B2"],["B0","A1"],
           ["A1","A0"],["B0","A2"],["A0","A"]]}
~~~

A separate calculation reconstructs the hull, enumerates all 18 trees
for each choice of base and unfolds each one using exact radicals. The
displayed tree is the only overlap at 400. All 18 choices with the
bottom fixed work at 537 and 648, including the displayed tree. To produce
a good tree for the same solid at 400, give the selector the two
footprints and pass `--base B --height 400 --cuts --order`.
The [interactive close-up](../output/height-example.html) shows the
change in signed distance at the critical height. The verifier checks
opposite signs at 420.0415924923 and 420.0415924924 with exact arithmetic.
[Appendix E](../output/pdf/edge-unfolding.pdf#nameddest=appendix.E) proves uniqueness
and treats all 18 choices above height 375.

A second example verifies the [negative projection term](../output/pdf/edge-unfolding.pdf#nameddest=subsection.4.5)
for a pentagonal lid and the strictly positive sum over the whole chain.
Six [small-turn examples](../output/pdf/edge-unfolding.pdf#nameddest=appendix.F) certify
overlaps with \(h\Delta/D_A>0.998\), three with strictly nested triangles
and no trapezoids. The same trees pass all 147 face-pair tests above
the second sufficient bound. The general bounds and their sharpness
are paper proofs, separate from these finite checks.

### Formal verification

With Lean and Mathlib 4.35.0, run
`lake env lean -DwarningAsError=true /path/to/output/PrismatoidBloom.lean`
from a project where Mathlib is built. The statement and definitions
are in [GraphSpec](PrismatoidGraphSpec.lean), [Spec](PrismatoidSpec.lean)
and [CutSpec](PrismatoidCutSpec.lean). The last theorem in
[TwoPlanes](PrismatoidTwoPlanes.lean) uses the vertex definition.
[Parallel](PrismatoidParallel.lean) gives the prescribed-base theorem
in arbitrary spatial coordinates. Both use a tree on the supporting faces
and exclude unintended boundary contacts.
[Abstract](PrismatoidAbstract.lean) gives the all-height theorems.
[Theorem](PrismatoidTheorem.lean) gives the dual tree and the
homeomorphism from the cut surface to the developed disk.
[BloomAbstract](PrismatoidBloomAbstract.lean) verifies
the motion and the absence of new contacts.

The [guide](FORMAL.md) includes commands to check all theorem
dependencies, rebuild the standalone file, or replay the exported
proofs in multiple kernels. The selector and the running-time argument
are separate from the Lean proof.

## When a quarter-turn leaves an overlapping upper fan

Run `python verify_stopping_obstruction.py`. A native base triangle's
tip lies strictly inside the last upper triangle of the right-rooted
fan for every \(0<h\le1/4\). The program checks the support events
and encloses the three determinants in the containment test. It also
verifies all 55 face pairs for the earlier stop on that interval.
The geometric proof extends that tree to every positive height.
[Stopping proof](../stopping-directions.tex)

## When a moved base triangle hits its neighbor

Run [the symmetric longer-bridge certificate](verify_moved_petals.py)
with `python verify_moved_petals.py`. The point \((6,39/2)\)
is strictly inside both the moved triangle and its native neighbor for
\(0<h\le8\). Reflection gives the same obstruction on the other side
of the minimizing bottom edge. Reassigning the neighbor to the first
upper triangle clears all 190 face pairs on \(0<h\le4\); the
[separation proof](../moving-base-triangles.tex) extends this tree
to all heights. The verifier also checks the rib-midpoint witness used
to force arbitrarily many neighboring base hinges to be cut.

## Disjoint footprints at height 14

Run [the disjoint-footprint certificate](verify_disjoint_band.py) with
`python verify_disjoint_band.py`. It checks all 54 ways to cut one rib
and hinge the hexagonal top. Each puts the top into the band. Keeping
all nine cap edges and only the rib from bottom vertex 2 to top vertex
2 gives a net. The verifier checks all 55 face pairs for that tree.
Both results hold when the coordinates and height independently vary
by up to \(2^{-30}\).

## A longer bridge between two nonagons

Run [the three-face bridge certificate](verify_long_bridge.py) with
`python verify_long_bridge.py`. The two cap footprints are circumscribed
about disjoint disks. Neither cap's minimizing edge borders a face of
the other cap. The same three-face bridge gives a net throughout
\(0.019\le h\le0.021\), keeping the \(174^\circ\) bottom triangle on
the \(180^\circ\) bottom triangle. Add `--bands` to check all 1,458
complete-band placements at \(h=0.02\).

## Choosing reattachments

Run the [exact selector](choose_reattachments.py) with
`python choose_reattachments.py input.json` or pipe the JSON to
standard input. It accepts strictly convex, counterclockwise polygons.
Use integers or strings such as `"3/7"` for exact rational
coordinates. Supply a positive `height` or `height_squared`.
The implementation uses the Python standard library.

~~~json
{"bottom":[[1,0],[2,-7],[3,-8],[3,8]],
 "top":[[-6,5],[-5,2],[8,-2],[-6,6]],
 "height":1,"bridge":["B0","A0"]}
~~~

The lateral face on the edge from vertex 0 to vertex 1 of the bottom
is `B0`. Use `A0` for the corresponding top
edge. A shared normal yields one trapezoid labeled with both indices,
for example `B0/A3`. List the bridge faces in order from
bottom to top. Omit `bridge` to try every cap-to-cap path.
An optional `max_changes` limits the number of repairs.

The answer lists every retained hinge as a pair of face names. Initially
each face outside the bridge hinges on its own cap (bottom for a
trapezoid). Each reported change releases that cap hinge, or switches
a trapezoid to its other cap. The example requires exactly two changes.
With the bridge omitted, a different bridge on the same coordinates
needs zero changes. A negative answer reports whether all choices were
exhausted or only the specified budget. Runtime increases with the
number of changed hinges and the size of the exact radical expressions.
The selector tests face interiors, allowing boundary contact.

Run the [choice verifier](verify_reattachment_choices.py) for the
minimum repairs and two mutually overlapping bridge extensions on
crossing triangular footprints. The [chain refinement verifier](verify_refined_bridge.py)
checks the flat incidences and the endpoint angle bounds for refining
all eight crossed-quadrilateral edges. The proofs are in the
[research note](../output/pdf/choosing-reattachments.pdf).

## All-height certificates

The [prescribed-bridge verifier](verify_bridge_cuts.py) covers two
quadrilaterals whose footprints cross. Run it with
`python verify_bridge_cuts.py`. At height one, keeping the specified
two-triangle bridge forces a cut on each cap. The same bridge works
for every positive height after two triangles are reattached for the
range through height 16. Every footprint coordinate may vary independently
by up to \(2^{-19}\). The verifier tests 45 face pairs in each height
interval and applies the [corrected bound](../output/pdf/edge-unfolding.pdf#nameddest=section.4)
above height 1,024. The new threshold is below 680 on this box.

Run the [decagon verifier](verify_decagon.py) with `python verify_decagon.py`
and the [hexagon verifier](verify_band_obstruction.py) with
`python verify_band_obstruction.py` from this directory using Python 3.8
or later. Both use only the standard
library. The environment variable `PRISMATOID_PRECISION` controls the
binary fractional precision (default 100). Run without Python's `-O`
or `-OO` flags.

## Decagon family

Let \(v_i=(\cos(i\pi/5),\sin(i\pi/5))\) and
\(w_i=(74v_i+25v_{i-1}+v_{i+1})/100\), with indices modulo ten.
Independently perturb each of the 40 planar coordinates of these
20 points by any value in \([-2^{-14},2^{-14}]\). The cap \(A\)
contains the even \(v_i\) and odd \(w_i\). The cap \(B\) contains
the other ten points. Both polygons use cyclic index order.

At **every** positive separation of the cap planes this cut tree gives
a nonoverlapping net. Cut the ten \(v_iw_i\) and cut the nine edges of
\(B\) other than \(w_0v_1\). The intact cap \(A\) has one two-triangle
petal on each of its edges. The verifier places \(A\) at height zero.
Flipping the solid vertically preserves the same cut tree.

## What the calculation verifies

- It verifies strict supporting-plane inequalities for the 22 listed
  facets, convexity of both cap polygons, and the ten edges of the
  projected outline. These checks apply throughout the coordinate box.
  Vertical scaling preserves the facets at every positive height.
- It develops every face along the tree of retained hinges. With
  \(t=h^2\), write \(u=b-a,\ v=c-a\) for the projected differences
  across a hinge \(ab\), and \(d,e\) for the changes in level (0 or 1)
  from \(a\) to \(b,c\), respectively. If \(U\) is the developed hinge
  vector, the developed vector to \(c\), on the left of \(U\), is
  \[
  \frac{(u\cdot v+tde)\,U+
     \sqrt{\det(u,v)^2+t\|eu-dv\|^2}\,J U}{u\cdot u+td^2}.
  \]
  Here \(J\) rotates by \(90^\circ\). The numerator uses the spatial dot
  product and cross-product magnitude. The outward-oriented face cycles
  determine the side of every hinge.
- On each accepted height interval, each face pair has a separating
  edge line. All opposite-face vertices are strictly on the exterior
  side except shared copies of endpoints, which lie on that line.
  The verifier checks 231 pairs and bisects intervals when needed.
  Previously separated pairs stay certified on both subintervals.
- At \(t=0\), some distinct vertex copies coincide. Each flat face
  placement is the root isometry composed with reflections in projected
  hinge lines. Two copies have equal positions if they have the same
  original vertex and reflection word after deleting trailing reflections
  through that vertex. This certifies exact zeros uniformly over the
  coordinate box. If the interval derivative of an orientation predicate
  is strictly negative and the predicate vanishes at zero, the separator
  is strict for every \(t>0\) in that interval.
- Integer arithmetic in `dyadic.py` rounds each interval endpoint
  outward. An integer square root bounds each radical. The geometry uses
  exact rational coefficients and
  \(\tau=2\cos(\pi/10)=\sqrt{(5+\sqrt5)/2}\).
- These tests cover \(0<h\le128\). The tall-prismatoid theorem then
  applies to the same petal tree. The calculation verifies that the
  attached cap's perimeter is below 7, the combined projected diameter
  is below 3, and the sine of every positive base exterior turn exceeds \(1/3\).
  Hence the [corrected bound](../output/pdf/edge-unfolding.pdf#nameddest=section.4) is below
  \(\max\{3\sqrt{1+\sqrt{3/2}},3(2\cdot3+3\cdot7)\}=81\).

## A nonnested hexagon pair without a band unfolding at height 15

Run `python verify_band_obstruction.py`. In this example the full side
band cannot be retained at height 15. A different fixed tree gives a
petal net at every positive height. Both conclusions hold when each of
the 24 coordinates is perturbed independently by at most \(2^{-25}\).
The counterexample search started from the nearly triangular caps of
[O'Rourke's nested band example](https://arxiv.org/abs/0710.0811).

| \(i\) | Top \(a_i\) | Bottom \(b_i\) |
|---:|---:|---:|
| 0 | (100, 0) | (292, -13) |
| 1 | (27, 47) | (134, 96) |
| 2 | (-50, 87) | (-35, 187) |
| 3 | (-55, 0) | (-49, -4) |
| 4 | (-50, -87) | (-45, -196) |
| 5 | (27, -47) | (128, -113) |

For each of the twelve lateral-edge cuts and six possible attachments
of \(A\), the verifier finds a lateral triangle whose interior overlaps
the interior of \(A\). For every directed boundary edge of either
polygon, some vertex of the other polygon lies strictly to its interior
side. The separating axis theorem then certifies strict overlap. The
bottom cap attachment fixes a common frame for the band and \(A\).

The successful petal tree keeps \(B\) intact and retains \(a_0a_1\)
as the only hinge to \(A\). Its lateral cuts are \(a_5b_0\) and
\(a_i b_i\) for \(1\le i\le5\). The verifier checks the 91 face pairs
up to height 65536, then applies the same tall-prismatoid theorem using
top perimeter below 522, projected diameter below 450, and minimum
base exterior turn above \(1/11\) radians.
