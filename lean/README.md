# A guide to the formal proof

Start with [Abstract.lean](Abstract.lean). Its definitions and five theorem
statements suffice to assess the main claims of the
[paper](https://edemaine.github.io/prismatoid-unfolding/paper.pdf)
and [technical overview](https://edemaine.github.io/prismatoid-unfolding/slop.pdf).
Lean checks the proofs through [AbstractBridge.lean](AbstractBridge.lean).
Use `import Abstract` for the namespace `Prismatoid.Abstract`.

All five statements assume `𝓟.IsSolid` for a prismatoid `𝓟 : Prismatoid`.
Its base `𝓟.B` and lid `𝓟.A` lie at heights zero and `𝓟.h`. Their convex
hull `𝓟.body` is a polyhedron, denoted by `P : Set Space` in the general
definitions.

* `prismatoids_edge_unfold` gives an `EdgeUnfolding` for `𝓟.body` in its given
  coordinates. The facet placements determine the planar net and hinge graph.
  The interior of the net is path connected.
* `prismatoids_bloom` gives an unfolding with a continuous motion from the
  solid to the planar net with nondecreasing hinge angles.
* `prismatoids_petal_bloom` keeps every base edge and
  exactly one lid edge intact when both polygons have positive area.
* `prismatoids_same_hinges_at_all_heights` gives one choice of hinges and
  one schedule for opening them one at a time at every nonzero height.
* `prismatoids_same_caterpillar_cuts_at_all_heights` gives a petal unfolding
  with the prescribed base when both polygons have positive area. Its cuts
  form a spanning caterpillar, with the same schedule at every nonzero height.

Both all-height theorems use `WorksAtAllHeights`. At height `h`, scaling
vertical coordinates by `h / 𝓟.h` gives an isomorphism of hinge graphs.
Before we choose `h`, the schedule assigns each hinge a nonempty open
interval in [0, 1]. These intervals are pairwise disjoint. A hinge can
be partway open only during its interval. Its motion within that interval
may depend on height.

Solidity rules out zero height. For negative heights the
bridge reflects the positive-height construction across the base plane.
[PrismatoidHeight.lean](PrismatoidHeight.lean) handles
point and segment caps too. For two segments, the same three endpoints
form the base of a triangular pyramid at every height.

`U.cuts` consists of the edges whose incident facets are unhinged.
In [AbstractBridge.lean](AbstractBridge.lean), `layout_cuts` identifies
these edges with the construction's cut set. The separate theorem
`boundary_at_all_heights` describes the cuts via the folded net boundary
and certifies two distinct boundary copies of each point in an open cut edge.

The bridge proves in `vertex_iff` that, up to a rigid motion, the solid
hulls are exactly the polytopes in the vertex formulation below. For polygonal caps,
`Geometry.frame` and `AbstractBridge.positioned` translate in both
directions while preserving which cap is the base.

The guide below describes the underlying theorems in `Prismatoid` and the
specifications of [edge unfolding](PrismatoidGraphSpec.lean),
[net](PrismatoidSpec.lean) and [cut tree](PrismatoidCutSpec.lean).
For instance, the static theorem in [PrismatoidTwoPlanes.lean](PrismatoidTwoPlanes.lean) is

~~~lean
theorem two_planes {K : Set Spec.Space} (hp : Spec.OnTwoPlanes K) :
    ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts
~~~

Here `Spec.Space` is Euclidean three-space. The hypothesis asks for
nonempty interior, a finite convex hull, and two parallel planes
containing all its extreme points. The finite generating set can
include points anywhere in the solid.

## What the theorems say

* [`two_planes`](PrismatoidTwoPlanes.lean) uses the vertex definition
  above, including pyramids, segment caps and the case of two skew
  segments. Its dual tree is a Mathlib `SimpleGraph` on **all**
  two-dimensional supporting sections of the solid. Adjacent
  sections intersect in dimension one. Each section is placed
  isometrically, placements agree along every retained edge,
  and face interiors are disjoint. The planar union is a closed
  disk, with a continuous inverse placement on each face. Two points
  of closed face copies coincide in the plane exactly when they
  are the same spatial point and there is a chain of retained hinges
  containing that point between the two faces.
* [`parallel_planes`](PrismatoidParallel.lean) takes the two polygonal
  caps in any orientation in space. The same graph has every hinge
  incident to the prescribed base, exactly one incident to the lid,
  and at most two intermediate faces on the path between them.
  Apply the theorem to `hp.swap` to use the other cap.
* [`prismatoid_net`](PrismatoidAbstract.lean) gives a planar closed
  disk and a continuous folding onto the entire boundary of the
  convex hull. The disk has a finite polygonal subdivision with
  disjoint interiors, and the folding is a Euclidean isometry on
  each piece. The predicate `Spec.IsNetOf` uses the definition in
  `Unfoldings.SourceAbstract` with local binder names changed.
* [`all_prismatoids`](PrismatoidAbstract.lean) proves
  `Spec.UniformPetal`. **One finite set of closed segments at height
  one precedes the quantifier over all positive heights.** Only the
  vertical coordinates of the cuts change. Each piece folds to one
  entire facet, with each facet used once. The cuts are exposed
  edges, their union is the image of the perimeter, and each open
  cut edge has distinct copies on it. Each interior point is the
  only preimage of its folded point. No edge of the lower cap is
  cut. Exactly one upper edge remains uncut.
* [`caterpillar_unfolding`](PrismatoidAbstract.lean) proves all of
  this for a specified type of spanning tree. The cuts on the lid
  form a simple path through its extreme points. The remaining
  cuts join each base vertex to one lid vertex. The solid has
  exactly the vertices of the two caps.
* [`edge_unfolding`](PrismatoidTheorem.lean) gives the construction
  from the dual viewpoint. Its conclusion includes the
  [finite tree](PrismatoidEmbedded.lean) of retained hinges,
  [the path through one or two lateral faces](PrismatoidCapTree.lean),
  and an explicit homeomorphism from the
  [quotient of disjoint closed face copies](PrismatoidQuotient.lean)
  to the developed disk. A coincidence between developed points
  occurs exactly when they represent the same spatial point and
  their faces are linked by retained hinges containing that point.
  This excludes extra boundary contacts as well as interior overlap.

The last four theorems take two finite sets of real coordinate pairs
whose convex hulls have nonempty interior. Points on straight edges
and interior points need no preprocessing. The lower cap is the prescribed
base. Interchange the inputs and reflect the height coordinate to
prescribe the other cap. There are no
assumptions about the relative positions of the projections, about
angles, or about genericity. Parallel corresponding edges give one
quadrilateral facet. Neither an artificial diagonal nor an
approximation argument is needed.

The theorem `edge_unfolding` works in product coordinates with squared
Euclidean lengths written as sums of squares. The other five use Mathlib's
`EuclideanSpace`, `IsExposed`, `convexHull`, `frontier`, and
`extremePoints`. The [conversion](PrismatoidEuclidean.lean)
and [identification of exposed faces](PrismatoidExposure.lean)
are part of the proof.

## Rechecking

Use Lean and Mathlib **4.35.0**. From a project with that Mathlib built,
run the first command for the abstract and all its dependencies, or the
second for the static theorem alone.

~~~sh
lake env python /path/to/lean/check_prismatoid_lean.py --bloom
lake env python /path/to/lean/check_prismatoid_lean.py --single
~~~

The [checker](check_prismatoid_lean.py) checks the axioms of every theorem
in the main proof and treats warnings as errors.
The only allowed axioms are `propext`, `Classical.choice`, and
`Quot.sound`.

For an additional check, use `--kernels` in place of `--single`.
This exports the six public results with their transitive dependencies
and runs the six checkers supplied with the tested toolchain,
`leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`,
`con-leche`, and `con-ron`. It needs a few hundred megabytes of
temporary storage. With no options the script checks all
modules individually.

## Continuous opening

[PrismatoidBloomSpec.lean](PrismatoidBloomSpec.lean) defines
`EdgeUnfolding.BloomsMonotonically`. A motion is continuous in time and
in the material point on each closed face. It preserves distances within faces, joins
each retained edge throughout, and ends at an isometric embedding of
the certified planar net. Distances across each retained hinge are
nondecreasing, which expresses monotone opening of its dihedral angle.
Contacts between closed face copies can only disappear during the motion.

[PrismatoidBloomAbstract.lean](PrismatoidBloomAbstract.lean) contains the
spatial statements. `two_planes_bloom` covers every prismatoid, including
point and segment caps. `parallel_planes_bloom` prescribes either polygonal
cap as the base.

[PrismatoidBloomSchedule.lean](PrismatoidBloomSchedule.lean) tracks the
time intervals as successive motions are combined.
[PrismatoidBloomUniform.lean](PrismatoidBloomUniform.lean) assigns these
intervals to the physical hinges. For a tetrahedron, a fixed ordering of
the side facets determines the schedule. The bridge transfers the timing
to the point trajectories in the formal abstract.

[PrismatoidBloomOuter.lean](PrismatoidBloomOuter.lean) assembles the inward
fan motions and swings of the outer petals.
[PrismatoidBloomRib.lean](PrismatoidBloomRib.lean) proves the distance
comparison for inward sweeps and forward rolls about slanted hinges.
[PrismatoidBloomRoot.lean](PrismatoidBloomRoot.lean) rolls onto the root.
[PrismatoidBloomForward.lean](PrismatoidBloomForward.lean) adds the lid
swing and completes the forward fan. The proof uses exact hinge
identification from the flat net to control contacts at flat endpoints.

To replay the six static results, three motion results and five abstract
theorems with all six checkers, run

~~~sh
lake env python /path/to/lean/check_prismatoid_lean.py --bloom --kernels
~~~

## Reading the construction

The order below follows the geometry. Module names start
with `Prismatoid` and end with the names in the table.

| Question | Where to look |
| --- | --- |
| How are the normal lists obtained from finite point sets? | [Footprint](PrismatoidFootprint.lean), EdgeList, [Recover](PrismatoidRecover.lean), Circular, SeamMark, Rotation, [Normalize](PrismatoidNormalize.lean) |
| Why can we walk from a maximizing marked edge? | [Marks](PrismatoidMarks.lean), Chart, [Walk](PrismatoidWalk.lean), Plan. The shared case takes angle zero. |
| Which ribs are kept, including at ties? | [Split](PrismatoidSplit.lean), Wing, Travel, Fit, [Tree](PrismatoidTree.lean) |
| What are the developed points? | [Development](PrismatoidDevelopment.lean), FanMotion, Coordinates, FanChain, [Flatten](PrismatoidFlatten.lean), SpatialFan, Pose |
| Why are different fans disjoint? | Sectors, Rays, ArcTest, [ArcSeparation](PrismatoidArcSeparation.lean), [FanPatch](PrismatoidFanPatch.lean), Fit |
| What if an unmarked triangle extends past the root? | Petals, [Run](PrismatoidRun.lean), Native, Roof, PlanRoof |
| What separates each fan from the lid? | Reflection, [TurnedFan](PrismatoidTurnedFan.lean), Contacts, [FanLid](PrismatoidFanLid.lean), Reversal, ReverseCycle |
| What about a hinge crossing the root ray? | Lid, [Sweep](PrismatoidSweep.lean), Hinge, Position |
| How are all contacts accounted for? | Rib, Net, Embed, Junction, SpatialRib, Seams, [Embedded](PrismatoidEmbedded.lean) |
| Are these exactly the faces and hinges of the 3D hull? | Solid, Peak, Dimension, [Classify](PrismatoidClassify.lean), Facets, Labels, CapTree, Transport, [Uniform](PrismatoidUniform.lean) |
| Why is the cut surface a disk? | Gauge, Paste, Plane, Transverse, Collar, Body, Ancestry, [TreeDisk](PrismatoidTreeDisk.lean), Disk, Frontier, Boundary, Quotient, Ridge |
| How do we fold back, including on the perimeter? | Panel, Layout, OpenHinge, [Interior](PrismatoidInterior.lean), Joint, Ends, Perimeter, Folding, Incidence, CutSet, Scale, Paper, Whole, [Realize](PrismatoidRealize.lean) |
| Why are the cuts a spanning tree? | Vertices, Surface, TwoRibs, RibCount, Allocation, [Leaves](PrismatoidLeaves.lean), Rim, VertexList, Order, Spine, [Caterpillar](PrismatoidCaterpillar.lean) |
| How are the supporting sections in arbitrary coordinates handled? | GraphRank, [Supporting](PrismatoidSupporting.lean), Frame, GraphTree, GraphFaces, GraphNet, GraphFolds, [GraphExact](PrismatoidGraphExact.lean) |
| How do point and segment caps work? | Levels, [ThinChart](PrismatoidThinChart.lean), Lidless, [ThinLayout](PrismatoidThinLayout.lean), SpatialLayers, TwoPlanes |

### Two conventions worth knowing

1. The draft maximizes `p = s_B − s_A` over the marked base edges.
   Lean minimizes `g = −p`, and the Python selector minimizes
   `g |g|`. Thus the draft's positive-turn test `P + p(η) < 0`
   becomes `G + g(η) > 0` in [Plan](PrismatoidPlan.lean).
   The initial split is assigned to the prefix, including equality.
   At ordinary splits the prefix takes equality up to and including
   π, and the suffix does thereafter.
2. The draft uses the change of the rib tilt for a single turn. In
   [FanMotion](PrismatoidFanMotion.lean), the developed direction
   uses the integral of `g / √(h² + g²)` over the normal angle.
   On each interval with fixed support vertices this is exactly
   the difference of tilts by `Development.turn_fixed_pair`.
   The integral also handles intermediate comparison directions.

## Scope

The edge unfolding, blooming and all-height results cover every solid
prismatoid. The prescribed-base and caterpillar conclusions assume two
polygonal caps of positive area. The [technical overview](../slop.tex)
gives the linear-time bound and the corrected height bound.
The [Python tools](../python/) implement the selector and check examples.
The modules Partition, Stopping and Strip support alternative arguments
and are outside the main proof.
