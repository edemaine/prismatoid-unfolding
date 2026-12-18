import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.SetLike.Basic
import Mathlib.LinearAlgebra.AffineSpace.Dimension
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Path
import Mathlib.Topology.UnitInterval

-- Only the proofs below depend on this project import.
import AbstractBridge

/-!
# Edge unfolding and continuous blooming of convex prismatoids

We prove that every convex 3D polytope with vertices on two parallel planes
can be cut along edges and unfolded continuously (bloomed) without
collisions into an interior-connected planar region, with each hinge
angle nondecreasing.

One choice of cuts and one schedule for opening the hinges one at a time
work at every positive distance between the planes.
If both planes contain polygonal faces, either can serve as the base.
We can then keep every base edge and exactly one lid edge intact, with
the cuts forming a spanning caterpillar whose spine lies on the lid.

To check that the results are stated correctly, you need only review the
definitions and theorem statements in this file. Lean checks the proofs
through `AbstractBridge`.
-/

noncomputable section

namespace Prismatoid.Abstract

-- The project and its geometric object share a name.
set_option linter.dupNamespace false

/-!
## Prismatoids and polyhedra
-/

/-- The 2D plane and 3D space each carry the usual Euclidean metric.
`Fin n` indexes coordinates from 0 through `n − 1`, so `x 0` is the first
coordinate of a point `x`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Lift a planar point to height `h`.
Mathlib's `!₂[x, y, z]` constructs the vector `(x, y, z)`.
The subscript 2 specifies the Euclidean ℓ₂ metric. -/
def lift (h : ℝ) (x : Plane) : Space := !₂[x 0, x 1, h]

/-- A prismatoid `𝓟` is the convex hull of two convex polygons in parallel
planes at heights 0 and `h`. The finite planar point sets `b` and `a`
generate the polygons and may include points that are not vertices.
Either polygon may degenerate to a segment or a point.
The theorems require a solid body (nonempty interior in 3D space), so `h` is
nonzero; a negative `h` places the lid below the base.
In this file, we use `𝓟 : Prismatoid` for the data `𝓟.b`, `𝓟.a`, and
`𝓟.h`, and `P : Set Space` for a polyhedron such as `𝓟.body`. -/
structure Prismatoid where
  b : Finset Plane
  a : Finset Plane
  h : ℝ

/-- The base `𝓟.B` of a prismatoid `𝓟` is the polygon spanned by the finite
planar point set `𝓟.b` and lifted to height 0.
Here `convexHull ℝ` takes the convex hull over the reals, and `S.image f` is
the image of set `S` under function `f`. -/
def Prismatoid.B (𝓟 : Prismatoid) : Set Space :=
  (convexHull ℝ 𝓟.b).image (lift 0)

/-- The lid `𝓟.A` of a prismatoid `𝓟` is the polygon spanned by the finite
planar point set `𝓟.a` and lifted to height `𝓟.h`. -/
def Prismatoid.A (𝓟 : Prismatoid) : Set Space :=
  (convexHull ℝ 𝓟.a).image (lift 𝓟.h)

/-- The body `𝓟.body` is the convex hull of the base `𝓟.B` and lid `𝓟.A`. -/
def Prismatoid.body (𝓟 : Prismatoid) : Set Space :=
  convexHull ℝ (𝓟.B ∪ 𝓟.A)

/-- A prismatoid is solid when its convex body has nonempty interior in 3D
space. Here `S.Nonempty` means that set `S` contains a point. -/
def Prismatoid.IsSolid (𝓟 : Prismatoid) : Prop :=
  (interior 𝓟.body).Nonempty

/-- A solid convex polytope is the convex hull of a finite point set
and has nonempty interior in space. -/
def IsSolidPolytope (P : Set Space) : Prop :=
  (interior P).Nonempty ∧ ∃ v : Finset Space, P = convexHull ℝ v

/-- A `d`-dimensional face `S` of a convex polyhedron `P` is an exposed set
of affine dimension `d`. Vertices, edges, and facets have dimensions 0, 1, and 2,
respectively.
For nonempty `S`, `IsExposed ℝ P S` means that `S` consists of all points
of `P` maximizing some linear functional. `(affineSpan ℝ S).finDim` is the
dimension of the smallest affine subspace containing `S`. -/
def IsFace (P S : Set Space) (d : ℕ) : Prop :=
  IsExposed ℝ P S ∧ (affineSpan ℝ S).finDim = d

/-- `Facet P` is the type of facets of the polyhedron `P`.
`{S : Set Space // IsFace P S 2}` pairs each point set `S` with a proof that
it is a facet. -/
abbrev Facet (P : Set Space) := {S : Set Space // IsFace P S 2}

/-- Tell Lean to treat a facet `F : Facet P` like its underlying set of
points, so that `x ∈ F` tests membership and `x : F` binds a point together
with a proof of membership. For `x : F`, `(x : Space)` gives its spatial point. -/
instance {P : Set Space} : SetLike (Facet P) Space :=
  SetLike.instSubtypeSet

/-!
## Edge unfolding
-/

/-- An edge unfolding of a polyhedron `P` places one rigid copy of each
of `P`'s facets in the plane without overlap, forming an interior-connected
polygonal region. The structure bundles the placement data (`develop`)
with four proof fields certifying these properties. -/
structure EdgeUnfolding (P : Set Space) where
  /-- The polyhedron `P` is a solid convex polytope. -/
  polytope : IsSolidPolytope P
  /-- The planar development of each facet `F`. -/
  develop : (F : Facet P) → F → Plane
  /-- Each facet's development preserves distances. -/
  rigid : ∀ F, Isometry (develop F)
  /-- Two points may coincide in the plane only if they were the same point
  on `P`. This rules out overlapping interiors and boundary contacts between
  distinct points of `P`. A point on a cut may have several planar copies. -/
  nonoverlap : ∀ F G : Facet P, ∀ (x : F) (y : G),
    develop F x = develop G y → (x : Space) = (y : Space)
  /-- The net is the union of the developed facets. Its interior must
  be nonempty and path-connected.
  Here `Set.range f` is the set of all values of function `f`, and
  `⋃ F` takes the union over all facets `F`. -/
  connected : IsPathConnected (interior (⋃ F, Set.range (develop F)))

/-- Theorem. Every solid prismatoid has an edge unfolding, even when the
base, the lid, or both degenerate to points or segments.
Here `_` stands for an unnamed unfolding, and `True` supplies the trivial
condition required by `∃`. -/
theorem prismatoids_edge_unfold (𝓟 : Prismatoid) (hs : 𝓟.IsSolid) :
    ∃ _ : EdgeUnfolding 𝓟.body, True :=
  AbstractBridge.prismatoids_edge_unfold

/-!
## (Monotone) blooming
-/

/-!
Later declarations that use `P` take it as an implicit polyhedron parameter,
so they can omit the parameter `(P : Set Space)` and Lean infers which
polyhedron `P` is from arguments such as `U : EdgeUnfolding P` or
`F : Facet P`.
-/
variable {P : Set Space}

/-- The hinge graph `U.hinges` of an edge unfolding `U` is a subgraph of the
dual graph of `P`. The dual graph has one vertex per facet and joins facets
that share a polyhedron edge. Two distinct facets are hinged exactly when their
planar copies share at least two points. (Hinge graphs are necessarily
trees, but we do not need that fact.)

`U.hinges.Adj F G` means the hinge between facets `F` and `G` is retained (not cut).
`S.Nontrivial` means that set `S` contains at least two distinct points (as on a shared edge).
`SimpleGraph.fromRel` makes the relation symmetric (but it already is)
and excludes loops. -/
def EdgeUnfolding.hinges (U : EdgeUnfolding P) : SimpleGraph (Facet P) :=
  SimpleGraph.fromRel fun F G =>
    (Set.range (U.develop F) ∩ Set.range (U.develop G)).Nontrivial

/-- A blooming moves each closed facet continuously and rigidly from the
solid to the flat net. During unfolding, contacts may disappear but no
new contacts may form. This forbids proper crossings throughout the motion.
The two copies of a cut edge can separate. Hinges stay joined because
their points still coincide in the final net.
In reverse, the motion behaves like “sticky paper” because points that
touch during folding must stay together.
In a *monotone* blooming, distances across each hinge never decrease,
so neither does its interior dihedral angle.

`Path a b` is a continuous map on [0, 1] with prescribed endpoints `a` and `b`.
For each facet `F`, `f F` is a path of maps from `F` to space. The initial
map `(↑)` is the inclusion of `F` into space; it acts like the identity map
on points, forgetting only the proof that each point belongs to `F`.
Thus, as time `t` goes from 0 to 1, `f F t x` moves a point `x : F`
continuously from `x` to `lift 0 (U.develop F x)`, where `∘` denotes
function composition.
`Isometry (f F t)` requires all distances within `F` to stay constant.
`Monotone` means nondecreasing, here applied to pairwise distances
between hinged facets over time. `Antitone` means nonincreasing; for the
contact condition, this means that contact at any time implies contact at
all earlier times. -/
def EdgeUnfolding.IsMonotoneBlooming (U : EdgeUnfolding P)
    (f : (F : Facet P) → Path (↑) (lift 0 ∘ U.develop F)) : Prop :=
  (∀ t F, Isometry (f F t)) ∧
  (∀ F G, U.hinges.Adj F G → ∀ (x : F) (y : G),
    Monotone (fun t => dist (f F t x) (f G t y))) ∧
  ∀ F G : Facet P, ∀ (x : F) (y : G),
    Antitone (fun t => f F t x = f G t y)

/-- Unfolding `U` admits a monotone blooming. -/
def EdgeUnfolding.BloomsMonotonically (U : EdgeUnfolding P) : Prop :=
  ∃ f, U.IsMonotoneBlooming f

/-- Theorem. Every solid prismatoid admits an edge unfolding that blooms
monotonically. -/
theorem prismatoids_bloom (𝓟 : Prismatoid) (hs : 𝓟.IsSolid) :
    ∃ U : EdgeUnfolding 𝓟.body, U.BloomsMonotonically :=
  AbstractBridge.prismatoids_bloom

/-!
## Petal blooming
-/

/-- A petal unfolding keeps every base edge and just one lid edge.
We require the bridge from base to lid to consist of one trapezoid
(`F = G`) or two hinged triangles `F` and `G`. In the latter case `F` meets
the lid at a single vertex and `G` meets the base at a single vertex.

`↑F` denotes the underlying point set `(F : Set Space)` of facet `F`.
`↑b = 𝓟.B ∧ ↑a = 𝓟.A` identifies `b` and `a` as the base and lid facets.
Two distinct facets share an edge exactly when their intersection `S`
contains at least two distinct points (`S.Nontrivial`).
`H` ranges over all facets of `𝓟.body`, while `F` and `G` are the bridge facets.
`∀ H, hinged H a ↔ H = G` says only `G` is hinged to the lid.
`S.Subsingleton` means that set `S` contains at most one point. Every lateral
facet meets both the base and the lid. -/
def IsPetal (𝓟 : Prismatoid) (U : EdgeUnfolding 𝓟.body) : Prop :=
  let hinged := U.hinges.Adj
  ∃ b a F G : Facet 𝓟.body, ↑b = 𝓟.B ∧ ↑a = 𝓟.A ∧
    (∀ H ≠ b, (𝓟.B ∩ H).Nontrivial → hinged b H) ∧
    (∀ H, hinged H a ↔ H = G) ∧
    hinged b F ∧
    (F = G ∨ hinged F G ∧ (𝓟.A ∩ F).Subsingleton ∧ (𝓟.B ∩ G).Subsingleton)

/-- A finite planar point set `b` spans a polygon if its convex hull has
positive area. `(b : Set Plane)` views the finite set as a set of points. -/
def SpansPolygon (b : Finset Plane) : Prop :=
  (interior (convexHull ℝ (b : Set Plane))).Nonempty

/-- Theorem. If the base and lid of a solid prismatoid `𝓟` both have positive
area, `𝓟` admits a petal unfolding with prescribed base `𝓟.B` that blooms
monotonically. -/
theorem prismatoids_petal_bloom
    (𝓟 : Prismatoid) (hs : 𝓟.IsSolid)
    (hb : SpansPolygon 𝓟.b) (ha : SpansPolygon 𝓟.a) :
    ∃ U : EdgeUnfolding 𝓟.body, U.BloomsMonotonically ∧ IsPetal 𝓟 U :=
  AbstractBridge.prismatoids_petal_bloom

/-!
## Same hinges and blooming schedule at all heights
-/

/-- A blooming schedule `τ` assigns each hinge a nonempty open time interval
in [0, 1]. These intervals must be pairwise disjoint so that hinges open
one at a time. Unfolding `U` blooms monotonically on schedule `τ` if it admits
a monotone blooming in which each hinge is partway open only during its
assigned interval. We test this by asking when the distance `d t` between points on the two
hinged facets lies strictly between its initial value `d 0` and final value
`d 1`.

`Sym2 (Facet P)` is the type of unordered pairs `s(F, G)` of facets.
`U.hinges.edgeSet` consists of the pairs joined by a hinge. As a type,
`unitInterval` consists of real numbers `t` with a proof that `0 ≤ t ≤ 1`.
Thus `τ e : Set unitInterval` is a subset of [0, 1]. `E.PairwiseDisjoint τ`
means that for any two distinct edges `e` and `e′` in edge set `E`,
`τ e` and `τ e′` have no time in common. `Set.Ioo a b` is the open interval
`(a, b)`, so consecutive intervals may share an endpoint. -/
def EdgeUnfolding.BloomsOn (U : EdgeUnfolding P)
    (τ : Sym2 (Facet P) → Set unitInterval) : Prop :=
  U.hinges.edgeSet.PairwiseDisjoint τ ∧
  (∀ e ∈ U.hinges.edgeSet, ∃ a b : unitInterval, a < b ∧ τ e = Set.Ioo a b) ∧
  ∃ f, U.IsMonotoneBlooming f ∧
    ∀ F G, U.hinges.Adj F G → ∀ (x : F) (y : G),
      let d := fun t => dist (f F t x) (f G t y)
      ∀ t, d 0 < d t → d t < d 1 → t ∈ τ s(F, G)

/-- An edge unfolding `U` of a prismatoid `𝓟` works at all heights if `𝓟`
can bloom with the same hinges and the same schedule `τ` at every nonzero height.
The angles and speeds within each interval may depend on height.

`{ 𝓟 with h := h }` copies `𝓟` with only its height changed.
`e : U.hinges ≃g U'.hinges` is a graph isomorphism, a bijection of facets
that preserves hinge adjacency in both directions.
`↑(e F)` is the underlying point set of the facet `e F`; it must equal
the image of `F` under vertical scaling by `h / 𝓟.h`, which fixes the base
and takes the lid from height `𝓟.h` to height `h`.
`e.symm` is the inverse bijection, so `Sym2.map e.symm` maps both facets of a
hinge back to their original facets and `τ ∘ Sym2.map e.symm` gives it the
same time interval. -/
def WorksAtAllHeights (𝓟 : Prismatoid) (U : EdgeUnfolding 𝓟.body) : Prop :=
  ∃ τ, U.BloomsOn τ ∧
    ∀ h : ℝ, h ≠ 0 →
      let 𝓟' := { 𝓟 with h := h }
      let stretch (x : Space) : Space := !₂[x 0, x 1, h / 𝓟.h * x 2]
      ∃ U' : EdgeUnfolding 𝓟'.body, ∃ e : U.hinges ≃g U'.hinges,
        (∀ F : Facet 𝓟.body, ↑(e F) = (F : Set Space).image stretch) ∧
        U'.BloomsOn (τ ∘ Sym2.map e.symm)

/-- Theorem. A solid prismatoid can bloom with the same hinges and
schedule at every nonzero height, even when the base, the lid, or both
degenerate to points or segments. -/
theorem prismatoids_same_hinges_at_all_heights
    (𝓟 : Prismatoid) (hs : 𝓟.IsSolid) :
    ∃ U : EdgeUnfolding 𝓟.body, WorksAtAllHeights 𝓟 U :=
  AbstractBridge.prismatoids_same_hinges_at_all_heights

/-!
## Caterpillar cuts at all heights
-/

/-- The cuts of an unfolding `U` are the edges of `P` whose two incident facets
are not hinged together. `IsFace P e 1` says that a point set `e` is an edge of `P`. -/
def EdgeUnfolding.cuts (U : EdgeUnfolding P) : Set (Set Space) :=
  {e | IsFace P e 1 ∧
    ¬ ∃ F G, U.hinges.Adj F G ∧ e = (F : Set Space) ∩ G}

/-- In a caterpillar unfolding `U` of a prismatoid `𝓟`, the cuts consist of a
simple path (spine) through all lid vertices, together with one leaf edge
joining each base vertex `b` to a lid vertex `tip b`.

`S.extremePoints ℝ` is the vertex set of a convex polygon `S`.
Each edge `e ∈ U.cuts` is a set of points, the closed segment `segment ℝ p q`
between its endpoints `p` and `q`.
The bijection `spine : Fin n ≃ lidVertices` numbers the `n` lid vertices
from 0 to `n − 1`. `SimpleGraph.pathGraph n` joins consecutive indices.
The set-builder notation `{edge b (tip b) | b : baseVertices}` collects the leaf
edges, one for each base vertex `b`. -/
def IsCaterpillar (𝓟 : Prismatoid) (U : EdgeUnfolding 𝓟.body) : Prop :=
  let baseVertices := 𝓟.B.extremePoints ℝ
  let lidVertices := 𝓟.A.extremePoints ℝ
  let edge (p q : Space) := segment ℝ p q
  ∃ n : ℕ, ∃ spine : Fin n ≃ lidVertices,
    ∃ tip : baseVertices → lidVertices,
      let G := SimpleGraph.pathGraph n
      U.cuts = {e | ∃ i j, G.Adj i j ∧ e = edge (spine i) (spine j)} ∪
        {edge b (tip b) | b : baseVertices}

/-- Theorem. If the base and lid of a solid prismatoid `𝓟` both have positive
area, `𝓟` admits a petal unfolding with prescribed base `𝓟.B` whose cuts form
a caterpillar and whose hinges and blooming schedule work at every
nonzero height. -/
theorem prismatoids_same_caterpillar_cuts_at_all_heights
    (𝓟 : Prismatoid) (hs : 𝓟.IsSolid)
    (hb : SpansPolygon 𝓟.b) (ha : SpansPolygon 𝓟.a) :
    ∃ U : EdgeUnfolding 𝓟.body,
      IsPetal 𝓟 U ∧
      IsCaterpillar 𝓟 U ∧
      WorksAtAllHeights 𝓟 U :=
  AbstractBridge.prismatoids_same_caterpillar_cuts_at_all_heights

end Prismatoid.Abstract
