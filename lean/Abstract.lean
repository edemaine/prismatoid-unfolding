import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Basic.SetLike.Basic
import Mathlib.LinearAlgebra.AffineSpace.Dimension
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Path
import Mathlib.Topology.UnitInterval

-- Only the proofs below depend on this project import.
import AbstractBridge

/-!
# Edge unfolding of convex prismatoids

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
`Fin n` indexes coordinates from 0 through n − 1, so `x 0` is the first
coordinate of x. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Lift a planar point to height h.
Mathlib's `!₂[x, y, z]` constructs the vector (x, y, z).
The subscript 2 specifies the Euclidean ℓ₂ metric. -/
def lift (h : ℝ) (x : Plane) : Space := !₂[x 0, x 1, h]

/-- A prismatoid 𝓟 is the convex hull of two convex polygons in parallel
planes at heights 0 and h. The finite planar point sets b and a generate
the polygons and may include points that are not vertices. Either polygon
may degenerate to a segment or a point.
The theorems require a solid body, so h is nonzero. A negative h
places the lid below the base.
In this file, we use `𝓟 : Prismatoid` for the data `𝓟.b`, `𝓟.a` and
`𝓟.h`, and `P : Set Space` for a polyhedron such as `𝓟.body`. -/
structure Prismatoid where
  b : Finset Plane
  a : Finset Plane
  h : ℝ

/-- The base `𝓟.B` of a prismatoid 𝓟 is the polygon spanned by the finite
planar point set `𝓟.b` and lifted to height 0.
`convexHull ℝ` takes the convex hull over the reals, and `S.image f` is
the image of S under f. -/
def Prismatoid.B (𝓟 : Prismatoid) : Set Space :=
  (convexHull ℝ 𝓟.b).image (lift 0)

/-- The lid `𝓟.A` of a prismatoid 𝓟 is the polygon spanned by the finite
planar point set `𝓟.a` and lifted to height `𝓟.h`. -/
def Prismatoid.A (𝓟 : Prismatoid) : Set Space :=
  (convexHull ℝ 𝓟.a).image (lift 𝓟.h)

/-- The body `𝓟.body` is the convex hull of the base `𝓟.B` and lid `𝓟.A`. -/
def Prismatoid.body (𝓟 : Prismatoid) : Set Space :=
  convexHull ℝ (𝓟.B ∪ 𝓟.A)

/-- A prismatoid is solid when its convex body has nonempty interior in 3D
space. `S.Nonempty` means that S contains a point. -/
def Prismatoid.IsSolid (𝓟 : Prismatoid) : Prop :=
  (interior 𝓟.body).Nonempty

/-- A solid convex polytope is the convex hull of a finite point set
and has nonempty interior in space. -/
def IsSolidPolytope (P : Set Space) : Prop :=
  (interior P).Nonempty ∧ ∃ v : Finset Space, P = convexHull ℝ v

/-- A d-dimensional face S of a convex polyhedron P is an exposed set
of affine dimension d. Vertices, edges and facets have dimensions 0, 1 and 2.
For nonempty S, `IsExposed ℝ P S` means that S consists of all points
of P maximizing some linear functional. `(affineSpan ℝ S).finDim` is the
dimension of the smallest affine subspace containing S. -/
def IsFace (P S : Set Space) (d : ℕ) : Prop :=
  IsExposed ℝ P S ∧ (affineSpan ℝ S).finDim = d

/-- `Facet P` is the type of facets of the polyhedron P.
`{S : Set Space // IsFace P S 2}` pairs each set S with a proof that it is
a facet. -/
abbrev Facet (P : Set Space) := {S : Set Space // IsFace P S 2}

/-- Tell Lean to treat a facet `F : Facet P` like its underlying set of
points, so that `x ∈ F` tests membership and `x : F` binds a point together
with a proof of membership. For `x : F`, `(x : Space)` gives its spatial point. -/
instance {P : Set Space} : SetLike (Facet P) Space :=
  SetLike.instSubtypeSet

/-!
## Edge unfolding
-/

/-!
Later declarations that use P take it as an implicit polyhedron parameter.
Lean can infer P from an argument such as `F : Facet P`.
-/
variable {P : Set Space}

/-- Given a map `place F` placing each facet F of P into the plane,
`net place` is the union of the resulting images.
`Set.range f` is the set of all values of `f`, and
`⋃ F : Facet P` takes the union over all facets. -/
def net (place : (F : Facet P) → F → Plane) : Set Plane :=
  ⋃ F : Facet P, Set.range (place F)

/-- An edge unfolding of a polyhedron P places one rigid copy of each
of P's facets in a planar polygonal region that folds onto the surface of P.
The interiors of distinct facet copies cannot overlap because the fold
would have to send a shared planar point to two different spatial points. -/
structure EdgeUnfolding (P : Set Space) where
  /-- The polyhedron P is a solid convex polytope. -/
  polytope : IsSolidPolytope P
  /-- The planar placement of each facet F. -/
  place : (F : Facet P) → F → Plane
  /-- The interior of the net is nonempty, and any two of its points can
  be joined by a path staying in the interior. -/
  connected : IsPathConnected (interior (net place))
  /-- The fold map from the planar region onto the surface of P.
  Only its values on the planar region matter. -/
  fold : Plane → Space
  /-- Each facet's placement preserves distances, and the fold sends
  each placed point back to its original spatial position. -/
  rigid : ∀ F : Facet P,
    Isometry (place F) ∧ ∀ x : F, fold (place F x) = x
  /-- The fold is injective on the interior of the planar region.
  (Distinct boundary points can fold to the same spatial point along a cut.) -/
  injective : Set.InjOn fold (interior (net place))

/-- The planar net of the edge unfolding U.
We qualify `Prismatoid.Abstract.net` because an unqualified `net` would refer to
the method being defined. -/
def EdgeUnfolding.net (U : EdgeUnfolding P) : Set Plane :=
  Prismatoid.Abstract.net U.place

/-- Theorem. Every solid prismatoid has an edge unfolding, even when the
base, the lid, or both degenerate to points or segments. -/
theorem prismatoids_edge_unfold (𝓟 : Prismatoid) (hs : 𝓟.IsSolid) :
    ∃ _ : EdgeUnfolding 𝓟.body, True :=
  AbstractBridge.prismatoids_edge_unfold

/-!
## Monotone blooming
-/

/-- The hinge graph `U.hinges` of an edge unfolding U is a subgraph of the
dual graph of P. The dual graph has one vertex per facet and joins facets
that share a polyhedron edge. Two distinct facets are hinged exactly when their
planar copies share at least two points. (Hinge graphs are necessarily
trees, but we do not need that fact.)

`U.hinges.Adj F G` means the hinge between F and G is retained (not cut).
`S.Nontrivial` means S contains two distinct points (as on a shared edge).
`SimpleGraph.fromRel` makes the relation symmetric (but it already is)
and excludes loops. -/
def EdgeUnfolding.hinges (U : EdgeUnfolding P) : SimpleGraph (Facet P) :=
  SimpleGraph.fromRel fun F G =>
    (Set.range (U.place F) ∩ Set.range (U.place G)).Nontrivial

/-- A blooming moves each closed facet continuously and rigidly from the
solid to the flat net. Hinges stay joined because each point of the net
follows a single trajectory. In a *monotone* blooming, distances across
each hinge never decrease, so neither does its interior dihedral angle.

`f : Path a b` gives a continuous map on [0, 1] together with proofs
that `f 0 = a` and `f 1 = b`. In `Path U.fold (lift 0)`, both endpoints
are maps from the plane to space. Continuity is pointwise in time, so for
each fixed z in the plane, `f t z` varies continuously with t.
For a point x of facet F, let `z = U.place F x` be its position in the net.
Its trajectory starts at `f 0 z = U.fold z = x` and ends at `f 1 z = lift 0 z`
in the plane at height zero.
`Isometry (f t ∘ U.place F)` requires all distances within F to stay
constant throughout the motion.
`Monotone` means nondecreasing, here applied to pairwise distances
between hinged facets over time.
`Antitone` on the contact condition means that points touching at time t
already touched at every earlier time (“sticky paper”), which prevents
collisions. -/
def EdgeUnfolding.IsMonotoneBlooming (U : EdgeUnfolding P)
    (f : Path U.fold (lift 0)) : Prop :=
  (∀ t F, Isometry (f t ∘ U.place F)) ∧
  (∀ F G, U.hinges.Adj F G → ∀ (x : F) (y : G),
    Monotone (fun t => dist (f t (U.place F x)) (f t (U.place G y)))) ∧
  ∀ x y : U.net, Antitone (fun t => f t x = f t y)

/-- Unfolding U admits a monotone blooming. -/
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
We also require a bridge of at most two lateral facets.
Two distinct facets share an edge exactly when they have at least two
points in common.

For a facet F, `↑F` denotes its underlying point set `(F : Set Space)`.
`∃ b a : Facet 𝓟.body, ↑b = 𝓟.B ∧ ↑a = 𝓟.A ∧ …` pairs the base and lid
with proofs that they are facets of `𝓟.body`, giving vertices b and a
of the hinge graph.
`∃! F, U.hinges.Adj F a` says exactly one facet F is hinged to the lid a.
`U.hinges.edist b a` counts hinges on a shortest path from base b to
lid a, or is ∞ if no path exists. Two intermediate facets give three hinges. -/
def IsPetal (𝓟 : Prismatoid) (U : EdgeUnfolding 𝓟.body) : Prop :=
  ∃ b a : Facet 𝓟.body, ↑b = 𝓟.B ∧ ↑a = 𝓟.A ∧
    (∀ F ≠ b, (𝓟.B ∩ F).Nontrivial → U.hinges.Adj b F) ∧
    (∃! F, U.hinges.Adj F a) ∧
    U.hinges.edist b a ≤ 3

/-- A finite planar point set b spans a polygon if its convex hull has
positive area. `(b : Set Plane)` views the finite set as a set of points. -/
def SpansPolygon (b : Finset Plane) : Prop :=
  (interior (convexHull ℝ (b : Set Plane))).Nonempty

/-- Theorem. If the base and lid of a solid prismatoid 𝓟 both have positive
area, 𝓟 admits a petal unfolding with prescribed base `𝓟.B` that blooms
monotonically. -/
theorem prismatoids_petal_bloom
    (𝓟 : Prismatoid) (hs : 𝓟.IsSolid)
    (hb : SpansPolygon 𝓟.b) (ha : SpansPolygon 𝓟.a) :
    ∃ U : EdgeUnfolding 𝓟.body, U.BloomsMonotonically ∧ IsPetal 𝓟 U :=
  AbstractBridge.prismatoids_petal_bloom

/-!
## Same hinges and blooming schedule at all heights
-/

/-- A blooming schedule τ assigns each hinge a nonempty open time interval
in [0, 1]. These intervals must be pairwise disjoint so that hinges open
one at a time. Unfolding U blooms monotonically on schedule τ if it admits
a monotone blooming in which each hinge is partway open only during its
assigned interval. We test this by asking when the distance d between
points on the two hinged facets lies strictly between its initial and
final values.

`Sym2 (Facet P)` is the type of unordered pairs `s(F, G)` of facets.
`U.hinges.edgeSet` consists of the pairs joined by a hinge. As a type,
`unitInterval` consists of real numbers t with a proof that 0 ≤ t ≤ 1.
Thus `τ e : Set unitInterval` is a subset of [0, 1]. `E.PairwiseDisjoint τ`
means that for any two distinct edges e and e′ in E, `τ e` and `τ e′`
have no time in common. `Set.Ioo a b` is the open interval (a, b), so
consecutive intervals may share an endpoint. -/
def EdgeUnfolding.BloomsOn (U : EdgeUnfolding P)
    (τ : Sym2 (Facet P) → Set unitInterval) : Prop :=
  U.hinges.edgeSet.PairwiseDisjoint τ ∧
  (∀ e ∈ U.hinges.edgeSet, ∃ a b : unitInterval, a < b ∧ τ e = Set.Ioo a b) ∧
  ∃ f, U.IsMonotoneBlooming f ∧
    ∀ F G, U.hinges.Adj F G → ∀ (x : F) (y : G),
      let d := fun t => dist (f t (U.place F x)) (f t (U.place G y))
      ∀ t, d 0 < d t → d t < d 1 → t ∈ τ s(F, G)

/-- An edge unfolding U works at all heights if the prismatoid can bloom
with the same hinges and the same schedule τ at every nonzero height.
The angles and speeds within each interval may depend on height.

`{ 𝓟 with h := h }` copies 𝓟 with only its height changed.
`e : U.hinges ≃g U'.hinges` is a graph isomorphism, a bijection of facets
that preserves hinge adjacency in both directions.
`↑(e F)` is the underlying point set of the facet `e F`. It must equal
the image of F under vertical scaling by `h / 𝓟.h`, which fixes the base
and takes the lid from height `𝓟.h` to height h.
`Sym2.map e.symm` maps both facets of a hinge back to their original
facets so that `τ ∘ Sym2.map e.symm` gives it the same time interval. -/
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

/-- The cuts of U are the edges of P whose two incident facets are
not hinged together. `IsFace P e 1` says that e is an edge of P. -/
def EdgeUnfolding.cuts (U : EdgeUnfolding P) : Set (Set Space) :=
  {e | IsFace P e 1 ∧
    ¬ ∃ F G, U.hinges.Adj F G ∧ e = (F : Set Space) ∩ G}

/-- The cuts of unfolding U form a caterpillar on the vertices of prismatoid 𝓟.
Its spine is a simple path through all lid vertices. Each base vertex b
is a leaf joined to the lid vertex `tip b`.

`S.extremePoints ℝ` is the vertex set of a convex polygon S.
Each edge `e ∈ U.cuts` is a set of points, the closed segment `segment ℝ p q`
between its endpoints p and q.
The bijection `spine : Fin n ≃ lidVertices` numbers the n lid vertices
from 0 to n − 1. `SimpleGraph.pathGraph n` joins consecutive indices.
`{edge b (tip b) | b : baseVertices}` collects the leaf edges, one for
each base vertex b. -/
def IsCaterpillar (𝓟 : Prismatoid) (U : EdgeUnfolding 𝓟.body) : Prop :=
  let baseVertices := 𝓟.B.extremePoints ℝ
  let lidVertices := 𝓟.A.extremePoints ℝ
  let edge (p q : Space) := segment ℝ p q
  ∃ n : ℕ, ∃ spine : Fin n ≃ lidVertices,
    ∃ tip : baseVertices → lidVertices,
      let G := SimpleGraph.pathGraph n
      U.cuts = {e | ∃ i j, G.Adj i j ∧ e = edge (spine i) (spine j)} ∪
        {edge b (tip b) | b : baseVertices}

/-- Theorem. If the base and lid of a solid prismatoid 𝓟 both have positive
area, 𝓟 admits a petal unfolding with prescribed base `𝓟.B` whose cuts form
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
