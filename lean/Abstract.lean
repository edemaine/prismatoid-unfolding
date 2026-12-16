import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Basic.SetLike.Basic
import Mathlib.LinearAlgebra.AffineSpace.Dimension
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Path

-- Only the proofs below depend on this project import.
import AbstractBridge

/-!
# Edge unfolding of convex prismatoids

We prove that every convex polyhedron with vertices on two parallel planes
can be cut along edges and unfolded continuously without overlap into an
interior-connected planar region. One choice of cuts gives a net at every
positive distance between the planes. If both planes contain polygonal faces,
either can serve as the base, keeping all its edges and exactly one edge of
the other face intact.

To check that the results are stated correctly, you need only review the
definitions and theorem statements in this file. Lean checks the proofs
through `AbstractBridge`.
-/

noncomputable section

namespace Prismatoid.Abstract

-- The project and its geometric object share a name.
set_option linter.dupNamespace false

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
the polygons. Either polygon may degenerate to a segment or a point.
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
with a proof of membership. Write `↑F` for the underlying set when the type
is clear from context, or `(F : Set Space)` to specify the type. For `x : F`,
`(x : Space)` gives its spatial point. -/
instance {P : Set Space} : SetLike (Facet P) Space :=
  SetLike.instSubtypeSet

-- Later declarations that use P take it as an implicit polyhedron parameter.
-- Lean can infer P from an argument such as `F : Facet P`.
variable {P : Set Space}

/-- Given a map `place F` placing each facet F of P into the plane,
`net place` is the union of the resulting images.
`Set.range f` is the set of all values of `f`, and
`⋃ F : Facet P` takes the union over all facets. -/
def net (place : (F : Facet P) → F → Plane) : Set Plane :=
  ⋃ F : Facet P, Set.range (place F)

/-- An edge unfolding of a polyhedron P places one rigid copy of each
of P's facets in a planar polygonal region that folds onto the surface of P. -/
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

/-- Theorem. Every solid prismatoid has an edge unfolding, even when either
or both caps are points or segments. -/
theorem prismatoids_edge_unfold (𝓟 : Prismatoid) (hs : 𝓟.IsSolid) :
    ∃ _ : EdgeUnfolding 𝓟.body, True :=
  AbstractBridge.prismatoids_edge_unfold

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
are maps from the plane to space. The map `lift 0` places each planar
point at height zero.
For a point x of facet F, let `z = U.place F x` be its position in the net.
Then `f t z` moves continuously from `f 0 z = U.fold z = x` to `f 1 z = lift 0 z`.
`Isometry (f t ∘ U.place F)` requires all distances within F to stay
constant throughout the motion.
`Monotone` means nondecreasing, here applied to pairwise distances
between hinged facets over time.
`Antitone` on the contact condition means that points touching at time t
already touched at every earlier time (“sticky paper”), which prevents
collisions. -/
def EdgeUnfolding.BloomsMonotonically (U : EdgeUnfolding P) : Prop :=
  ∃ f : Path U.fold (lift 0),
    (∀ t F, Isometry (f t ∘ U.place F)) ∧
    (∀ F G, U.hinges.Adj F G → ∀ (x : F) (y : G),
      Monotone (fun t => dist (f t (U.place F x)) (f t (U.place G y)))) ∧
    ∀ x ∈ U.net, ∀ y ∈ U.net, Antitone (fun t => f t x = f t y)

/-- Theorem. Every solid prismatoid admits an edge unfolding that blooms
monotonically. -/
theorem prismatoids_bloom (𝓟 : Prismatoid) (hs : 𝓟.IsSolid) :
    ∃ U : EdgeUnfolding 𝓟.body, U.BloomsMonotonically :=
  AbstractBridge.prismatoids_bloom

/-- A petal unfolding keeps every base edge and just one lid edge.
We also require a bridge of at most two lateral facets.
Two distinct facets share an edge exactly when they have at least two
points in common.
`∃! F, U.hinges.Adj F a` says exactly one facet F is hinged to the lid a.
`U.hinges.edist b a` counts hinges on a shortest path from base b to
lid a, or is ∞ if no path exists. Two intermediate facets give three hinges. -/
def EdgeUnfolding.IsPetal (U : EdgeUnfolding P) (B A : Set Space) : Prop :=
  ∃ b a : Facet P, ↑b = B ∧ ↑a = A ∧
    (∀ F, U.hinges.Adj b F ↔ F ≠ b ∧ (B ∩ F).Nontrivial) ∧
    (∃! F, U.hinges.Adj F a) ∧
    U.hinges.edist b a ≤ 3

/-- A finite planar point set b spans a polygon if its convex hull has
positive area. `(b : Set Plane)` views the finite set as a set of points. -/
def SpansPolygon (b : Finset Plane) : Prop :=
  (interior (convexHull ℝ (b : Set Plane))).Nonempty

/-- Theorem. Every solid prismatoid with both caps of positive area admits
a petal unfolding with prescribed base `𝓟.B` that blooms monotonically. -/
theorem prismatoids_bloom_with_prescribed_base
    (𝓟 : Prismatoid) (hs : 𝓟.IsSolid)
    (hb : SpansPolygon 𝓟.b) (ha : SpansPolygon 𝓟.a) :
    ∃ U : EdgeUnfolding 𝓟.body, U.BloomsMonotonically ∧ U.IsPetal 𝓟.B 𝓟.A :=
  AbstractBridge.prismatoids_bloom_with_prescribed_base

/-- Multiply the vertical coordinate of a spatial point x by the factor h. -/
def stretch (h : ℝ) (x : Space) : Space := !₂[x 0, x 1, h * x 2]

/-- Theorem. The same choice of cut edges unfolds a solid prismatoid at
every nonzero height, even for point or segment caps. The graph H records
the hinges that remain uncut.
`{ 𝓟 with h := h }` copies 𝓟 with only its height changed. `≃` denotes a bijection.
Here e sends each facet to its vertical stretch. In `H.comap e.symm`, two
new facets are adjacent exactly when their preimages are adjacent in H. -/
theorem prismatoids_admit_same_cutting_at_all_heights
    (𝓟 : Prismatoid) (hs : 𝓟.IsSolid) :
    ∃ H : SimpleGraph (Facet 𝓟.body), ∀ h : ℝ, h ≠ 0 →
      let 𝓟' := { 𝓟 with h := h }
      ∃ e : Facet 𝓟.body ≃ Facet 𝓟'.body,
        (∀ F : Facet 𝓟.body, ↑(e F) = (F : Set Space).image (stretch (h / 𝓟.h))) ∧
        ∃ U : EdgeUnfolding 𝓟'.body, U.hinges = H.comap e.symm :=
  AbstractBridge.prismatoids_admit_same_cutting_at_all_heights

/-- The cuts C form a caterpillar on the vertices of prismatoid 𝓟.
Its spine is a simple path through all lid vertices. Each base vertex b
is a leaf joined to the lid vertex `tip b`.
`S.extremePoints ℝ` is the vertex set of a convex polytope S.
`Set.range path` is the set of vertices visited by the path.
`segment ℝ p q` is the closed segment from p to q.
For `i : Fin n`, the indices `i.castSucc` and `i.succ` are i and i + 1
in `Fin (n+1)`. They select consecutive vertices of the path. -/
def Caterpillar (𝓟 : Prismatoid) (C : Set (Set Space)) : Prop :=
  let baseVertices := 𝓟.B.extremePoints ℝ
  let lidVertices := 𝓟.A.extremePoints ℝ
  Disjoint 𝓟.B 𝓟.A ∧ 𝓟.body.extremePoints ℝ = baseVertices ∪ lidVertices ∧
  ∃ n : ℕ, ∃ path : Fin (n+1) → Space, Function.Injective path ∧
    Set.range path = lidVertices ∧
    ∃ tip : Space → Space, (∀ b ∈ baseVertices, tip b ∈ lidVertices) ∧
    C = Set.range (fun i : Fin n => segment ℝ (path i.castSucc) (path i.succ)) ∪
      (fun b => segment ℝ b (tip b)) '' baseVertices

/-- An unfolding U with planar region R and fold f realizes cuts C on P
if the boundary of R folds exactly onto the cut edges, with at least two
distinct boundary copies of every point in each open cut edge. No interior
point shares its image with any other point of R.
`openSegment ℝ p q` omits the endpoints p and q. -/
def EdgeUnfolding.RealizesCuts (U : EdgeUnfolding P) (C : Set (Set Space)) : Prop :=
  let R := U.net
  let f := U.fold
  (∀ x ∈ interior R, ∀ y ∈ R, f x = f y → x = y) ∧
  (∀ E ∈ C, IsFace P E 1) ∧ f '' frontier R = ⋃₀ C ∧
  ∀ E ∈ C, ∃ p q : Space, p ≠ q ∧ E = segment ℝ p q ∧
    ∀ z ∈ openSegment ℝ p q, ∃ x ∈ frontier R, ∃ y ∈ frontier R, x ≠ y ∧ f x = z ∧ f y = z

/-- Theorem. For a solid prismatoid 𝓟 with both caps of positive area,
one caterpillar of cuts works at every nonzero height h with prescribed base `𝓟.B`.
All base edges and exactly one lid edge remain intact. Scale each cut
vertically by `h / 𝓟.h`.
In `(fun E => stretch (h / 𝓟.h) '' E) '' C`, the inner image stretches
one edge point by point. The outer image applies this to every cut. -/
theorem prismatoids_admit_caterpillar_cuts_at_all_heights
    (𝓟 : Prismatoid) (hs : 𝓟.IsSolid)
    (hb : SpansPolygon 𝓟.b) (ha : SpansPolygon 𝓟.a) :
    ∃ C : Set (Set Space), C.Finite ∧ ∀ h : ℝ, h ≠ 0 →
      let 𝓟' := { 𝓟 with h := h }
      let cuts := (fun E => stretch (h / 𝓟.h) '' E) '' C
      Caterpillar 𝓟' cuts ∧
      (∀ E ∈ cuts, ¬ E ⊆ 𝓟'.B) ∧ (∃! E, IsFace 𝓟'.body E 1 ∧ E ⊆ 𝓟'.A ∧ E ∉ cuts) ∧
      ∃ U : EdgeUnfolding 𝓟'.body, U.RealizesCuts cuts :=
  AbstractBridge.prismatoids_admit_caterpillar_cuts_at_all_heights

end Prismatoid.Abstract
