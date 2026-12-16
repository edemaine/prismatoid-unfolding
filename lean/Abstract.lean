import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Basic.SetLike.Basic
import Mathlib.LinearAlgebra.AffineSpace.Dimension
import Mathlib.Combinatorics.SimpleGraph.Acyclic

-- Only the proofs below depend on this project import.
import AbstractBridge

/-!
# Edge unfolding of convex prismatoids

We prove that every convex polyhedron with vertices on two parallel planes
can be cut along edges and unfolded continuously into a planar disk without
overlap. One choice of cuts gives a net at every positive distance between
the planes. If both planes contain polygonal faces, either can serve as
the base, keeping all its edges and exactly one edge of the other face intact.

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
The theorems require a solid body and positive height.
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

/-- Given a map `place F` placing each facet F of P into the plane,
`net place` is the union of the resulting images.
`Set.range f` is the set of all values of `f`, and
`⋃ F : Facet P` takes the union over all facets. -/
def net {P : Set Space} (place : (F : Facet P) → F → Plane) : Set Plane :=
  ⋃ F : Facet P, Set.range (place F)

/-- An edge unfolding of a polyhedron P places one rigid copy of each
of P's facets in a planar polygonal disk that folds onto the surface of P. -/
structure EdgeUnfolding (P : Set Space) where
  /-- The polyhedron P is a solid convex polytope. -/
  polytope : IsSolidPolytope P
  /-- The planar placement of each facet F. -/
  place : (F : Facet P) → F → Plane
  /-- The planar region `net place` formed by the placed facets must be
  homeomorphic to the closed unit disk. -/
  disk : net place ≃ₜ Metric.closedBall (0 : Plane) 1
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

/-- The planar net of the edge unfolding N.
We qualify `Prismatoid.Abstract.net` because an unqualified `net` would refer to
the method being defined. -/
def EdgeUnfolding.net {P : Set Space} (N : EdgeUnfolding P) : Set Plane :=
  Prismatoid.Abstract.net N.place

/-- Theorem. Every solid prismatoid has an edge unfolding, even when either
or both caps are points or segments. -/
theorem prismatoids_edge_unfold (𝓟 : Prismatoid) (hh : 0 < 𝓟.h)
    (hs : 𝓟.IsSolid) :
    ∃ _ : EdgeUnfolding 𝓟.body, True :=
  AbstractBridge.prismatoids_edge_unfold

variable {P : Set Space}

/-- A placement p preserves distances within each facet and agrees along
every retained hinge. `T.Adj F F'` means facets F and F' share a hinge in T.
Lean infers the metric space X from p, either the plane or 3D space. -/
def IsPlacement {X : Type} [MetricSpace X] (T : SimpleGraph (Facet P))
    (p : Facet P → Space → X) : Prop :=
  (∀ F, ∀ x ∈ F, ∀ y ∈ F, dist (p F x) (p F y) = dist x y) ∧
  (∀ F F', T.Adj F F' → ∀ x ∈ (F : Set Space) ∩ F', p F x = p F' x)

/-- The tree T gives the hinges of an edge unfolding N. Adjacent facets share
a whole edge. Two placed facet points coincide exactly when they represent
the same spatial point and their facets are connected by retained hinges
that all contain that point.
`T.IsTree` says the graph on all facets is connected and acyclic.
`Relation.EqvGen` takes the equivalence closure, allowing a chain of zero
or more hinges through x. -/
def EdgeUnfolding.HasHinges (N : EdgeUnfolding P) (T : SimpleGraph (Facet P)) : Prop :=
  T.IsTree ∧
  (∀ F G, T.Adj F G → (affineSpan ℝ ((F : Set Space) ∩ G)).finDim = 1) ∧
  ∀ (F G : Facet P) (x : F) (y : G), N.place F x = N.place G y ↔
    (x : Space) = y ∧
      Relation.EqvGen (fun a b : Facet P => T.Adj a b ∧ (x : Space) ∈ (a : Set Space) ∩ b) F G

/-- A blooming moves the closed facets continuously and rigidly from the
solid to the planar placement, preserving hinges. Contacts only disappear.
Any two points touching at time t already touched at every earlier time s.
`f t F x` is the position at time t of point x on facet F. The isometry e
embeds the final planar net in space. `→ᵃⁱ[ℝ]` denotes an affine isometry.
`Set.Icc 0 1 ×ˢ (F : Set Space)` is the Cartesian product of the closed
time interval [0, 1] and facet F. In `ContinuousOn`, `z.1` is time and
`z.2` is the material point, so continuity is joint in both. -/
def EdgeUnfolding.Blooms (N : EdgeUnfolding P) (T : SimpleGraph (Facet P)) : Prop :=
  ∃ f : ℝ → Facet P → Space → Space, ∃ e : Plane →ᵃⁱ[ℝ] Space,
    (∀ F, ContinuousOn (fun z : ℝ × Space => f z.1 F z.2) (Set.Icc 0 1 ×ˢ (F : Set Space))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsPlacement T (f t)) ∧
    (∀ (F : Facet P), ∀ x : F, f 0 F x = x ∧ f 1 F x = e (N.place F x)) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
      ∀ F F' : Facet P, ∀ x ∈ F, ∀ y ∈ F', f t F x = f t F' y → f s F x = f s F' y

/-- Theorem. Every solid prismatoid admits an edge unfolding that blooms.
The rigid motion g places the solid in arbitrary spatial coordinates.
`Space ≃ᵃⁱ[ℝ] Space` denotes a bijective affine isometry, and `g '' S`
means `S.image g`. -/
theorem prismatoids_bloom (𝓟 : Prismatoid) (hh : 0 < 𝓟.h)
    (hs : 𝓟.IsSolid) (g : Space ≃ᵃⁱ[ℝ] Space) :
    ∃ N : EdgeUnfolding (g '' 𝓟.body), ∃ T, N.HasHinges T ∧ N.Blooms T :=
  AbstractBridge.prismatoids_bloom

/-- A petal tree keeps every base edge and just one lid edge.
At most two lateral faces connect the base to the lid.
`∃! F, T.Adj F a` says exactly one facet F is hinged to the lid a. -/
def Petals (T : SimpleGraph (Facet P)) (B A : Set Space) : Prop :=
  ∃ b a : Facet P, ↑b = B ∧ ↑a = A ∧
    (∀ F, T.Adj b F ↔ (affineSpan ℝ (B ∩ F)).finDim = 1) ∧ (∃! F, T.Adj F a) ∧
    ∃ F, T.Adj F a ∧ (T.Adj b F ∨ ∃ F', T.Adj b F' ∧ T.Adj F' F)

/-- A finite planar point set b spans a polygon if its convex hull has
positive area. `(b : Set Plane)` views the finite set as a set of points. -/
def SpansPolygon (b : Finset Plane) : Prop :=
  (interior (convexHull ℝ (b : Set Plane))).Nonempty

/-- Theorem. When both caps have positive area, there is a petal unfolding
with prescribed base `𝓟.B` that blooms. The isometry g places the
prismatoid in space. -/
theorem prismatoids_bloom_with_prescribed_base
    (𝓟 : Prismatoid) (hh : 0 < 𝓟.h)
    (hb : SpansPolygon 𝓟.b) (ha : SpansPolygon 𝓟.a) (g : Space ≃ᵃⁱ[ℝ] Space) :
    let B := g '' 𝓟.B
    let A := g '' 𝓟.A
    ∃ N : EdgeUnfolding (g '' 𝓟.body), ∃ T, N.HasHinges T ∧ N.Blooms T ∧ Petals T B A :=
  AbstractBridge.prismatoids_bloom_with_prescribed_base

/-- Multiply the vertical coordinate of a spatial point x by the factor h. -/
def stretch (h : ℝ) (x : Space) : Space := !₂[x 0, x 1, h * x 2]

/-- Theorem. The same choice of cut edges unfolds a solid prismatoid at
every positive height, even for point or segment caps. The tree T records
the hinges that remain uncut.
`{ 𝓟 with h := h }` copies 𝓟 with only its height changed. `≃` denotes a bijection.
Here e sends each facet to its vertical stretch. In `T.comap e.symm`, two
new facets are adjacent exactly when their preimages are adjacent in T. -/
theorem prismatoids_admit_same_cutting_at_all_heights
    (𝓟 : Prismatoid) (hp : 0 < 𝓟.h)
    (hs : 𝓟.IsSolid) :
    ∃ T : SimpleGraph (Facet 𝓟.body), T.IsTree ∧ ∀ h : ℝ, 0 < h →
      let 𝓟' := { 𝓟 with h := h }
      ∃ e : Facet 𝓟.body ≃ Facet 𝓟'.body,
        (∀ F : Facet 𝓟.body, ↑(e F) = (F : Set Space).image (stretch (h / 𝓟.h))) ∧
        ∃ N : EdgeUnfolding 𝓟'.body, N.HasHinges (T.comap e.symm) :=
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

/-- A net U with fold f realizes cuts C on P if its boundary folds exactly
onto the cut edges, with at least two distinct boundary copies of every
point in each open cut edge. No interior point shares its image with any
other point of U. `openSegment ℝ p q` omits the endpoints p and q. -/
def EdgeUnfolding.RealizesCuts (N : EdgeUnfolding P) (C : Set (Set Space)) : Prop :=
  let U := N.net
  let f := N.fold
  (∀ x ∈ interior U, ∀ y ∈ U, f x = f y → x = y) ∧
  (∀ E ∈ C, IsFace P E 1) ∧ f '' frontier U = ⋃₀ C ∧
  ∀ E ∈ C, ∃ p q : Space, p ≠ q ∧ E = segment ℝ p q ∧
    ∀ z ∈ openSegment ℝ p q, ∃ x ∈ frontier U, ∃ y ∈ frontier U, x ≠ y ∧ f x = z ∧ f y = z

/-- Theorem. When both caps have positive area, one caterpillar of cuts
on 𝓟 works at every positive height h with prescribed base `𝓟.B`.
All base edges and exactly one lid edge remain intact. Scale each cut
vertically by `h / 𝓟.h`.
In `(fun E => stretch (h / 𝓟.h) '' E) '' C`, the inner image stretches
one edge point by point. The outer image applies this to every cut. -/
theorem prismatoids_admit_caterpillar_cuts_at_all_heights
    (𝓟 : Prismatoid) (hp : 0 < 𝓟.h)
    (hb : SpansPolygon 𝓟.b) (ha : SpansPolygon 𝓟.a) :
    ∃ C : Set (Set Space), C.Finite ∧ ∀ h : ℝ, 0 < h →
      let 𝓟' := { 𝓟 with h := h }
      let cuts := (fun E => stretch (h / 𝓟.h) '' E) '' C
      Caterpillar 𝓟' cuts ∧
      (∀ E ∈ cuts, ¬ E ⊆ 𝓟'.B) ∧ (∃! E, IsFace 𝓟'.body E 1 ∧ E ⊆ 𝓟'.A ∧ E ∉ cuts) ∧
      ∃ N : EdgeUnfolding 𝓟'.body, N.RealizesCuts cuts :=
  AbstractBridge.prismatoids_admit_caterpillar_cuts_at_all_heights

end Prismatoid.Abstract
