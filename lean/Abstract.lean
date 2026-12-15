import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.AffineSpace.Dimension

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
The theorems require positive height and positive volume.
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

/-- A prismatoid has positive volume exactly when its convex body has
nonempty interior in 3D space. `S.Nonempty` means that S contains a point. -/
def Prismatoid.HasPositiveVolume (𝓟 : Prismatoid) : Prop :=
  (interior 𝓟.body).Nonempty

/-- A d-dimensional face S of a convex polyhedron P is an exposed set
of affine dimension d. Vertices, edges and facets have dimensions 0, 1 and 2.
For nonempty S, `IsExposed ℝ P S` means that S consists of all points
of P maximizing some linear functional. `(affineSpan ℝ S).finDim` is the
dimension of the smallest affine subspace containing S. -/
def IsFace (P S : Set Space) (d : ℕ) : Prop :=
  IsExposed ℝ P S ∧ (affineSpan ℝ S).finDim = d

/-- A convex polygon Q is the convex hull of a finite planar point set q,
where the hull must have positive area (`(interior Q).Nonempty`). -/
def IsConvexPolygon (Q : Set Plane) : Prop :=
  (interior Q).Nonempty ∧ ∃ q : Finset Plane, Q = convexHull ℝ q

/-- A net for an edge unfolding of a polyhedron P consists of a planar
polygonal disk U and a function f that folds U continuously onto the
surface of P. The fold must be injective on the interior of U. The disk
must admit a finite subdivision into convex polygons such that f maps
exactly one polygon rigidly onto each facet.
Only the values of f on U matter. `Nonempty (U ≃ₜ Metric.closedBall (0 : Plane) 1)`
says U is homeomorphic to the closed unit disk. `frontier` means boundary,
`f '' U` is the image of U, and `Set.InjOn` restricts injectivity to a set.
`⋃₀ 𝒬` is the union of the polygons in 𝒬. `𝒬.PairwiseDisjoint interior`
says distinct polygons have disjoint interiors. `Set.BijOn (Set.image f)`
says taking images under f gives a bijection from polygons to facets.
`→ᵃⁱ[ℝ]` denotes an affine isometry, and `Set.EqOn f g Q` says f and g
agree on Q. `⋃ i` takes an indexed union, and `segment ℝ x y` is the
closed segment from x to y. -/
def IsEdgeNet (P : Set Space) (U : Set Plane) (f : Plane → Space) : Prop :=
  Nonempty (U ≃ₜ Metric.closedBall (0 : Plane) 1) ∧
  ContinuousOn f U ∧ f '' U = frontier P ∧ Set.InjOn f (interior U) ∧
  (∃ 𝒬 : Set (Set Plane), 𝒬.Finite ∧ ⋃₀ 𝒬 = U ∧ 𝒬.PairwiseDisjoint interior ∧
    Set.BijOn (Set.image f) 𝒬 {S | IsFace P S 2} ∧
    ∀ Q ∈ 𝒬, IsConvexPolygon Q ∧ ∃ g : Plane →ᵃⁱ[ℝ] Space, Set.EqOn f g Q) ∧
  ∃ n : ℕ, ∃ a b : Fin n → Plane, frontier U = ⋃ i, segment ℝ (a i) (b i)

/-- Theorem. Every solid prismatoid has an edge net, even when either
or both caps are points or segments. The rigid motion g places the solid
in arbitrary spatial coordinates. `Space ≃ᵃⁱ[ℝ] Space` denotes a bijective
affine isometry of space. -/
theorem prismatoids_edge_unfold (𝓟 : Prismatoid) (hh : 0 < 𝓟.h)
    (hi : 𝓟.HasPositiveVolume) (g : Space ≃ᵃⁱ[ℝ] Space) :
    ∃ U f, IsEdgeNet (g '' 𝓟.body) U f :=
  AbstractBridge.prismatoids_edge_unfold

/-- `Facet P` is the type of facets of the polyhedron P.
`{S : Set Space // IsFace P S 2}` pairs each set S with a proof that it is
a facet. For `F : Facet P`, `F.val` is its underlying set of points. -/
abbrev Facet (P : Set Space) := {S : Set Space // IsFace P S 2}

variable {P : Set Space}

/-- A placement p preserves distances within each facet and agrees along
every retained hinge. `T.Adj F F'` means facets F and F' share a hinge in T.
Lean infers the metric space X from p, either the plane or 3D space. -/
def IsPlacement {X : Type} [MetricSpace X] (T : SimpleGraph (Facet P))
    (p : Facet P → Space → X) : Prop :=
  (∀ F, ∀ x ∈ F.val, ∀ y ∈ F.val, dist (p F x) (p F y) = dist x y) ∧
  (∀ F F', T.Adj F F' → ∀ x ∈ F.val ∩ F'.val, p F x = p F' x)

/-- An edge unfolding of P retains a tree T of hinges between facets.
Each map `p F` places facet F rigidly in the plane. The placements agree
along hinges and form a net that folds back onto P face by face.
Two face copies meet in the net exactly at points joined by a chain
of retained hinges through the same spatial point.
`T.IsTree` says the graph on all facets is connected and acyclic.
`Relation.EqvGen` takes the equivalence closure, allowing a chain of zero
or more hinges through x. `p F '' F.val` is the planar image of facet F. -/
def IsEdgeUnfolding (T : SimpleGraph (Facet P)) (p : Facet P → Space → Plane) : Prop :=
  T.IsTree ∧
  (∀ F F', T.Adj F F' → (affineSpan ℝ (F.val ∩ F'.val)).finDim = 1) ∧
  IsPlacement T p ∧
  (∀ F F', F ≠ F' → Disjoint (interior (p F '' F.val)) (interior (p F' '' F'.val))) ∧
  (∀ F F' : Facet P, ∀ x ∈ F.val, ∀ y ∈ F'.val, p F x = p F' y ↔ x = y ∧
    Relation.EqvGen (fun a b : Facet P => T.Adj a b ∧ x ∈ a.val ∩ b.val) F F') ∧
  ∃ (U : Set Plane) (f : Plane → Space), IsEdgeNet P U f ∧ U = ⋃ F, p F '' F.val ∧
    ∀ F, ∀ x ∈ F.val, f (p F x) = x

/-- A blooming moves the closed facets continuously and rigidly from the
solid to the planar placement, preserving hinges. Contacts only disappear.
Any two points touching at time t already touched at every earlier time s.
`f t F x` is the position at time t of point x on facet F. The isometry e
embeds the final planar net in space.
`Set.Icc 0 1 ×ˢ F.val` is the Cartesian product of the closed time interval
[0, 1] and facet F. In `ContinuousOn`, `z.1` is time and `z.2` is the
material point, so continuity is joint in both. -/
def Blooms (T : SimpleGraph (Facet P)) (p : Facet P → Space → Plane) : Prop :=
  ∃ f : ℝ → Facet P → Space → Space, ∃ e : Plane →ᵃⁱ[ℝ] Space,
    (∀ F, ContinuousOn (fun z : ℝ × Space => f z.1 F z.2) (Set.Icc 0 1 ×ˢ F.val)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsPlacement T (f t)) ∧
    (∀ F, ∀ x ∈ F.val, f 0 F x = x ∧ f 1 F x = e (p F x)) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
      ∀ F F' : Facet P, ∀ x ∈ F.val, ∀ y ∈ F'.val, f t F x = f t F' y → f s F x = f s F' y

/-- Theorem. Every solid prismatoid admits an edge unfolding that blooms. -/
theorem prismatoids_bloom (𝓟 : Prismatoid) (hh : 0 < 𝓟.h)
    (hi : 𝓟.HasPositiveVolume) (g : Space ≃ᵃⁱ[ℝ] Space) :
    ∃ (T : SimpleGraph (Facet (g '' 𝓟.body))), ∃ p, IsEdgeUnfolding T p ∧ Blooms T p :=
  AbstractBridge.prismatoids_bloom

/-- A petal tree keeps every base edge and just one lid edge.
At most two lateral faces connect the base to the lid.
`∃! F, T.Adj F a` says exactly one facet F is hinged to the lid a. -/
def Petals (T : SimpleGraph (Facet P)) (B A : Set Space) : Prop :=
  ∃ b a : Facet P, b.val = B ∧ a.val = A ∧
    (∀ F, T.Adj b F ↔ (affineSpan ℝ (B ∩ F.val)).finDim = 1) ∧ (∃! F, T.Adj F a) ∧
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
    ∃ (T : SimpleGraph (Facet (g '' 𝓟.body))), ∃ p,
      IsEdgeUnfolding T p ∧ Blooms T p ∧ Petals T B A :=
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
    (hi : 𝓟.HasPositiveVolume) :
    ∃ T : SimpleGraph (Facet 𝓟.body), T.IsTree ∧ ∀ h : ℝ, 0 < h →
      let 𝓟' := { 𝓟 with h := h }
      ∃ e : Facet 𝓟.body ≃ Facet 𝓟'.body,
        (∀ F, (e F).val = stretch (h / 𝓟.h) '' F.val) ∧
        ∃ p, IsEdgeUnfolding (T.comap e.symm) p :=
  AbstractBridge.prismatoids_admit_same_cutting_at_all_heights

/-- The cuts C form a caterpillar on the vertices of prismatoid 𝓟.
Its spine is a simple path through all lid vertices. Each base vertex b
is a leaf joined to the lid vertex `tip b`.
`S.extremePoints ℝ` is the vertex set of a convex polytope S.
`Set.range path` is the set of vertices visited by the path.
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
def RealizesCuts (P : Set Space) (C : Set (Set Space)) (U : Set Plane) (f : Plane → Space) : Prop :=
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
      ∃ U f, IsEdgeNet 𝓟'.body U f ∧ RealizesCuts 𝓟'.body cuts U f :=
  AbstractBridge.prismatoids_admit_caterpillar_cuts_at_all_heights

end Prismatoid.Abstract
