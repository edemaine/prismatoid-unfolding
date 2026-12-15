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

/-- `Facet P` is the type of facets of the polyhedron P.
`{S : Set Space // IsFace P S 2}` pairs each set S with a proof that it is
a facet. For `F : Facet P`, `F.val` is its underlying set of points. -/
abbrev Facet (P : Set Space) := {S : Set Space // IsFace P S 2}

/-- A convex polygon Q is the convex hull of a finite planar point set q,
where the hull has positive area (`(interior Q).Nonempty`). -/
def IsConvexPolygon (Q : Set Plane) : Prop :=
  (interior Q).Nonempty ∧ ∃ q : Finset Plane, Q = convexHull ℝ q

/-- A net of a solid P is a planar region U homeomorphic to a closed disk,
with polygonal boundary. The continuous fold f maps U onto the surface
of P, is injective on the interior of U, and acts by an affine isometry
on each polygon in a finite subdivision.
`Nonempty (U ≃ₜ Metric.closedBall (0 : Plane) 1)` says U is homeomorphic
to the closed unit disk. `frontier` means boundary, `Set.range f` is the
image of f, and `Set.InjOn f` restricts injectivity to the indicated set.
`Pairwise` tests distinct indices and `⋃ i, Q i` unions all the pieces.
`segment ℝ x y` is the closed segment from x to y.
`→ᵃⁱ[ℝ]` denotes an affine isometry. For `x : Q i`, the pair `⟨x.val,hx⟩`
represents the same point in U using the membership proof hx. -/
def Net (P : Set Space) (U : Set Plane) (f : U → Space) : Prop :=
  Nonempty (U ≃ₜ Metric.closedBall (0 : Plane) 1) ∧
  Continuous f ∧ Set.range f = frontier P ∧ Set.InjOn f {x : U | x.val ∈ interior U} ∧
  (∃ n : ℕ, ∃ Q : Fin n → Set Plane,
    (∀ i, IsConvexPolygon (Q i)) ∧
    Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))) ∧
    (⋃ i, Q i) = U ∧ ∃ G : Fin n → Plane →ᵃⁱ[ℝ] Space,
      ∀ i (x : Q i), ∃ hx : x.val ∈ U, f ⟨x.val,hx⟩ = G i x.val) ∧
  ∃ n : ℕ, ∃ a b : Fin n → Plane, frontier U = ⋃ i, segment ℝ (a i) (b i)

variable {P : Set Space}

/-- An edge unfolding of P retains a tree T of hinges between facets.
Each map `p F` places facet F rigidly in the plane. The placements agree
along hinges and form a net that folds back onto P face by face.
Two face copies meet in the net exactly at points joined by a chain
of retained hinges through the same spatial point.
`T.Adj F F'` means facets F and F' share a retained hinge. `T.IsTree` says
the graph on all facets is connected and acyclic. `Relation.EqvGen`
takes the equivalence closure, allowing a chain of zero or more hinges
through x. `f '' S` is another notation for `S.image f`, so `p F '' F.val`
is the planar image of facet F. -/
def Unfolding (T : SimpleGraph (Facet P)) (p : Facet P → Space → Plane) : Prop :=
  T.IsTree ∧
  (∀ F F', T.Adj F F' → (affineSpan ℝ (F.val ∩ F'.val)).finDim = 1) ∧
  (∀ F, ∀ x ∈ F.val, ∀ y ∈ F.val, dist (p F x) (p F y) = dist x y) ∧
  (∀ F F', T.Adj F F' → ∀ x ∈ F.val ∩ F'.val, p F x = p F' x) ∧
  (∀ F F', F ≠ F' → Disjoint (interior (p F '' F.val)) (interior (p F' '' F'.val))) ∧
  (∀ F F' : Facet P, ∀ x ∈ F.val, ∀ y ∈ F'.val, p F x = p F' y ↔ x = y ∧
    Relation.EqvGen (fun a b : Facet P => T.Adj a b ∧ x ∈ a.val ∩ b.val) F F') ∧
  ∃ (U : Set Plane) (f : U → Space), Net P U f ∧ U = ⋃ F, p F '' F.val ∧
    ∀ F, ∀ x ∈ F.val, ∃ hx : p F x ∈ U, f ⟨p F x,hx⟩ = x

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
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ F, ∀ x ∈ F.val, ∀ y ∈ F.val,
      dist (f t F x) (f t F y) = dist x y) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ F F', T.Adj F F' → ∀ x ∈ F.val ∩ F'.val, f t F x = f t F' x) ∧
    (∀ F, ∀ x ∈ F.val, f 0 F x = x ∧ f 1 F x = e (p F x)) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
      ∀ F F' : Facet P, ∀ x ∈ F.val, ∀ y ∈ F'.val, f t F x = f t F' y → f s F x = f s F' y

/-- Theorem. Every solid prismatoid blooms, even with point or segment
caps. The rigid motion g places the solid in arbitrary spatial coordinates.
`Space ≃ᵃⁱ[ℝ] Space` denotes a bijective affine isometry of space. -/
theorem edge_unfolding (𝓟 : Prismatoid) (hh : 0 < 𝓟.h)
    (hi : 𝓟.HasPositiveVolume) (g : Space ≃ᵃⁱ[ℝ] Space) :
    ∃ (T : SimpleGraph (Facet (g '' 𝓟.body))), ∃ p, Unfolding T p ∧ Blooms T p :=
  AbstractBridge.general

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
theorem prescribed_base (𝓟 : Prismatoid) (hh : 0 < 𝓟.h)
    (hb : SpansPolygon 𝓟.b) (ha : SpansPolygon 𝓟.a) (g : Space ≃ᵃⁱ[ℝ] Space) :
    let B := g '' 𝓟.B
    let A := g '' 𝓟.A
    ∃ (T : SimpleGraph (Facet (g '' 𝓟.body))), ∃ p,
      Unfolding T p ∧ Blooms T p ∧ Petals T B A :=
  AbstractBridge.prescribed

/-- The cuts C form a caterpillar on the vertices of prismatoid 𝓟.
Its spine is a simple path through all lid vertices. Each base vertex b
is a leaf joined to the lid vertex `tip b`.
`S.extremePoints ℝ` is the vertex set of a convex polytope S.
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

/-- Cutting prismatoid 𝓟 along the edges in C gives a net with one rigid
polygon per facet. Its boundary folds exactly onto the cuts. Each point
in the interior of a cut edge has at least two distinct boundary copies.
No interior point folds onto the same point as any other point of the net.
All base edges and exactly one lid edge remain intact.
`⋃₀ C` is the union of all the edges in C. `openSegment ℝ p q` omits
the endpoints of the segment from p to q. -/
def CutNet (𝓟 : Prismatoid) (C : Set (Set Space)) : Prop :=
  ∃ (U : Set Plane) (f : U → Space), Net 𝓟.body U f ∧
    (∀ x y : U, x.val ∈ interior U → f x = f y → x = y) ∧
    (∃ n : ℕ, ∃ Q : Fin n → Set Plane, ∃ G : Fin n → Plane →ᵃⁱ[ℝ] Space,
      (∀ i, IsConvexPolygon (Q i)) ∧
      Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))) ∧
      (⋃ i, Q i) = U ∧
      (∀ i (x : Q i), ∃ hx : x.val ∈ U, f ⟨x.val,hx⟩ = G i x.val) ∧
      (∀ i, IsFace 𝓟.body (G i '' Q i) 2) ∧
      (∀ S, IsFace 𝓟.body S 2 → ∃! i, G i '' Q i = S)) ∧
    (∀ E ∈ C, IsFace 𝓟.body E 1) ∧ f '' {x : U | x.val ∈ frontier U} = ⋃₀ C ∧
    (∀ E ∈ C, ∃ p q : Space, p ≠ q ∧ E = segment ℝ p q ∧
      ∀ z ∈ openSegment ℝ p q, ∃ x y : U, x ≠ y ∧ x.val ∈ frontier U ∧
        y.val ∈ frontier U ∧ f x = z ∧ f y = z) ∧
    (∀ E ∈ C, ¬ E ⊆ 𝓟.B) ∧ (∃! E, IsFace 𝓟.body E 1 ∧ E ⊆ 𝓟.A ∧ E ∉ C)

/-- Multiply the vertical coordinate of a spatial point x by the factor h. -/
def stretch (h : ℝ) (x : Space) : Space := !₂[x 0, x 1, h * x 2]

/-- Theorem. Every solid prismatoid has a single tree of retained hinges
that unfolds it at every positive height, even for point or segment caps.
`{ 𝓟 with h := h }` copies 𝓟 with only its height changed. `≃` denotes a bijection.
Here e sends each facet to its vertical stretch. In `T.comap e.symm`, two
new facets are adjacent exactly when their preimages are adjacent in T. -/
theorem all_heights (𝓟 : Prismatoid) (hp : 0 < 𝓟.h)
    (hi : 𝓟.HasPositiveVolume) :
    ∃ T : SimpleGraph (Facet 𝓟.body), T.IsTree ∧ ∀ h : ℝ, 0 < h →
      let 𝓟' := { 𝓟 with h := h }
      ∃ e : Facet 𝓟.body ≃ Facet 𝓟'.body,
        (∀ F, (e F).val = stretch (h / 𝓟.h) '' F.val) ∧
        ∃ p, Unfolding (T.comap e.symm) p :=
  AbstractBridge.all_heights

/-- Theorem. When both caps have positive area, one caterpillar of cuts
on 𝓟 works at every positive height h with prescribed base `𝓟.B`.
Scale each cut vertically by `h / 𝓟.h`.
In `(fun E => stretch (h / 𝓟.h) '' E) '' C`, the inner image stretches
one edge point by point. The outer image applies this to every cut. -/
theorem caterpillar_all_heights (𝓟 : Prismatoid) (hp : 0 < 𝓟.h)
    (hb : SpansPolygon 𝓟.b) (ha : SpansPolygon 𝓟.a) :
    ∃ C : Set (Set Space), C.Finite ∧ ∀ h : ℝ, 0 < h →
      let 𝓟' := { 𝓟 with h := h }
      let cuts := (fun E => stretch (h / 𝓟.h) '' E) '' C
      Caterpillar 𝓟' cuts ∧ CutNet 𝓟' cuts :=
  AbstractBridge.caterpillar_all_heights

end Prismatoid.Abstract
