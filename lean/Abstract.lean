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

/-- A prismatoid is the convex hull of two convex polygons in parallel
planes at heights 0 and h. The finite planar point sets b and a generate
the polygons. Either polygon may degenerate to a segment or a point.
The theorems require positive height and positive volume.
`P.b`, `P.a` and `P.h` select the three fields of P. -/
structure Prismatoid where
  b : Finset Plane
  a : Finset Plane
  h : ℝ

/-- The base `P.B` of a prismatoid P is the polygon spanned by the finite
planar point set `P.b` and lifted to height 0.
`convexHull ℝ` takes the convex hull over the reals, and `f '' S` is
the image of S under f. -/
def Prismatoid.B (P : Prismatoid) : Set Space :=
  lift 0 '' convexHull ℝ P.b

/-- The lid `P.A` of a prismatoid P is the polygon spanned by the finite
planar point set `P.a` and lifted to height `P.h`. -/
def Prismatoid.A (P : Prismatoid) : Set Space :=
  lift P.h '' convexHull ℝ P.a

/-- The body `P.body` is the convex hull of the base `P.B` and lid `P.A`. -/
def Prismatoid.body (P : Prismatoid) : Set Space :=
  convexHull ℝ (P.B ∪ P.A)

/-- A prismatoid has positive volume exactly when its convex body has
nonempty interior in 3D space. `S.Nonempty` means that S contains a point. -/
def Prismatoid.HasPositiveVolume (P : Prismatoid) : Prop :=
  (interior P.body).Nonempty

/-- A facet S of a solid K is its entire two-dimensional intersection
with a supporting plane.
`(affineSpan ℝ S).finDim` is the dimension of the smallest affine
subspace containing the set S of points in 3D space.
`inner ℝ v x` is the dot product of the outward normal v with x. -/
def Facet (K S : Set Space) : Prop :=
  (affineSpan ℝ S).finDim = 2 ∧ ∃ (v : Space) (c : ℝ), v ≠ 0 ∧
    (∀ x ∈ K, inner ℝ v x ≤ c) ∧ S = {x ∈ K | inner ℝ v x = c}

/-- The faces used in the unfolding are exactly the facets of K.
`{S : Set Space // Facet K S}` pairs each set S with a proof that it is
a facet. For a face i, `i.val` is its underlying set of points. -/
abbrev Face (K : Set Space) := {S : Set Space // Facet K S}

/-- A convex polygon is a compact intersection of finitely many closed
halfplanes with nonempty interior.
`(interior P).Nonempty` means that P contains an open disk of positive radius.
`Plane →ᵃ[ℝ] ℝ` denotes real affine functions on the plane.
Each inequality `0 ≤ L i x` describes one halfplane. -/
def Polygon (P : Set Plane) : Prop :=
  IsCompact P ∧ (interior P).Nonempty ∧
    ∃ n : ℕ, ∃ L : Fin n → Plane →ᵃ[ℝ] ℝ, P = {x | ∀ i, 0 ≤ L i x}

/-- A net of a solid K is a planar region U homeomorphic to a closed disk,
with polygonal boundary. The continuous fold f maps U onto the surface
of K, is injective on the interior of U, and acts by an affine isometry
on each polygon in a finite subdivision.
`Nonempty (U ≃ₜ Metric.closedBall (0 : Plane) 1)` says U is homeomorphic
to the closed unit disk. `frontier` means boundary, `Set.range f` is the
image of f, and `Set.InjOn f` restricts injectivity to the indicated set.
`Pairwise` tests distinct indices and `⋃ i, P i` unions all the pieces.
`segment ℝ x y` is the closed segment from x to y.
`→ᵃⁱ[ℝ]` denotes an affine isometry. For `x : P i`, the pair `⟨x.val,hx⟩`
represents the same point in U using the membership proof hx. -/
def Net (K : Set Space) (U : Set Plane) (f : U → Space) : Prop :=
  Nonempty (U ≃ₜ Metric.closedBall (0 : Plane) 1) ∧
  Continuous f ∧ Set.range f = frontier K ∧ Set.InjOn f {x : U | x.val ∈ interior U} ∧
  (∃ n : ℕ, ∃ P : Fin n → Set Plane,
    (∀ i, Polygon (P i)) ∧
    Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
    (⋃ i, P i) = U ∧ ∃ G : Fin n → Plane →ᵃⁱ[ℝ] Space,
      ∀ i (x : P i), ∃ hx : x.val ∈ U, f ⟨x.val,hx⟩ = G i x.val) ∧
  ∃ n : ℕ, ∃ a b : Fin n → Plane, frontier U = ⋃ i, segment ℝ (a i) (b i)

variable {K : Set Space}

/-- An edge unfolding of K retains a tree T of hinges between facets.
Each map `p i` places facet i rigidly in the plane. The placements agree
along hinges and form a net that folds back onto K face by face.
Two face copies meet in the net exactly at points joined by a chain
of retained hinges through the same spatial point.
`T.Adj i j` means faces i and j share a retained hinge. `T.IsTree` says
the graph on all facets is connected and acyclic. `Relation.EqvGen`
takes the equivalence closure, allowing a chain of zero or more hinges
through x. -/
def Unfolding (T : SimpleGraph (Face K)) (p : Face K → Space → Plane) : Prop :=
  T.IsTree ∧
  (∀ i j, T.Adj i j → (affineSpan ℝ (i.val ∩ j.val)).finDim = 1) ∧
  (∀ i, ∀ x ∈ i.val, ∀ y ∈ i.val, dist (p i x) (p i y) = dist x y) ∧
  (∀ i j, T.Adj i j → ∀ x ∈ i.val ∩ j.val, p i x = p j x) ∧
  (∀ i j, i ≠ j → Disjoint (interior (p i '' i.val)) (interior (p j '' j.val))) ∧
  (∀ i j : Face K, ∀ x ∈ i.val, ∀ y ∈ j.val, p i x = p j y ↔ x = y ∧
    Relation.EqvGen (fun a b : Face K => T.Adj a b ∧ x ∈ a.val ∩ b.val) i j) ∧
  ∃ (U : Set Plane) (f : U → Space), Net K U f ∧ U = ⋃ i, p i '' i.val ∧
    ∀ i, ∀ x ∈ i.val, ∃ hx : p i x ∈ U, f ⟨p i x,hx⟩ = x

/-- A blooming moves the closed facets continuously and rigidly from the
solid to the planar placement, preserving hinges. Contacts only disappear.
Any two points touching at time t already touched at every earlier time s.
`f t i x` is the position at time t of point x on facet i. The isometry e
embeds the final planar net in space.
`Set.Icc 0 1 ×ˢ i.val` is the Cartesian product of the closed time interval
[0, 1] and face i. In `ContinuousOn`, `z.1` is time and `z.2` is the
material point, so continuity is joint in both. -/
def Blooms (T : SimpleGraph (Face K)) (p : Face K → Space → Plane) : Prop :=
  ∃ f : ℝ → Face K → Space → Space, ∃ e : Plane →ᵃⁱ[ℝ] Space,
    (∀ i, ContinuousOn (fun z : ℝ × Space => f z.1 i z.2) (Set.Icc 0 1 ×ˢ i.val)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ i.val, ∀ y ∈ i.val,
      dist (f t i x) (f t i y) = dist x y) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, T.Adj i j → ∀ x ∈ i.val ∩ j.val, f t i x = f t j x) ∧
    (∀ i, ∀ x ∈ i.val, f 0 i x = x ∧ f 1 i x = e (p i x)) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
      ∀ i j : Face K, ∀ x ∈ i.val, ∀ y ∈ j.val, f t i x = f t j y → f s i x = f s j y

/-- Theorem. Every solid prismatoid blooms, even with point or segment
caps. The rigid motion g places the solid in arbitrary spatial coordinates.
`Space ≃ᵃⁱ[ℝ] Space` denotes a bijective affine isometry of space. -/
theorem edge_unfolding (P : Prismatoid) (hh : 0 < P.h)
    (hi : P.HasPositiveVolume) (g : Space ≃ᵃⁱ[ℝ] Space) :
    ∃ (T : SimpleGraph (Face (g '' P.body))), ∃ p, Unfolding T p ∧ Blooms T p :=
  AbstractBridge.general

/-- A petal tree keeps every base edge and just one lid edge.
At most two lateral faces connect the base to the lid.
`∃! i, T.Adj i a` says exactly one face i is hinged to the lid a. -/
def Petals (T : SimpleGraph (Face K)) (B A : Set Space) : Prop :=
  ∃ b a : Face K, b.val = B ∧ a.val = A ∧
    (∀ i, T.Adj b i ↔ (affineSpan ℝ (B ∩ i.val)).finDim = 1) ∧ (∃! i, T.Adj i a) ∧
    ∃ i, T.Adj i a ∧ (T.Adj b i ∨ ∃ j, T.Adj b j ∧ T.Adj j i)

/-- A finite planar point set b spans a polygon if its convex hull has
positive area. `(b : Set Plane)` views the finite set as a set of points. -/
def SpansPolygon (b : Finset Plane) : Prop :=
  (interior (convexHull ℝ (b : Set Plane))).Nonempty

/-- Theorem. When both caps have positive area, there is a petal unfolding
with prescribed base `P.B` that blooms. The isometry g places the
prismatoid in space. -/
theorem prescribed_base (P : Prismatoid) (hh : 0 < P.h)
    (hb : SpansPolygon P.b) (ha : SpansPolygon P.a) (g : Space ≃ᵃⁱ[ℝ] Space) :
    let B := g '' P.B
    let A := g '' P.A
    let K := g '' P.body
    ∃ (T : SimpleGraph (Face K)), ∃ p, Unfolding T p ∧ Blooms T p ∧ Petals T B A :=
  AbstractBridge.prescribed

/-- The cuts C form a caterpillar on the vertices of prismatoid P.
Its spine is a simple path through all lid vertices. Each base vertex b
is a leaf joined to the lid vertex `tip b`.
`S.extremePoints ℝ` is the vertex set of a convex polytope S.
For `i : Fin n`, the indices `i.castSucc` and `i.succ` are i and i + 1
in `Fin (n+1)`. They select consecutive vertices of the path. -/
def Caterpillar (P : Prismatoid) (C : Set (Set Space)) : Prop :=
  let baseVertices := P.B.extremePoints ℝ
  let lidVertices := P.A.extremePoints ℝ
  Disjoint P.B P.A ∧ P.body.extremePoints ℝ = baseVertices ∪ lidVertices ∧
  ∃ n : ℕ, ∃ path : Fin (n+1) → Space, Function.Injective path ∧
    Set.range path = lidVertices ∧
    ∃ tip : Space → Space, (∀ b ∈ baseVertices, tip b ∈ lidVertices) ∧
    C = Set.range (fun i : Fin n => segment ℝ (path i.castSucc) (path i.succ)) ∪
      (fun b => segment ℝ b (tip b)) '' baseVertices

/-- A whole edge is a nontrivial segment exposed by a supporting plane.
`IsExposed ℝ K E` says that E is the set of maximizers of a linear
functional on K. -/
def Edge (K E : Set Space) : Prop :=
  IsExposed ℝ K E ∧ ∃ x y : Space, x ≠ y ∧ E = segment ℝ x y

/-- Cutting prismatoid P along the edges in C gives a net with one rigid
polygon per facet. Its boundary folds exactly onto the cuts. Each point
in the interior of a cut edge has at least two distinct boundary copies.
No interior point folds onto the same point as any other point of the net.
All base edges and exactly one lid edge remain intact.
`⋃₀ C` is the union of all the edges in C. `openSegment ℝ p q` omits
the endpoints of the segment from p to q. -/
def CutNet (P : Prismatoid) (C : Set (Set Space)) : Prop :=
  let K := P.body
  ∃ (U : Set Plane) (f : U → Space), Net K U f ∧
    (∀ x y : U, x.val ∈ interior U → f x = f y → x = y) ∧
    (∃ n : ℕ, ∃ piece : Fin n → Set Plane, ∃ G : Fin n → Plane →ᵃⁱ[ℝ] Space,
      (∀ i, Polygon (piece i)) ∧
      Pairwise (fun i j => Disjoint (interior (piece i)) (interior (piece j))) ∧
      (⋃ i, piece i) = U ∧
      (∀ i (x : piece i), ∃ hx : x.val ∈ U, f ⟨x.val,hx⟩ = G i x.val) ∧
      (∀ i, Facet K (G i '' piece i)) ∧ (∀ S, Facet K S → ∃! i, G i '' piece i = S)) ∧
    (∀ E ∈ C, Edge K E) ∧ f '' {x : U | x.val ∈ frontier U} = ⋃₀ C ∧
    (∀ E ∈ C, ∃ p q : Space, p ≠ q ∧ E = segment ℝ p q ∧
      ∀ z ∈ openSegment ℝ p q, ∃ x y : U, x ≠ y ∧ x.val ∈ frontier U ∧
        y.val ∈ frontier U ∧ f x = z ∧ f y = z) ∧
    (∀ E ∈ C, ¬ E ⊆ P.B) ∧ (∃! E, Edge K E ∧ E ⊆ P.A ∧ E ∉ C)

/-- Multiply the vertical coordinate of a spatial point x by the factor h. -/
def stretch (h : ℝ) (x : Space) : Space := !₂[x 0, x 1, h * x 2]

/-- Theorem. Every solid prismatoid has a single tree of retained hinges
that unfolds it at every positive height, even for point or segment caps.
`{ P with h := h }` copies P with only its height changed. `≃` denotes a bijection.
Here e sends each facet to its vertical stretch. In `T.comap e.symm`, two
new facets are adjacent exactly when their preimages are adjacent in T. -/
theorem all_heights (P : Prismatoid) (hp : 0 < P.h)
    (hi : P.HasPositiveVolume) :
    ∃ T : SimpleGraph (Face P.body), T.IsTree ∧ ∀ h : ℝ, 0 < h →
      let Q := { P with h := h }
      ∃ e : Face P.body ≃ Face Q.body,
        (∀ i, (e i).val = stretch (h / P.h) '' i.val) ∧
        ∃ p, Unfolding (T.comap e.symm) p :=
  AbstractBridge.all_heights

/-- Theorem. When both caps have positive area, one caterpillar of cuts
on P works at every positive height h with prescribed base `P.B`.
Scale each cut vertically by `h / P.h`.
In `(fun E => stretch (h / P.h) '' E) '' C`, the inner image stretches
one edge point by point. The outer image applies this to every cut. -/
theorem caterpillar_all_heights (P : Prismatoid) (hp : 0 < P.h)
    (hb : SpansPolygon P.b) (ha : SpansPolygon P.a) :
    ∃ C : Set (Set Space), C.Finite ∧ ∀ h : ℝ, 0 < h →
      let Q := { P with h := h }
      let cuts := (fun E => stretch (h / P.h) '' E) '' C
      Caterpillar Q cuts ∧ CutNet Q cuts :=
  AbstractBridge.caterpillar_all_heights

end Prismatoid.Abstract
