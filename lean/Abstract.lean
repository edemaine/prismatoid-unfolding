import AbstractBridge

/-!
# Edge unfolding of convex prismatoids

This file proves continuous edge unfolding, the prescribed-base version,
and a single choice of cuts for all positive heights. It defines the solid,
the planar net, its motion, and the cuts in Euclidean coordinates.
To judge whether these results say what you intend, read just the definitions
and theorem statements here. Lean checks their proofs through AbstractBridge
and the rest of the development.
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

/-- The base B of a prismatoid is the polygon spanned by b at height 0.
`(P.b : Set Plane)` views the finite set as a set of planar points.
`convexHull ℝ` takes the convex hull over the reals, and `f '' S` is
the image of S under f. Write `P.B` for `Prismatoid.B P`. -/
def Prismatoid.B (P : Prismatoid) : Set Space :=
  lift 0 '' convexHull ℝ (P.b : Set Plane)

/-- The lid A of a prismatoid is the polygon spanned by a at height h. -/
def Prismatoid.A (P : Prismatoid) : Set Space :=
  lift P.h '' convexHull ℝ (P.a : Set Plane)

/-- The convex hull of B and A can be formed directly from their generators. -/
def Prismatoid.body (P : Prismatoid) : Set Space :=
  convexHull ℝ (lift 0 '' (P.b : Set Plane) ∪ lift P.h '' (P.a : Set Plane))

/-- A prismatoid has positive volume exactly when its convex body has
nonempty interior in 3D space. `S.Nonempty` means that S contains a point. -/
def Prismatoid.HasPositiveVolume (P : Prismatoid) : Prop :=
  (interior P.body).Nonempty

/-- The dimension of S is the dimension of its affine span.
`.direction` gives the parallel vector space and `Module.finrank ℝ`
gives its dimension over the reals. -/
def dim (S : Set Space) := Module.finrank ℝ (affineSpan ℝ S).direction

/-- A facet is the entire two-dimensional section by a supporting plane.
`inner ℝ v x` is the dot product of the outward normal v with x. -/
def Facet (K S : Set Space) : Prop :=
  dim S = 2 ∧ ∃ (v : Space) (c : ℝ), v ≠ 0 ∧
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

/-- A net is a closed disk with polygonal boundary. Its continuous fold
covers the surface, is injective on the interior, and acts by an affine
isometry on each polygon in a finite subdivision.
`Nonempty (U ≃ₜ Metric.closedBall (0 : Plane) 1)` says U is homeomorphic
to the closed unit disk. `frontier` means boundary, `Set.range f` is the
image of f, and `Set.InjOn f` restricts injectivity to the indicated set.
`Pairwise` tests distinct indices and `⋃ i, P i` unions all the pieces.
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

/-- An edge unfolding keeps a tree T of original hinges. The planar maps p
place the whole facets rigidly, agree on each hinge, and form a net folding
back face by face. Even boundary contacts must follow a chain of retained
hinges all containing the same point.
`T.Adj i j` means faces i and j share a retained hinge. `T.IsTree` says
the graph on all facets is connected and acyclic. `Relation.EqvGen`
takes the equivalence closure, allowing a chain of zero or more hinges
through x. -/
def Unfolding (T : SimpleGraph (Face K)) (p : Face K → Space → Plane) : Prop :=
  T.IsTree ∧
  (∀ i j, T.Adj i j → dim (i.val ∩ j.val) = 1) ∧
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
    (∀ i, T.Adj b i ↔ dim (B ∩ i.val) = 1) ∧ (∃! i, T.Adj i a) ∧
    ∃ i, T.Adj i a ∧ (T.Adj b i ∨ ∃ j, T.Adj b j ∧ T.Adj j i)

/-- A point set spans a polygon exactly when its convex hull has positive area. -/
def SpansPolygon (b : Finset Plane) : Prop :=
  (interior (convexHull ℝ (b : Set Plane))).Nonempty

/-- Theorem. Either polygonal cap may be prescribed as the base. -/
theorem prescribed_base (P : Prismatoid) (hh : 0 < P.h)
    (hb : SpansPolygon P.b) (ha : SpansPolygon P.a) (g : Space ≃ᵃⁱ[ℝ] Space) :
    let B := g '' P.B
    let A := g '' P.A
    let K := g '' P.body
    ∃ (T : SimpleGraph (Face K)), ∃ p, Unfolding T p ∧ Blooms T p ∧ Petals T B A :=
  AbstractBridge.prescribed

/-- A caterpillar cut tree follows a simple path through all lid vertices.
Each base vertex is a leaf attached to a lid vertex. The two sets of
vertices together exhaust the solid's vertices.
`K.extremePoints ℝ` is the vertex set of K. For `i : Fin n`, the indices
`i.castSucc` and `i.succ` are i and i + 1 in `Fin (n+1)`. They select the
endpoints of the ith closed segment of the path. -/
def Caterpillar (K B A : Set Space) (C : Set (Set Space)) : Prop :=
  Disjoint B A ∧ K.extremePoints ℝ = B.extremePoints ℝ ∪ A.extremePoints ℝ ∧
  ∃ n : ℕ, ∃ path : Fin (n+1) → Space, Function.Injective path ∧
    Set.range path = A.extremePoints ℝ ∧
    ∃ tip : Space → Space, (∀ b ∈ B.extremePoints ℝ, tip b ∈ A.extremePoints ℝ) ∧
    C = Set.range (fun i : Fin n => segment ℝ (path i.castSucc) (path i.succ)) ∪
      (fun b => segment ℝ b (tip b)) '' B.extremePoints ℝ

/-- A whole edge is a nontrivial segment exposed by a supporting plane.
`IsExposed ℝ K E` says that E is the set of maximizers of a linear
functional on K. -/
def Edge (K E : Set Space) : Prop :=
  IsExposed ℝ K E ∧ ∃ x y : Space, x ≠ y ∧ E = segment ℝ x y

/-- Cutting C gives a net with one rigid polygon per facet. Its perimeter
folds exactly onto the cuts, with two distinct copies along each open cut.
No interior point folds onto the same point as any other point of the net.
All base edges and exactly one lid edge remain intact.
`⋃₀ C` is the union of all the edges in C. `openSegment ℝ p q` omits
the endpoints of the segment from p to q. -/
def CutNet (K B A : Set Space) (C : Set (Set Space)) : Prop :=
  ∃ (U : Set Plane) (f : U → Space), Net K U f ∧
    (∀ x y : U, x.val ∈ interior U → f x = f y → x = y) ∧
    (∃ n : ℕ, ∃ P : Fin n → Set Plane, ∃ G : Fin n → Plane →ᵃⁱ[ℝ] Space,
      (∀ i, Polygon (P i)) ∧
      Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
      (⋃ i, P i) = U ∧
      (∀ i (x : P i), ∃ hx : x.val ∈ U, f ⟨x.val,hx⟩ = G i x.val) ∧
      (∀ i, Facet K (G i '' P i)) ∧ (∀ S, Facet K S → ∃! i, G i '' P i = S)) ∧
    (∀ E ∈ C, Edge K E) ∧ f '' {x : U | x.val ∈ frontier U} = ⋃₀ C ∧
    (∀ E ∈ C, ∃ p q : Space, p ≠ q ∧ E = segment ℝ p q ∧
      ∀ z ∈ openSegment ℝ p q, ∃ x y : U, x ≠ y ∧ x.val ∈ frontier U ∧
        y.val ∈ frontier U ∧ f x = z ∧ f y = z) ∧
    (∀ E ∈ C, ¬ E ⊆ B) ∧ (∃! E, Edge K E ∧ E ⊆ A ∧ E ∉ C)

/-- Scale the vertical coordinate by h. -/
def stretch (h : ℝ) (x : Space) : Space := !₂[x 0, x 1, h * x 2]

/-- Theorem. Every solid prismatoid has a single tree of retained hinges
that unfolds it at every positive height, even for point or segment caps.
`{ P with h := h }` copies P with only its height changed. The bijection
`e` sends each facet to its vertical stretch. In `T.comap e.symm`, two
new facets are adjacent exactly when their preimages are adjacent in T. -/
theorem all_heights (P : Prismatoid) (hp : 0 < P.h)
    (hi : P.HasPositiveVolume) :
    ∃ T : SimpleGraph (Face P.body), T.IsTree ∧ ∀ h : ℝ, 0 < h →
      let Q := { P with h := h }
      ∃ e : Face P.body ≃ Face Q.body,
        (∀ i, (e i).val = stretch (h / P.h) '' i.val) ∧
        ∃ p, Unfolding (T.comap e.symm) p :=
  AbstractBridge.all_heights

/-- Theorem. One finite set of cuts on P works at every positive height h
after scaling vertically by h / P.h, with B as the prescribed base.
In `(fun E => stretch (h / P.h) '' E) '' C`, the inner image stretches
one edge point by point. The outer image applies this to every cut. -/
theorem caterpillar_all_heights (P : Prismatoid) (hp : 0 < P.h)
    (hb : SpansPolygon P.b) (ha : SpansPolygon P.a) :
    ∃ C : Set (Set Space), C.Finite ∧ ∀ h : ℝ, 0 < h →
      let Q := { P with h := h }
      let cuts := (fun E => stretch (h / P.h) '' E) '' C
      Caterpillar Q.body Q.B Q.A cuts ∧ CutNet Q.body Q.B Q.A cuts :=
  AbstractBridge.caterpillar_all_heights

end Prismatoid.Abstract
