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

/-- The plane and space carry their usual Euclidean distances. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A prismatoid is a solid convex polytope with all vertices on two
parallel planes. Either level may consist of a point or a segment. -/
def OnTwoPlanes (K : Set Space) : Prop :=
  (interior K).Nonempty ∧
  (∃ V : Finset Space, K = convexHull ℝ (V : Set Space)) ∧
  ∃ (v : Space) (c d : ℝ), v ≠ 0 ∧ c < d ∧
    ∀ x ∈ K.extremePoints ℝ, inner ℝ v x = c ∨ inner ℝ v x = d

/-- A facet is the entire two-dimensional section by a supporting plane.
Dimension means the dimension of the affine span. -/
def dim (S : Set Space) := Module.finrank ℝ (affineSpan ℝ S).direction

def Facet (K S : Set Space) : Prop :=
  dim S = 2 ∧ ∃ (v : Space) (c : ℝ), v ≠ 0 ∧
    (∀ x ∈ K, inner ℝ v x ≤ c) ∧ S = {x ∈ K | inner ℝ v x = c}

abbrev Face (K : Set Space) := {S : Set Space // Facet K S}

/-- A convex polygon is a compact intersection of finitely many closed
halfplanes with nonempty interior. -/
def Polygon (P : Set Plane) : Prop :=
  IsCompact P ∧ (interior P).Nonempty ∧
    ∃ n : ℕ, ∃ L : Fin n → Plane →ᵃ[ℝ] ℝ, P = {x | ∀ i, 0 ≤ L i x}

/-- A net is a closed disk with polygonal boundary. Its continuous fold
covers the surface, is injective on the interior, and acts by an affine
isometry on each polygon in a finite subdivision. -/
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
hinges all containing the same point (the equivalence closure EqvGen). -/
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
Any two points touching at time t already touched at every earlier time s. -/
def Blooms (T : SimpleGraph (Face K)) (p : Face K → Space → Plane) : Prop :=
  ∃ f : ℝ → Face K → Space → Space, ∃ e : Plane →ᵃⁱ[ℝ] Space,
    (∀ i, ContinuousOn (fun z : ℝ × Space => f z.1 i z.2) (Set.Icc 0 1 ×ˢ i.val)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ i.val, ∀ y ∈ i.val,
      dist (f t i x) (f t i y) = dist x y) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, T.Adj i j → ∀ x ∈ i.val ∩ j.val, f t i x = f t j x) ∧
    (∀ i, ∀ x ∈ i.val, f 0 i x = x ∧ f 1 i x = e (p i x)) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
      ∀ i j : Face K, ∀ x ∈ i.val, ∀ y ∈ j.val, f t i x = f t j y → f s i x = f s j y

/-- Theorem. Every convex prismatoid has an edge unfolding that blooms. -/
theorem edge_unfolding (h : OnTwoPlanes K) :
    ∃ (T : SimpleGraph (Face K)), ∃ p, Unfolding T p ∧ Blooms T p :=
  AbstractBridge.general

/-- Polygonal caps B and A span K and lie on distinct parallel planes. -/
def Caps (K B A : Set Space) : Prop :=
  K = convexHull ℝ (B ∪ A) ∧
  (∃ b : Finset Space, B = convexHull ℝ (b : Set Space)) ∧
  (∃ a : Finset Space, A = convexHull ℝ (a : Set Space)) ∧
  dim B = 2 ∧ dim A = 2 ∧ ∃ (v : Space) (c d : ℝ), v ≠ 0 ∧ c < d ∧
    (∀ x ∈ B, inner ℝ v x = c) ∧ (∀ x ∈ A, inner ℝ v x = d)

/-- A petal tree keeps every base edge and just one lid edge.
At most two lateral faces connect the base to the lid. -/
def Petals (T : SimpleGraph (Face K)) (B A : Set Space) : Prop :=
  ∃ b a : Face K, b.val = B ∧ a.val = A ∧
    (∀ i, T.Adj b i ↔ dim (B ∩ i.val) = 1) ∧ (∃! i, T.Adj i a) ∧
    ∃ i, T.Adj i a ∧ (T.Adj b i ∨ ∃ j, T.Adj b j ∧ T.Adj j i)

/-- Theorem. Either polygonal cap may be prescribed as the base. -/
theorem prescribed_base {B A : Set Space} (h : Caps K B A) :
    ∃ (T : SimpleGraph (Face K)), ∃ p, Unfolding T p ∧ Blooms T p ∧ Petals T B A :=
  AbstractBridge.prescribed

/-- A caterpillar cut tree follows a simple path through all lid vertices.
Each base vertex is a leaf attached to a lid vertex. The two sets of
vertices together exhaust the solid's vertices. -/
def Caterpillar (K B A : Set Space) (C : Set (Set Space)) : Prop :=
  Disjoint B A ∧ K.extremePoints ℝ = B.extremePoints ℝ ∪ A.extremePoints ℝ ∧
  ∃ n : ℕ, ∃ path : Fin (n+1) → Space, Function.Injective path ∧
    Set.range path = A.extremePoints ℝ ∧
    ∃ tip : Space → Space, (∀ b ∈ B.extremePoints ℝ, tip b ∈ A.extremePoints ℝ) ∧
    C = Set.range (fun i : Fin n => segment ℝ (path i.castSucc) (path i.succ)) ∪
      (fun b => segment ℝ b (tip b)) '' B.extremePoints ℝ

/-- A whole edge is a nontrivial segment exposed by a supporting plane. -/
def Edge (K E : Set Space) : Prop :=
  IsExposed ℝ K E ∧ ∃ x y : Space, x ≠ y ∧ E = segment ℝ x y

/-- Cutting C gives a net with one rigid polygon per facet. Its perimeter
folds exactly onto the cuts, with two distinct copies along each open cut.
No interior point folds onto the same point as any other point of the net. All base
edges and exactly one lid edge remain intact. -/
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

/-- Lift a footprint to height h, or scale the vertical coordinate by h. -/
def lift (h : ℝ) (x : Plane) : Space := !₂[x 0, x 1, h]
def stretch (h : ℝ) (x : Space) : Space := !₂[x 0, x 1, h * x 2]

/-- Theorem. Given two polygonal footprints, one finite set of cuts at
unit height works for every positive height. Only the vertical coordinates
change. The lower footprint b is the prescribed base. -/
theorem all_heights (b a : Finset Plane)
    (hb : (interior (convexHull ℝ (b : Set Plane))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Plane))).Nonempty) :
    ∃ C : Set (Set Space), C.Finite ∧ ∀ h : ℝ, 0 < h →
      let B := lift 0 '' convexHull ℝ (b : Set Plane)
      let A := lift h '' convexHull ℝ (a : Set Plane)
      let body := convexHull ℝ (lift 0 '' (b : Set Plane) ∪ lift h '' (a : Set Plane))
      let cuts := (fun E => stretch h '' E) '' C
      Caterpillar body B A cuts ∧ CutNet body B A cuts :=
  AbstractBridge.all_heights

end Prismatoid.Abstract
