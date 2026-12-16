import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Topology.Connected.PathConnected

/-!
# Edge unfolding of a prismatoid

The public statement uses Mathlib alone. Read this file independently
of the construction. The coordinate spaces use Euclidean distance.
The definitions Polygon and IsNetOf agree with the corresponding
predicates in Unfoldings.SourceAbstract.
-/

noncomputable section

namespace Prismatoid.Spec

open Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A bounded, full-dimensional intersection of finitely many closed halfplanes. -/
def Polygon (s : Set Plane) : Prop :=
  IsCompact s ∧ (interior s).Nonempty ∧
    ∃ n : ℕ, ∃ L : Fin n → Plane →ᵃ[ℝ] ℝ, s = {x | ∀ i, 0 ≤ L i x}

/-- A planar disk folding continuously onto a spatial surface, injectively
on the interior, by a finite polygonal decomposition into rigid pieces. -/
def IsNetOf (surface : Set Space) (U : Set Plane) (fold : U → Space) : Prop :=
  Nonempty (U ≃ₜ Metric.closedBall (0 : Plane) 1) ∧
  Continuous fold ∧ Set.range fold = surface ∧
  Set.InjOn fold {z : U | z.val ∈ interior U} ∧
  (∃ n : ℕ, ∃ P : Fin n → Set Plane,
    (∀ i, Polygon (P i)) ∧
    Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
    (⋃ i, P i) = U ∧
    ∃ G : Fin n → Plane →ᵃⁱ[ℝ] Space,
      ∀ i (x : P i), ∃ hx : x.val ∈ U, fold ⟨x.val, hx⟩ = G i x.val) ∧
  ∃ n : ℕ, ∃ a b : Fin n → Plane, frontier U = ⋃ i, segment ℝ (a i) (b i)

/-- In a full-dimensional compact polytope in three-space these are
the proper exposed faces of dimension two. -/
def Facet (K S : Set Space) : Prop :=
  IsExposed ℝ K S ∧ S ≠ K ∧ ¬∃ p q : Space, S ⊆ segment ℝ p q

def Edge (K E : Set Space) : Prop :=
  IsExposed ℝ K E ∧ ∃ p q : Space, p ≠ q ∧ E = segment ℝ p q

/-- The pieces of the net are exactly the full, original facets,
one copy of each. -/
def WholeFacets (K : Set Space) (U : Set Plane) (fold : U → Space) : Prop :=
  ∃ n : ℕ, ∃ P : Fin n → Set Plane, ∃ G : Fin n → Plane →ᵃⁱ[ℝ] Space,
    (∀ i, Polygon (P i)) ∧
    Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
    (⋃ i, P i) = U ∧
    (∀ i (x : P i), ∃ hx : x.val ∈ U, fold ⟨x.val, hx⟩ = G i x.val) ∧
    (∀ i, Facet K (G i '' P i)) ∧
    (∀ S, Facet K S → ∃! i, G i '' P i = S)

/-- The cuts are entire exposed edges. Both copies of each open
cut edge lie on the net boundary. -/
structure Petal (K B A : Set Space) (cuts : Set (Set Space))
    (U : Set Plane) (fold : U → Space) : Prop where
  net : IsNetOf (frontier K) U fold
  connected : IsPathConnected (interior U)
  unique : ∀ x y : U, x.val ∈ interior U → fold x = fold y → x = y
  pieces : WholeFacets K U fold
  edges : ∀ E ∈ cuts, Edge K E
  boundary : fold '' {x : U | x.val ∈ frontier U} = ⋃₀ cuts
  split : ∀ E ∈ cuts, ∃ p q : Space, p ≠ q ∧ E = segment ℝ p q ∧
    ∀ z ∈ openSegment ℝ p q, ∃ x y : U, x ≠ y ∧ x.val ∈ frontier U ∧
      y.val ∈ frontier U ∧ fold x = z ∧ fold y = z
  base : ∀ E ∈ cuts, ¬ E ⊆ B
  lid : ∃! E, Edge K E ∧ E ⊆ A ∧ E ∉ cuts

def level (h : ℝ) (p : Plane) : Space := !₂[p 0, p 1, h]
def stretch (h : ℝ) (p : Space) : Space := !₂[p 0, p 1, h * p 2]

/-- The prismatoid is just the convex hull of the two finite point
sets, lifted to the two specified heights. -/
def prism (b a : Finset Plane) (h : ℝ) : Set Space :=
  convexHull ℝ (level 0 '' (b : Set Plane) ∪ level h '' (a : Set Plane))

def cap (b : Finset Plane) (h : ℝ) : Set Space :=
  level h '' convexHull ℝ (b : Set Plane)

/-- One finite set of physical cuts at unit height. At every positive
height the vertically stretched cuts give an edge unfolding, keeping
the whole boundary of the prescribed base and just one lid edge. -/
def UniformPetal (b a : Finset Plane) : Prop :=
  ∃ C : Set (Set Space), C.Finite ∧
    ∀ h : ℝ, 0 < h → ∃ U : Set Plane, ∃ fold : U → Space,
      Petal (prism b a h) (cap b 0) (cap a h) ((fun E => stretch h '' E) '' C) U fold

/-- The ordinary edge-net conclusion follows by forgetting the heights
other than the requested one and the extra petal conditions. -/
theorem UniformPetal.net {b a : Finset Plane} (hp : UniformPetal b a) {h : ℝ} (hh : 0 < h) :
    ∃ U : Set Plane, ∃ fold : U → Space, IsNetOf (frontier (prism b a h)) U fold := by
  obtain ⟨_,_,hC⟩ := hp
  obtain ⟨U,fold,hu⟩ := hC h hh
  exact ⟨U,fold,hu.net⟩

end Prismatoid.Spec

