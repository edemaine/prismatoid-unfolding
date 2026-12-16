import PrismatoidSpec
import Mathlib.LinearAlgebra.AffineSpace.Dimension
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
A second statement in arbitrary spatial coordinates. This file needs
only Mathlib and Spec.
Face labels are the actual planar sections of the body. The tree
is a SimpleGraph on those sections.
-/

noncomputable section

namespace Prismatoid.Spec

open Set

/-- K is the hull of two polygons on distinct parallel planes. -/
def IsPrismatoid (K B A : Set Space) : Prop :=
  K = convexHull ℝ (B ∪ A) ∧
  (∃ b : Finset Space, B = convexHull ℝ (b : Set Space)) ∧
  (∃ a : Finset Space, A = convexHull ℝ (a : Set Space)) ∧
  (affineSpan ℝ B).finDim = 2 ∧ (affineSpan ℝ A).finDim = 2 ∧
    ∃ (v : Space) (c d : ℝ), v ≠ 0 ∧ c < d ∧
      (∀ x ∈ B, inner ℝ v x = c) ∧ (∀ x ∈ A, inner ℝ v x = d)

/-- A three-dimensional convex polytope whose vertices all lie in the
union of two distinct parallel planes. A level may contain just one
or two vertices. -/
def OnTwoPlanes (K : Set Space) : Prop :=
  (interior K).Nonempty ∧
  (∃ T : Finset Space, K = convexHull ℝ (T : Set Space)) ∧
    ∃ (v : Space) (c d : ℝ), v ≠ 0 ∧ c < d ∧
      ∀ p ∈ K.extremePoints ℝ, inner ℝ v p = c ∨ inner ℝ v p = d

/-- A two-dimensional exposed face of the solid. -/
def SupportingFace (K S : Set Space) : Prop :=
  IsExposed ℝ K S ∧ (affineSpan ℝ S).finDim = 2

abbrev Faces (K : Set Space) := {S : Set Space // SupportingFace K S}

/-- In the dual graph an edge keeps one original polyhedron edge intact. -/
structure EdgeUnfolding (K : Set Space) where
  place : Faces K → Space → Plane
  hinges : SimpleGraph (Faces K)
  tree : hinges.IsTree
  original_edges : ∀ i j, hinges.Adj i j → (affineSpan ℝ (i.val ∩ j.val)).finDim = 1
  rigid : ∀ i, ∀ p ∈ i.val, ∀ q ∈ i.val, dist (place i p) (place i q) = dist p q
  joined : ∀ i j, hinges.Adj i j → ∀ p ∈ i.val ∩ j.val, place i p = place j p
  nonoverlap : ∀ i j, i ≠ j →
    Disjoint (interior (place i '' i.val)) (interior (place j '' j.val))

/-- Every edge of B stays intact and A has a single hinge. The path
between B and A uses at most two other faces. -/
def EdgeUnfolding.PetalChoice {K : Set Space} (D : EdgeUnfolding K) (B A : Set Space) : Prop :=
  ∃ b a : Faces K, b.val = B ∧ a.val = A ∧
    (∀ i, D.hinges.Adj b i ↔ (affineSpan ℝ (B ∩ i.val)).finDim = 1) ∧
    (∃! i, D.hinges.Adj i a) ∧
    (∃ i, D.hinges.Adj i a ∧ (D.hinges.Adj b i ∨ ∃ j, D.hinges.Adj b j ∧ D.hinges.Adj j i))

/-- Two closed face copies meet exactly at points identified along
chains of uncut edges. Each edge of the chain must contain the point. -/
def EdgeUnfolding.NoExtraContacts {K : Set Space} (D : EdgeUnfolding K) : Prop :=
  ∀ i j : Faces K, ∀ p ∈ i.val, ∀ q ∈ j.val,
    D.place i p = D.place j q ↔ p = q ∧
      Relation.EqvGen (fun a b : Faces K => D.hinges.Adj a b ∧ p ∈ a.val ∩ b.val) i j

/-- The same face placements give a closed disk folding back onto
the entire boundary, with one rigid polygon per facet. -/
def EdgeUnfolding.Folds {K : Set Space} (D : EdgeUnfolding K) : Prop :=
  ∃ (U : Set Plane) (f : U → Space), IsNetOf (frontier K) U f ∧
    IsPathConnected (interior U) ∧ Finite (Faces K) ∧ U = ⋃ i, D.place i '' i.val ∧
    (∀ i, ∀ x ∈ i.val, ∃ hx : D.place i x ∈ U, f ⟨D.place i x,hx⟩ = x) ∧
    ∀ i, Polygon (D.place i '' i.val) ∧
      ∃ g : Plane →ᵃⁱ[ℝ] Space, ∀ x : ↥(D.place i '' i.val),
        ∃ hx : x.val ∈ U, f ⟨x.val,hx⟩ = g x.val

theorem IsPrismatoid.swap {K B A : Set Space} (hp : IsPrismatoid K B A) :
    IsPrismatoid K A B := by
  obtain ⟨hK,hB,hA,db,da,v,c,d,hn,hl,hc,hd⟩ := hp
  refine ⟨by rwa [union_comm],hA,hB,da,db,-v,-d,-c,neg_ne_zero.mpr hn,neg_lt_neg hl,?_,?_⟩
  · intro x hx
    rw [inner_neg_left,hd _ hx]
  · intro x hx
    rw [inner_neg_left,hc _ hx]

end Prismatoid.Spec

