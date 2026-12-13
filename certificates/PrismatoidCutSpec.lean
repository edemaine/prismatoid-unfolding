import PrismatoidSpec

/-!
Additional public specification of the cut tree. Everything is
stated in terms of actual 3D vertices and segments.
-/

noncomputable section

namespace Prismatoid.Spec

open Set

/-- The cuts form a spanning caterpillar. The spine goes once through
all the vertices of the lid, with a leaf for each base vertex. -/
structure Caterpillar (K B A : Set Space) (C : Set (Set Space)) : Prop where
  separate : Disjoint B A
  vertices : K.extremePoints ℝ = B.extremePoints ℝ ∪ A.extremePoints ℝ
  cuts : ∃ n : ℕ, ∃ path : Fin (n+1) → Space, Function.Injective path ∧
    range path = A.extremePoints ℝ ∧
    ∃ f : Space → Space, (∀ b ∈ B.extremePoints ℝ, f b ∈ A.extremePoints ℝ) ∧
    C = range (fun i : Fin n => segment ℝ (path i.castSucc) (path i.succ)) ∪
      (fun b => segment ℝ b (f b)) '' B.extremePoints ℝ

def UniformCaterpillar (b a : Finset Plane) : Prop :=
  ∃ C : Set (Set Space), C.Finite ∧
    ∀ h : ℝ, 0 < h →
      let D := (fun E => stretch h '' E) '' C
      Caterpillar (prism b a h) (cap b 0) (cap a h) D ∧
        ∃ U : Set Plane, ∃ fold : U → Space,
          Petal (prism b a h) (cap b 0) (cap a h) D U fold

theorem UniformCaterpillar.petal {b a : Finset Plane} (hc : UniformCaterpillar b a) :
    UniformPetal b a := by
  obtain ⟨C,hf,h⟩ := hc
  exact ⟨C,hf,fun t ht => (h t ht).2⟩

end Prismatoid.Spec

