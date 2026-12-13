import PrismatoidTwoRibs
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
A prismatoid has at most as many ribs as lateral facets.
An injection in the other direction therefore accounts for every rib.
-/

noncomputable section

namespace Prismatoid.PetalSurface

open Set Real Solid Petals Events Native Polygon

variable {I : Type*} (P : PetalSurface I)

theorem finiteL : P.L.Finite :=
  P.net.tree.finite.subset fun _ h => h.1

def laterals : Finset I := P.finiteL.toFinset

theorem mem_laterals {i : I} : i ∈ P.laterals ↔ i ∈ P.L :=
  Set.Finite.mem_toFinset _

theorem rib_count (s : Finset (Set Space)) (hs : ∀ E ∈ s, P.Rib E) :
    s.card ≤ P.laterals.card := by
  classical
  have h : s.card * 2 ≤ P.laterals.card * 2 := by
    apply Finset.card_mul_le_card_mul (fun E i => E ⊆ P.V i)
    · intro E hE
      obtain ⟨i,hi,j,hj,hn,rfl⟩ := P.rib_pair (hs E hE)
      exact Finset.one_lt_card.mpr ⟨i,(Finset.mem_bipartiteAbove _).mpr
        ⟨P.mem_laterals.mpr hi,inter_subset_left⟩,j,(Finset.mem_bipartiteAbove _).mpr
        ⟨P.mem_laterals.mpr hj,inter_subset_right⟩,hn⟩
    · intro i hi
      obtain ⟨S,T,ht⟩ := P.only_two (P.mem_laterals.mp hi)
      apply le_trans (b := ({S,T} : Finset (Set Space)).card) (Finset.card_le_card ?_)
      · rcases Finset.card_pair_eq_one_or_two (a := S) (b := T) with e | e <;> omega
      intro E hE
      obtain ⟨h₁,h₂⟩ := (Finset.mem_bipartiteBelow _).mp hE
      simpa only [Finset.mem_insert,Finset.mem_singleton] using ht E (hs E h₁) h₂
  omega

theorem all_ribs (Q : I → Set Space) (hq : ∀ i ∈ P.L, P.Rib (Q i))
    (hinj : Set.InjOn Q P.L) {E : Set Space} (he : P.Rib E) :
    ∃ i ∈ P.L, Q i = E := by
  classical
  have hq' : Set.InjOn Q ↑P.laterals :=
    fun _ hi _ hj => hinj (P.mem_laterals.mp hi) (P.mem_laterals.mp hj)
  have hc := P.rib_count (insert E (P.laterals.image Q)) (by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hD
    exact hq i (P.mem_laterals.mp hi))
  by_cases h : E ∈ P.laterals.image Q
  · obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp h
    exact ⟨i,P.mem_laterals.mp hi,hi'⟩
  · rw [Finset.card_insert_of_notMem h,Finset.card_image_of_injOn hq'] at hc
    omega

end Prismatoid.PetalSurface

