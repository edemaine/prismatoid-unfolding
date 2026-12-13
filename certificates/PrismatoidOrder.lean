import PrismatoidVertexList
import Mathlib.Data.Finset.Sort

/-!
Cutting the polygon boundary at one chosen edge gives a simple path
through every vertex. Use the outgoing normal of the chosen edge as
the seam, so that this edge comes last.
-/

noncomputable section

namespace Prismatoid.Footprint

open Set Real Solid Petals Events Native Polygon Circular

variable {A : Set Point} (P : Footprint A) {u : ℝ}

theorem normal_order (hu : u ∈ P.edges) :
    ∃ n : ℕ, ∃ f : Fin (n+1) → ℝ,
      Function.Injective f ∧ range f = (P.edges : Set ℝ) ∧ f (Fin.last n) = u ∧
      ∀ i : Fin n, P.rightV (f i.castSucc) = P.leftV (f i.succ) := by
  classical
  let T := P.edges.image (wrap u)
  have hu' := Ioc_subset_Icc_self (P.edge_range hu)
  have ht : wrap u u ∈ T := Finset.mem_image_of_mem _ hu
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_pos.mpr (show T.Nonempty from ⟨_,ht⟩)).ne'
  let g : Fin (n+1) ≃o T := T.orderIsoOfFin hn
  have h (i) := Finset.mem_image.mp (show (g i).val ∈ P.edges.image (wrap u) from (g i).property)
  choose f hf hw using h
  have hinj : Function.Injective f := by
    intro i j e
    apply g.injective
    exact Subtype.ext ((hw i).symm.trans ((congrArg (wrap u) e).trans (hw j)))
  have hall : range f = (P.edges : Set ℝ) := by
    ext x
    refine ⟨?_,fun hx => ?_⟩
    · rintro ⟨i,rfl⟩
      exact hf i
    obtain ⟨i,hi⟩ := g.surjective ⟨wrap u x,Finset.mem_image_of_mem _ hx⟩
    exact ⟨i,wrap_inj hu' (P.edge_range (hf i)) (P.edge_range hx)
      ((hw i).trans (congrArg Subtype.val hi))⟩
  refine ⟨n,f,hinj,hall,?_,?_⟩
  · obtain ⟨k,hk⟩ := show u ∈ range f by rw [hall]; exact hu
    have e : Fin.last n ≤ k := by
      apply g.le_iff_le.mp
      change (g (Fin.last n)).val ≤ (g k).val
      rw [← hw,← hw,hk,wrap_root]
      exact (wrap_range hu' (P.edge_range (hf _))).2
    rw [e.antisymm (Fin.le_last _),hk]
  · intro i
    have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ_iff.mpr le_rfl
    have h₁ := P.edge_range (hf i.castSucc)
    have h₂ := P.edge_range (hf i.succ)
    apply P.circular_end h₁ h₂ (mt (@hinj _ _) hi.ne)
    apply (wrap_clear hu' (fun _ => P.edge_range) h₁ h₂).mp
    rw [hw,hw]
    intro z hz hmid
    have ho : (g i.castSucc).val < (g i.succ).val := g.strictMono hi
    have hz' : (g i.castSucc).val < z ∧ z < (g i.succ).val := by
      rcases hmid with h | h | h
      · exact h
      · exact (ho.not_gt h.2).elim
      · exact (ho.not_gt h.1).elim
    obtain ⟨k,hk⟩ := g.surjective ⟨z,hz⟩
    have h₃ : i.castSucc < k := g.lt_iff_lt.mp (by rw [hk]; exact hz'.1)
    have h₄ : k < i.succ := g.lt_iff_lt.mp (by rw [hk]; exact hz'.2)
    exact (Fin.succ_le_or_le_castSucc k i).elim h₄.not_ge h₃.not_ge

end Prismatoid.Footprint

