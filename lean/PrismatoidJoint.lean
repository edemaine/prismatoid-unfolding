import PrismatoidInterior

/-!
A shared point that remains inside the net has to belong to a
retained edge. In particular no interior point is duplicated when
the net is folded back to the surface.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

include M


theorem inside_joint (hi : valid i) (hj : valid j) (hne : i ≠ j) (hp : p ∈ V i ∩ V j)
    (hx : F i p ∈ interior (region V F {i | valid i})) :
    (R i j ∨ R j i) ∧ ∃ a b, a ≠ b ∧ V i ∩ V j = segment ℝ a b ∧ p ∈ openSegment ℝ a b := by
  rcases M.interior_iff.mp hx with ⟨k,hk,hx⟩ | ⟨l,k,h,a,b,hn,he,z,hz,heq⟩
  · obtain ⟨z,hz,heq⟩ := interior_subset hx
    have e := ((M.embedded.exact_contact hk hi hz hp.1).mp heq).1
    subst z
    rw [← heq] at hx
    exact (hne ((M.one hk hi hz hp.1 hx).symm.trans (M.one hk hj hz hp.2 hx))).elim
  · obtain ⟨hl,hk⟩ := M.tree.endpoints h
    have hne' := M.tree.distinct h
    have ha : a ∈ V k ∩ V l := he.symm ▸ left_mem_segment ℝ _ _
    have hb : b ∈ V k ∩ V l := he.symm ▸ right_mem_segment ℝ _ _
    have hz' : z ∈ V k ∩ V l := he.symm ▸ openSegment_subset_segment ℝ a b hz
    have e := ((M.embedded.exact_contact hk hi hz'.1 hp.1).mp heq).1
    subst z
    rcases M.edge_pair hk hl hi hne' hn ha hb hz hp.1 with rfl | rfl <;>
      rcases M.edge_pair hk hl hj hne' hn ha hb hz hp.2 with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨Or.inr h,a,b,hn,he,hz⟩
    · exact ⟨Or.inl h,a,b,hn,(inter_comm _ _).trans he,hz⟩
    · exact (hne rfl).elim

theorem agree (hi : valid i) (hj : valid j) (hp : p ∈ V i ∩ V j)
    (hx : F i p ∈ interior (region V F {i | valid i})) : F i p = F j p := by
  by_cases e : i = j
  · rw [e]
  rcases (M.inside_joint hi hj e hp hx).1 with h | h
  · exact ((M.embedded.uncut h).2 ⟨hp.2,hp.1⟩).symm
  · exact (M.embedded.uncut h).2 hp

theorem cut_copy (hi : valid i) (hj : valid j) (hne : i ≠ j)
    (h₁ : ¬R i j) (h₂ : ¬R j i) :
    F i '' (V i ∩ V j) ⊆ frontier (region V F {i | valid i}) := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨subset_closure (part hi (mem_image_of_mem _ hp.1)),
    fun h => (M.inside_joint hi hj hne hp h).1.elim h₁ h₂⟩

theorem cut_separated (hi : valid i) (hj : valid j) (hne : i ≠ j)
    (h₁ : ¬R i j) (h₂ : ¬R j i) (hn : p ≠ q) (he : V i ∩ V j = segment ℝ p q)
    (hz : z ∈ openSegment ℝ p q) : F i z ≠ F j z := by
  have hp : p ∈ V i ∩ V j := he.symm ▸ left_mem_segment ℝ _ _
  have hq : q ∈ V i ∩ V j := he.symm ▸ right_mem_segment ℝ _ _
  have hz' : z ∈ V i ∩ V j := he.symm ▸ openSegment_subset_segment ℝ p q hz
  intro e
  have h := ((M.embedded.exact_contact hi hj hz'.1 hz'.2).mp e).2
  obtain ⟨k,ha,hb⟩ := M.tree.common h
  rcases ha.cases_head with rfl | ⟨l,hl,_⟩
  · rcases hb.cases_head with e | ⟨l,hl,_⟩
    · exact hne e.symm
    rcases M.edge_pair hi hj (M.tree.endpoints hl.1).1 hne hn hp hq hz hl.2.2 with rfl | rfl
    · exact h₁ hl.1
    · exact M.tree.distinct hl.1 rfl
  · rcases M.edge_pair hi hj (M.tree.endpoints hl.1).1 hne hn hp hq hz hl.2.2 with rfl | rfl
    · exact M.tree.distinct hl.1 rfl
    · exact h₂ hl.1

theorem piece_frontier (hi : valid i) (hp : p ∈ V i) (hf : F i p ∈ frontier (placed V F i)) :
    ∃ j, valid j ∧ i ≠ j ∧ p ∈ V j := by
  by_contra! h
  let : Finite (Subtype valid) := M.tree.finite
  let L (j : Subtype valid) (x : Point) := (M.panel j.property).g ((M.panel hi).back x)
  let O (j : Subtype valid) := {x | i = j.val ∨ 0 < L j x}
  have ho : IsOpen (⋂ j, O j) := by
    apply isOpen_iInter_of_finite
    intro j
    have hc : Continuous (L j) :=
      (M.panel j.property).side.aff.continuous_real.comp (M.panel hi).back_aff.map.continuous_of_finiteDimensional
    by_cases e : i = j.val
    · simp [O,e]
    · simp only [O,e,false_or]
      exact isOpen_lt continuous_const hc
  have hsub : (⋂ j, O j) ⊆ placed V F i := by
    rw [M.halfplanes hi]
    intro x hx j
    rcases mem_iInter.mp hx j with e | he
    · obtain ⟨j,hj⟩ := j
      change i = j at e
      subst j
      exact (M.panel hi).level x |>.ge
    · exact le_of_lt he
  apply hf.2
  apply interior_maximal hsub ho
  apply mem_iInter.mpr
  intro j
  by_cases e : i = j.val
  · exact Or.inl e
  right
  unfold L
  rw [(M.panel hi).back_on hp]
  have hK := M.subset hi hp
  exact ((M.panel j.property).side.nn hK).lt_of_ne fun hz =>
    h j j.property e ((M.panel j.property).side.zero.mpr ⟨hK,hz.symm⟩)

end Prismatoid.Solid.Layout

