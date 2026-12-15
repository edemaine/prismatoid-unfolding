import PrismatoidTriple

/-!
Two distinct facets intersect in at most a segment. Their common
points can only map to the boundaries of the two developed pieces.
Only the relative interiors of actual two-face edges will become
interior points in a net.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {K S T : Set Space} {F G : Space → Point} {p q z : Space}

theorem SupportPlane.positive {g : Space → ℝ} (h : SupportPlane K S g)
    (hp : p ∈ interior K) : 0 < g p := by
  obtain ⟨q,_,hq⟩ := h.pos
  have hh : p ∈ K := interior_subset hp
  refine (h.nn hh).lt_of_ne fun e => ?_
  have he : p ∈ peak K (-g) :=
    ⟨hh,fun x hx => neg_le_neg (e.symm.le.trans (h.nn hx))⟩
  have hf : Aff (-g) := by intro x y u v h'; simp [h.aff _ _ _ _ h',mul_neg,add_comm]
  have hz := hf.local_constant he hp q
  exact hq.ne' ((neg_injective (G := ℝ) hz).trans e.symm)

theorem Panel.active {g : Space → ℝ} (P : Panel K S F) (Q : SupportPlane K T g)
    (hp : p ∈ S) (hi : F p ∈ interior (F '' S)) (hq : p ∈ T) : S ⊆ T := by
  intro q hq'
  have hK := (P.side.zero.mp hq').1
  refine Q.zero.mpr ⟨hK,?_⟩
  by_contra hn
  have hq'' := (Q.nn hK).lt_of_ne (Ne.symm hn)
  obtain ⟨t,ht,h,_⟩ := Aff.small hi (F p+(F p-F q)) 0
  rw [add_sub_cancel_left,P.preimage,mem_preimage] at h
  have he := Q.nn h
  have hs : P.back (F p+t • (F p-F q)) = p+t • (p-q) := by
    rw [add_comm (F p) (t • _),show t • (F p-F q) + F p =
      F p+(-t) • (F q-F p) by module,P.back_aff.step,P.back_on hp,P.back_on hq']
    module
  rw [hs,Q.aff.offset,(Q.zero.mp hq).2,zero_sub,mul_neg,zero_add] at he
  exact (neg_neg_of_pos (mul_pos ht hq'')).not_ge he

theorem Panel.only (P : Panel K S F) (Q : Panel K T G) (hp : p ∈ S)
    (hi : F p ∈ interior (F '' S)) (hq : p ∈ T) : S = T :=
  P.maximal Q (P.active Q.side hp hi hq)

theorem Panel.inter_frontier (P : Panel K S F) (Q : Panel K T G) (hne : S ≠ T) :
    F '' (S ∩ T) ⊆ frontier (F '' S) := by
  rintro _ ⟨p,⟨hp,hp'⟩,rfl⟩
  exact ⟨subset_closure (mem_image_of_mem _ hp),fun hi => hne (P.only Q hp hi hp')⟩

theorem Panel.inter_segment (P : Panel K S F) (Q : Panel K T G) (hk : IsCompact K)
    (hc : Convex ℝ K) (hne : S ≠ T) (hm : (S ∩ T).Nonempty) :
    ∃ a b : Space, S ∩ T = segment ℝ a b := by
  have hv := (P.facet.convex hc).inter (Q.facet.convex hc)
  have hv' := P.aff.convex_image hv
  have hw : ¬Events.Full (F '' (S ∩ T)) := by
    intro h
    obtain ⟨x,hx⟩ := Disks.full_inside hv' h
    exact (P.inter_frontier Q hne (interior_subset hx)).2
      (interior_mono (image_mono inter_subset_left) hx)
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,he⟩ :=
    thin_if_not_full (((P.facet.compact hk).inter (Q.facet.compact hk)).image P.aff.continuous_point)
      hv' (hm.image F) hw
  rw [← P.aff.segment] at he
  have hs := hv.segment_subset ha hb
  refine ⟨a,b,Set.Subset.antisymm (fun p hp => ?_) hs⟩
  obtain ⟨q,hq,hq'⟩ := he (mem_image_of_mem _ hp)
  exact P.rigid.inj (hs hq).1 hp.1 hq' ▸ hq

theorem SupportPlane.open_edge {g : Space → ℝ} (h : SupportPlane K S g)
    (hp : p ∈ K) (hq : q ∈ K) (hz : z ∈ openSegment ℝ p q) (hs : z ∈ S) :
    p ∈ S ∧ q ∈ S := by
  obtain ⟨u,v,hu,hv,e,rfl⟩ := hz
  have he := (h.zero.mp hs).2
  rw [h.aff _ _ _ _ e,smul_eq_mul,smul_eq_mul] at he
  have h₁ := mul_nonneg hu.le (h.nn hp)
  have h₂ := mul_nonneg hv.le (h.nn hq)
  exact ⟨h.zero.mpr ⟨hp,(mul_eq_zero.mp (show u*g p = 0 by linarith)).resolve_left hu.ne'⟩,
    h.zero.mpr ⟨hq,(mul_eq_zero.mp (show v*g q = 0 by linarith)).resolve_left hv.ne'⟩⟩

end Prismatoid.Solid

