import PrismatoidGraphRank
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
Relate whole supporting sections with a normal vector to exposed
facets. Rigid motions take all exposed faces to exposed faces.
-/

noncomputable section

namespace Prismatoid.Geometry

open Set Spec

variable {K S : Set Spec.Space}

theorem undo (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (S : Set Spec.Space) : g.symm '' (g '' S) = S := by
  rw [image_image]
  simp

theorem shift (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (S : Set Spec.Space) (p : Spec.Space) :
    g p ∈ g '' S ↔ p ∈ S :=
  Set.ext_iff.mp (preimage_image_eq S g.injective) p

theorem shift_segment (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (p q : Spec.Space) :
    g '' segment ℝ p q = segment ℝ (g p) (g q) :=
  image_segment ℝ g.toAffineEquiv.toAffineMap p q

theorem shift_exposed (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (he : IsExposed ℝ K S) :
    IsExposed ℝ (g '' K) (g '' S) := by
  intro hs
  obtain ⟨f,hf⟩ := he (image_nonempty.mp hs)
  let l := g.symm.toAffineEquiv.toAffineMap
  let u := f.comp l.linear.toContinuousLinearMap
  have hu (p : Spec.Space) : u (g p) = f p - f (g.symm 0) := by
    have e : l.linear (g p) = p - g.symm 0 := by
      have h := l.linear_apply_vsub (g p) 0
      rw [vsub_eq_sub,sub_zero,vsub_eq_sub] at h
      change l.linear (g p) = g.symm (g p) - g.symm 0 at h
      rwa [g.symm_apply_apply] at h
    change f (l.linear (g p)) = _
    rw [e,map_sub]
  refine ⟨u,?_⟩
  ext p
  obtain ⟨p,rfl⟩ := g.surjective p
  rw [shift,hf,mem_ofPred_eq,mem_ofPred_eq,shift]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [hu,hu,sub_le_sub_iff_right]
    exact h q hq
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun q hq => ?_⟩
    have e := h _ (mem_image_of_mem g hq)
    rwa [hu,hu,sub_le_sub_iff_right] at e

theorem shift_facet (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (hf : Facet K S) :
    Facet (g '' K) (g '' S) := by
  refine ⟨shift_exposed g hf.1,mt (image_eq_image g.injective).mp hf.2.1,?_⟩
  rintro ⟨p,q,h⟩
  have e := image_mono (f := g.symm) h
  rw [undo,shift_segment] at e
  exact hf.2.2 ⟨_,_,e⟩

theorem shift_facet_iff (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    Facet (g '' K) (g '' S) ↔ Facet K S := by
  refine ⟨fun h => ?_,shift_facet g⟩
  have h' := shift_facet g.symm h
  rwa [undo,undo] at h'

theorem of_support (h : SupportingFace K S) (hi : (interior K).Nonempty) :
    Facet K S := by
  obtain ⟨hd,v,c,_,hl,rfl⟩ := h
  rw [finDim_eq_two] at hd
  refine ⟨?_,fun e => ?_,not_thin hd⟩
  · rintro ⟨p,hp,hc⟩
    refine ⟨innerSL ℝ v,?_⟩
    ext x
    change (x ∈ K ∧ inner ℝ v x = c) ↔ x ∈ K ∧ ∀ y ∈ K, inner ℝ v y ≤ inner ℝ v x
    exact ⟨fun h => ⟨h.1,fun y hy => (hl _ hy).trans_eq h.2.symm⟩,
      fun h => ⟨h.1,le_antisymm (hl _ h.1) (hc.symm.trans_le (h.2 _ hp))⟩⟩
  · rw [e,dimension_body hi] at hd
    contradiction

theorem to_support (h : Facet K S) (hd : affineDimension S = 2) :
    SupportingFace K S := by
  have hs : S.Nonempty := by
    by_contra he
    exact h.2.2 ⟨0,0,fun p hp => (he ⟨p,hp⟩).elim⟩
  obtain ⟨u,hu⟩ := h.1 hs
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ Spec.Space).surjective u
  have eq (x : Spec.Space) : x ∈ S ↔ x ∈ K ∧ ∀ y ∈ K, inner ℝ v y ≤ inner ℝ v x := by
    rw [hu]
    rfl
  obtain ⟨p,hp⟩ := hs
  obtain ⟨hp,hl⟩ := (eq _).mp hp
  refine ⟨finDim_eq_two.mpr hd,v,inner ℝ v p,?_,hl,?_⟩
  · rintro rfl
    exact h.2.1 (Set.ext fun x => by simp [eq])
  · ext x
    rw [eq,mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1,le_antisymm (hl _ h.1) (h.2 _ hp)⟩,
      fun h => ⟨h.1,fun y hy => (hl _ hy).trans_eq h.2.symm⟩⟩

end Prismatoid.Geometry

