import PrismatoidGraphRank

/-!
Relate the dimension and segment tests for exposed facets. Rigid motions take all exposed faces to exposed faces.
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
  have hd := finDim_eq_two.mp h.2
  refine ⟨h.1,fun e => ?_,not_thin hd⟩
  rw [e,dimension_body hi] at hd
  contradiction

theorem to_support (h : Facet K S) (hd : affineDimension S = 2) :
    SupportingFace K S :=
  ⟨h.1,finDim_eq_two.mpr hd⟩

end Prismatoid.Geometry
