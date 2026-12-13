import PrismatoidExposure

/-!
A positive vertical stretch preserves all edge incidences and
therefore takes the unit-height set of cut segments to the set of
cut segments of the requested prismatoid.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {h : ℝ} {S : Set Space}

theorem stretch_bijective (hh : 0 < h) : Function.Bijective (stretch h) := by
  apply (stretch_aff h).bijective
  rintro ⟨p,z⟩
  exact ⟨(p,z/h),Prod.ext rfl (mul_div_cancel₀ z hh.ne')⟩

theorem stretch_edge (hh : 0 < h) : EdgeSegment (stretch h '' S) ↔ EdgeSegment S := by
  obtain ⟨hi,ho⟩ := stretch_bijective hh
  rw [← edge_preimage (stretch_aff h) hi ho,preimage_image_eq _ hi]

theorem stretch_cuts (hh : 0 < h) :
    cuts valid (fun i => stretch h '' V i) R = cuts valid V R := by
  ext e
  simp only [cuts,mem_ofPred_eq,← image_inter (stretch_bijective hh).1,stretch_edge hh]

theorem stretch_set (hh : 0 < h) :
    cutSet valid (fun i => stretch h '' V i) R =
      (fun E => stretch h '' E) '' cutSet valid V R := by
  rw [cutSet,cutSet,stretch_cuts hh,image_image]
  simp only [image_inter (stretch_bijective hh).1]

theorem stretch_one (S : Set Space) : stretch 1 '' S = S := by
  have h : stretch 1 = id := by funext p; simp [stretch]
  rw [h,image_id]

theorem set_member (S : Set Space) (C : Set (Set Space)) :
    Euclid.xyz '' S ∈ (fun E => Euclid.xyz '' E) '' C ↔ S ∈ C := by
  constructor
  · rintro ⟨T,hT,e⟩
    exact (image_eq_image Euclid.xyz.injective).mp e ▸ hT
  · exact fun h => ⟨S,h,rfl⟩

theorem xyz_cuts (hh : 0 < h) :
    (fun E => Euclid.xyz '' E) '' cutSet valid (fun i => stretch h '' V i) R =
      (fun E => Spec.stretch h '' E) '' ((fun E => Euclid.xyz '' E) '' cutSet valid V R) := by
  rw [stretch_set hh,image_image,image_image]
  simp only [image_image]
  rfl

end Prismatoid.Solid

