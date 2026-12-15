import PrismatoidEuclidean

/-!
The facet and edge tests in the independent statement use
Mathlib's IsExposed. The linear part of an affine functional
has the same set of maximizers.
-/

noncomputable section

namespace Prismatoid.Euclid

open Set Solid

variable {K S : Set Space}

theorem mem_xyz (p : Space) (T : Set Space) : xyz p ∈ xyz '' T ↔ p ∈ T :=
  Set.ext_iff.mp (preimage_image_eq T xyz.injective) p

theorem mem_xy (p : Point) (T : Set Point) : xy p ∈ xy '' T ↔ p ∈ T :=
  Set.ext_iff.mp (preimage_image_eq T xy.injective) p

theorem exposure (h : ∃ f, Aff f ∧ S = peak K f) :
    IsExposed ℝ (xyz '' K) (xyz '' S) := by
  obtain ⟨f,hf,rfl⟩ := h
  intro _
  let g : Spec.Space →L[ℝ] ℝ := (hf.comp space_aff).map.linear.toContinuousLinearMap
  have hv (v : Space) : g (xyz v) = f v-f 0 := rfl
  refine ⟨g,?_⟩
  ext p
  obtain ⟨p,rfl⟩ := xyz.surjective p
  rw [mem_xyz,mem_ofPred_eq,mem_xyz]
  constructor
  · rintro ⟨hp,hp'⟩
    refine ⟨hp,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [hv,hv]
    exact sub_le_sub (hp' _ hq) le_rfl
  · rintro ⟨hp,hp'⟩
    refine ⟨hp,fun q hq => ?_⟩
    have ht := hp' _ (mem_image_of_mem _ hq)
    rwa [hv,hv,sub_le_sub_iff_right] at ht

theorem from_exposed (h : IsExposed ℝ (xyz '' K) (xyz '' S)) (hs : S.Nonempty) :
    ∃ f, Aff f ∧ S = peak K f := by
  obtain ⟨g,he⟩ := h (hs.image _)
  have hg : Aff ⇑g := by intro x y u v _; rw [map_add,map_smul,map_smul]
  refine ⟨g ∘ xyz,hg.comp xyz_aff,?_⟩
  ext p
  rw [← mem_xyz p S,he,mem_ofPred_eq,mem_xyz]
  constructor
  · exact fun h => ⟨h.1,fun _ hq => h.2 _ (mem_image_of_mem _ hq)⟩
  · intro h
    refine ⟨h.1,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact h.2 _ hq

theorem xyz_thin : (∃ p q : Spec.Space, xyz '' S ⊆ segment ℝ p q) ↔ Thin S := by
  constructor
  · rintro ⟨p,q,hs⟩
    obtain ⟨p,rfl⟩ := xyz.surjective p
    obtain ⟨q,rfl⟩ := xyz.surjective q
    rw [← xyz_segment,image_subset_image_iff xyz.injective] at hs
    exact ⟨p,q,hs⟩
  · rintro ⟨p,q,hs⟩
    exact ⟨xyz p,xyz q,by rw [← xyz_segment]; exact image_mono hs⟩

theorem facet_iff : Spec.Facet (xyz '' K) (xyz '' S) ↔ Facet K S := by
  rw [Spec.Facet,xyz_thin,Ne,image_eq_image xyz.injective]
  constructor
  · rintro ⟨he,hn,ht⟩
    have hs : S.Nonempty := by
      by_contra h
      exact ht (Set.not_nonempty_iff_eq_empty.mp h ▸ thin_empty)
    exact ⟨ht,hn,from_exposed he hs⟩
  · exact fun h => ⟨exposure h.2.2,h.2.1,h.1⟩

theorem edge_iff : Spec.Edge (xyz '' K) (xyz '' S) ↔ Ridge K S := by
  constructor
  · rintro ⟨he,p,q,hn,hs⟩
    obtain ⟨p,rfl⟩ := xyz.surjective p
    obtain ⟨q,rfl⟩ := xyz.surjective q
    rw [← xyz_segment,image_eq_image xyz.injective] at hs
    exact ⟨⟨p,q,fun e => hn (congrArg xyz e),hs⟩,
      from_exposed he ⟨p,hs.symm ▸ left_mem_segment ℝ _ _⟩⟩
  · rintro ⟨⟨p,q,hn,rfl⟩,he⟩
    exact ⟨exposure he,xyz p,xyz q,fun h => hn (xyz.injective h),xyz_segment p q⟩

theorem xyz_all (T : Set Spec.Space) : ∃ S, xyz '' S = T :=
  ⟨xyz ⁻¹' T,xyz.image_preimage _⟩

end Prismatoid.Euclid

