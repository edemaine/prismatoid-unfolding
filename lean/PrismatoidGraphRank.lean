import PrismatoidGraphSpec
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
Dimension in terms of affine spans, including images of the planar pieces.
-/

noncomputable section

namespace Prismatoid.Geometry

open Set Spec

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set Spec.Space}

def affineDimension (S : Set Spec.Space) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ S).direction

/-- The empty affine span has dimension ⊥. For positive dimensions
we can use the rank of the direction space even in the empty case. -/
theorem finDim_eq_pos {n : ℕ} (hn : n ≠ 0) :
    (affineSpan ℝ S).finDim = n ↔ affineDimension S = n := by
  by_cases h : affineSpan ℝ S = ⊥
  · rw [affineDimension,h,AffineSubspace.direction_bot]
    simp [Ne.symm hn]
  rw [AffineSubspace.finDim_eq_finrank h,affineDimension]
  norm_cast

theorem finDim_eq_one :
    (affineSpan ℝ S).finDim = 1 ↔ affineDimension S = 1 := by
  simpa using (finDim_eq_pos (S := S) (n := 1) (by decide))

theorem finDim_eq_two :
    (affineSpan ℝ S).finDim = 2 ↔ affineDimension S = 2 := by
  simpa using (finDim_eq_pos (S := S) (n := 2) (by decide))

theorem dimension_image (f : E →ᵃ[ℝ] Spec.Space) (hf : Function.Injective f) (U : Set E) :
    affineDimension (f '' U) = Module.finrank ℝ (vectorSpan ℝ U) := by
  rw [affineDimension,direction_affineSpan,← f.map_vectorSpan]
  exact (Submodule.equivMapOfInjective _ (f.linear_injective_iff.mpr hf) _).symm.finrank_eq

theorem dimension_motion (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (S : Set Spec.Space) :
    affineDimension (g '' S) = affineDimension S := by
  exact (dimension_image g.toAffineEquiv.toAffineMap g.injective S).trans
    (by rw [affineDimension,direction_affineSpan])

theorem dimension_sub (h : S ⊆ T) : affineDimension S ≤ affineDimension T := by
  rw [affineDimension,affineDimension,direction_affineSpan,direction_affineSpan]
  exact Submodule.finrank_mono (vectorSpan_mono ℝ h)

theorem dimension_segment {x y : Spec.Space} (hn : x ≠ y) :
    affineDimension (segment ℝ x y) = 1 := by
  rw [affineDimension,← convexHull_pair,affineSpan_convexHull,direction_affineSpan,
    vectorSpan_pair,vsub_eq_sub,finrank_span_singleton (sub_ne_zero.mpr hn)]

theorem dimension_small (h : S.Subsingleton) : affineDimension S = 0 := by
  rw [affineDimension,direction_affineSpan,vectorSpan_of_subsingleton _ h]
  exact finrank_bot ℝ _

theorem not_thin (hd : affineDimension S = 2) :
    ¬∃ p q : Spec.Space, S ⊆ segment ℝ p q := by
  rintro ⟨x,y,h⟩
  have hl := dimension_sub h
  rw [hd] at hl
  by_cases he : x = y
  · rw [he,segment_same,dimension_small (subsingleton_singleton)] at hl
    exact (by decide : ¬2 ≤ (0 : ℕ)) hl
  · rw [dimension_segment he] at hl
    exact (by decide : ¬2 ≤ (1 : ℕ)) hl

theorem full_rank {U : Set E} (hi : (interior U).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ U) = Module.finrank ℝ E := by
  have ht : affineSpan ℝ U = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (hi.mono (interior_mono (subset_convexHull ℝ U)))
  rw [← direction_affineSpan,ht,AffineSubspace.direction_top]
  exact finrank_top _ _

theorem dimension_plane {P : Set Spec.Plane} (hi : (interior P).Nonempty)
    (g : Spec.Plane →ᵃⁱ[ℝ] Spec.Space) : affineDimension (g '' P) = 2 :=
  (dimension_image g.toAffineMap g.injective P).trans
    ((full_rank hi).trans finrank_euclideanSpace_fin)

theorem dimension_body {K : Set Spec.Space} (hi : (interior K).Nonempty) :
    affineDimension K = 3 := by
  rw [affineDimension,direction_affineSpan,full_rank hi,finrank_euclideanSpace_fin]

theorem rank_plane {U : Set Spec.Plane} (hc : Convex ℝ U)
    (hd : Module.finrank ℝ (vectorSpan ℝ U) = 2) : (interior U).Nonempty := by
  rw [hc.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial]
  exact Submodule.eq_top_of_finrank_eq (hd.trans finrank_euclideanSpace_fin.symm)

end Prismatoid.Geometry

