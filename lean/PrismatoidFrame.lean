import PrismatoidGraphRank
import PrismatoidEuclidean
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
Move two polygons on parallel support planes to heights zero and h.
A single Euclidean reflection and translation suffice.
-/

noncomputable section

namespace Prismatoid.Geometry

open Set Spec

variable {B A K : Set Spec.Space}

theorem axis (v : Spec.Space) (hn : v ≠ 0) (c : ℝ) :
    ∃ g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space, ∀ x : Spec.Space, (g x) 2 = (inner ℝ v x - c) / ‖v‖ := by
  let e : Spec.Space := EuclideanSpace.single 2 1
  have he : ‖v‖ = ‖‖v‖ • e‖ := by
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg v)]
    simp [e]
  let R := (Submodule.span ℝ ({v - ‖v‖ • e} : Set Spec.Space))ᗮ.reflection
  have hv : R v = ‖v‖ • e := Submodule.reflection_sub he
  let t := level (-c / ‖v‖) 0
  refine ⟨R.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Spec.Space t),?_⟩
  intro x
  change -c / ‖v‖ + (R x) 2 = _
  have eq : inner ℝ v x = ‖v‖ * (R x) 2 := by
    rw [← R.inner_map_map,hv,real_inner_smul_left]
    simp [e,EuclideanSpace.inner_single_left]
  rw [eq,sub_div,mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hn)]
  ring

theorem level_aff (t : ℝ) : Solid.Aff (level t) := by
  have h := Euclid.xyz_aff.comp ((Solid.lift_aff t).comp Euclid.plane_aff)
  exact h

theorem level_injective (t : ℝ) : Function.Injective (level t) := by
  intro x y e
  apply Euclid.xy.symm.injective
  exact congrArg Prod.fst (congrArg Euclid.xyz.symm e)

theorem image_hull (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (K : Set Spec.Space) :
    g '' convexHull ℝ K = convexHull ℝ (g '' K) :=
  g.toAffineEquiv.toAffineMap.image_convexHull _

theorem cap_to_plane (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (hf : ∃ s : Finset Spec.Space, B = convexHull ℝ (s : Set Spec.Space))
    (hd : affineDimension B = 2) (t : ℝ) (ht : ∀ p ∈ B, (g p) 2 = t) :
    ∃ b : Finset Spec.Plane, (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty ∧
      g '' B = cap b t := by
  obtain ⟨s,rfl⟩ := hf
  let project : Spec.Space → Spec.Plane := fun p => !₂[(g p) 0,(g p) 1]
  have hfin := (Finset.finite_toSet s).image project
  let b := hfin.toFinset
  have h : g '' convexHull ℝ (s : Set Spec.Space) = cap b t := by
    rw [image_hull,cap,(level_aff t).convex_hull,show (b : Set Spec.Plane) = _ from hfin.coe_toFinset,
      image_image]
    apply congrArg (convexHull ℝ)
    apply Set.image_congr
    intro p hp
    have e := ht p (subset_convexHull ℝ _ hp)
    exact (Euclid.inverse3 (g p)).symm.trans (by rw [← e]; rfl)
  have e : affineDimension (cap b t) = 2 := by rw [← h,dimension_motion,hd]
  refine ⟨b,rank_plane (convex_convexHull ℝ _) ?_,h⟩
  exact (dimension_image (level_aff t).map (level_injective t) _).symm.trans e

theorem frame (hp : IsPrismatoid K B A) :
    ∃ (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (b a : Finset Spec.Plane) (h : ℝ),
      (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty ∧
      (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty ∧ 0 < h ∧
      K = g '' prism b a h ∧ B = g '' cap b 0 ∧ A = g '' cap a h := by
  obtain ⟨hk,hb,ha,db,da,v,c,d,hn,hl,hc,hd⟩ := hp
  rw [finDim_eq_two] at db da
  obtain ⟨g,hg⟩ := axis v hn c
  let h := (d-c)/‖v‖
  obtain ⟨b,ib,eb⟩ := cap_to_plane g hb db 0 (fun p hp => by rw [hg,hc _ hp,sub_self,zero_div])
  obtain ⟨a,ia,ea⟩ := cap_to_plane g ha da h (fun p hp => by rw [hg,hd _ hp])
  have ek : g '' K = prism b a h := by
    rw [hk,image_hull,image_union,eb,ea,cap,cap,(level_aff _).convex_hull,
      (level_aff _).convex_hull,convexHull_convexHull_union_left,
      convexHull_convexHull_union_right]
    rfl
  have back (S : Set Spec.Space) : S = g.symm '' (g '' S) := by
    rw [image_image]
    simp
  exact ⟨g.symm,b,a,h,ib,ia,div_pos (sub_pos.mpr hl) (norm_pos_iff.mpr hn),
    ek ▸ back K,eb ▸ back B,ea ▸ back A⟩

end Prismatoid.Geometry

