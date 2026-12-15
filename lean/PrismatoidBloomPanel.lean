import PrismatoidBloomTransport
import PrismatoidAffine

/-!
A flat face placement extends back to an isometric copy of the
whole plane. This is useful when the unfolded portion of a net lies
in the current supporting plane during a roll.
-/

noncomputable section

namespace Prismatoid.Solid.Panel

open Set Euclid

variable {K W : Set Space} {F : Space → Point} (P : Panel K W F)

theorem back_mem {p : Point} (hp : p ∈ F '' W) : P.back p ∈ W := by
  obtain ⟨q,hq,rfl⟩ := hp
  rw [P.back_on hq]
  exact hq

theorem square_scale (r : ℝ) (p : Space) : square (r • p) = r^2 * square p := by
  simp [square,FanMotion.sq]
  ring

theorem planar_square_scale (r : ℝ) (p : Point) : FanMotion.sq (r • p) = r^2 * FanMotion.sq p := by
  simp [FanMotion.sq]
  ring

theorem back_rigid (p q : Point) : square (P.back p-P.back q) = FanMotion.sq (p-q) := by
  obtain ⟨o,ho⟩ := P.body.inside
  obtain ⟨t,ht,hp,hq⟩ := Aff.small ho p q
  let a := o+t • (p-o)
  let b := o+t • (q-o)
  have hr := P.rigid _ (P.back_mem hp) _ (P.back_mem hq)
  rw [P.project,P.project] at hr
  change FanMotion.sq (a-b) = square (P.back a-P.back b) at hr
  have h₁ : a-b = t • (p-q) := by
    simp only [a,b,add_sub_add_left_eq_sub,← smul_sub,sub_sub_sub_cancel_right]
  have h₂ : P.back a-P.back b = t • (P.back p-P.back q) := by
    change P.back (o+t • (p-o))-P.back (o+t • (q-o)) = _
    rw [P.back_aff.step,P.back_aff.step,add_sub_add_left_eq_sub,
      ← smul_sub,sub_sub_sub_cancel_right]
  rw [h₁,h₂,planar_square_scale,square_scale] at hr
  exact (mul_left_cancel₀ (pow_ne_zero _ ht.ne') hr).symm

theorem back_isometry : Isometry (xyz ∘ P.back ∘ xy.symm) := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨p,rfl⟩ := xy.surjective p
  obtain ⟨q,rfl⟩ := xy.surjective q
  simp only [Function.comp_apply,Homeomorph.symm_apply_apply,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [xy_sub,xyz_sub,xy_sq,xyz_sq,P.back_rigid]

def planeEmbedding : Spec.Plane →ᵃⁱ[ℝ] Spec.Space :=
  P.back_isometry.affineIsometryOfStrictConvexSpace

end Prismatoid.Solid.Panel
