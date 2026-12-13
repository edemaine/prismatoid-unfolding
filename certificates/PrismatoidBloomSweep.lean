import PrismatoidBloomSpec
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
A supporting-plane sweep around a hinge in a real inner product
space. The outward sides of the two supporting planes specify the
short rotation. The separating inequalities concern all points of
the moving plane, even when the patch extends beyond the axis.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A directed hinge and the two unit directions perpendicular
to it in the endpoint planes. Each supporting functional vanishes
on its own plane. The crossed signs specify consistent unfolding
orientations. -/
structure SupportingSweep (K : Set V) where
  origin : V
  axis : V
  start : V
  finish : V
  axis_unit : ‖axis‖ = 1
  start_unit : ‖start‖ = 1
  finish_unit : ‖finish‖ = 1
  start_perp : ⟪axis,start⟫ = 0
  finish_perp : ⟪axis,finish⟫ = 0
  first : V →L[ℝ] ℝ
  last : V →L[ℝ] ℝ
  first_axis : first axis = 0
  last_axis : last axis = 0
  first_start : first start = 0
  last_finish : last finish = 0
  first_finish : 0 < first finish
  last_start : last start < 0
  first_support : ∀ p ∈ K, first (p-origin) ≤ 0
  last_support : ∀ p ∈ K, last (p-origin) ≤ 0

namespace SupportingSweep

variable {K : Set V} (s : SupportingSweep K)

def blend (t : ℝ) : V := (1-t) • s.start + t • s.finish

theorem blend_ne_zero (t : ℝ) : s.blend t ≠ 0 := by
  intro he
  have h := congrArg s.first he
  simp only [blend,map_add,map_smul,s.first_start,smul_eq_mul,mul_zero,zero_add,map_zero] at h
  have ht : t = 0 := (mul_eq_zero.mp h).resolve_right s.first_finish.ne'
  have hne : s.start ≠ 0 := by
    intro e
    have hu := s.start_unit
    rw [e,norm_zero] at hu
    exact zero_ne_one hu
  exact hne (by simpa [blend,ht] using he)

def direction (t : ℝ) : V := ‖s.blend t‖⁻¹ • s.blend t

theorem unit (t : ℝ) : ‖s.direction t‖ = 1 := by
  have hn : 0 < ‖s.blend t‖ := norm_pos_iff.mpr (s.blend_ne_zero t)
  simp [direction,norm_smul,hn.ne']

theorem perpendicular (t : ℝ) : ⟪s.axis,s.direction t⟫ = 0 := by
  simp only [direction,blend,real_inner_smul_right,inner_add_right,s.start_perp,s.finish_perp,
    mul_zero,add_zero]

def place (t u v : ℝ) : V := s.origin + u • s.axis + v • s.direction t

theorem continuous_place :
    Continuous (fun z : ℝ × (ℝ × ℝ) => s.place z.1 z.2.1 z.2.2) := by
  have hb : Continuous s.blend := by unfold blend; fun_prop
  have hn : Continuous (fun t => ‖s.blend t‖⁻¹) :=
    hb.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (s.blend_ne_zero t))
  have hd : Continuous s.direction := hn.smul hb
  unfold place
  fun_prop

theorem place_zero (u v : ℝ) : s.place 0 u v = s.origin + u • s.axis + v • s.start := by
  simp [place,direction,blend,s.start_unit]

theorem place_one (u v : ℝ) : s.place 1 u v = s.origin + u • s.axis + v • s.finish := by
  simp [place,direction,blend,s.finish_unit]

theorem axis_fixed (t u : ℝ) : s.place t u 0 = s.origin + u • s.axis := by
  simp [place]

/-- Euclidean distance within the moving plane is constant. -/
theorem rigid (t u v u' v' : ℝ) :
    dist (s.place t u v) (s.place t u' v') ^ 2 = (u-u')^2 + (v-v')^2 := by
  have he : s.place t u v - s.place t u' v' =
      (u-u') • s.axis + (v-v') • s.direction t := by
    simp only [place,sub_smul]
    abel
  rw [dist_eq_norm,he,norm_add_sq_real,norm_smul,norm_smul,s.axis_unit,s.unit]
  simp only [real_inner_smul_left,real_inner_smul_right,s.perpendicular,mul_zero,
    mul_one,add_zero,Real.norm_eq_abs,sq_abs]

/-- In the open step the moving plane can meet the solid only
on the axis. This uses the two crossed support inequalities. -/
theorem contact_on_axis {t u v : ℝ} (ht : t ∈ Ioo 0 1) (hp : s.place t u v ∈ K) :
    v = 0 := by
  have hnorm : 0 < ‖s.blend t‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (s.blend_ne_zero t))
  have hdiff : s.place t u v - s.origin = u • s.axis + v • s.direction t := by
    unfold place
    abel
  rcases lt_trichotomy 0 v with hv | hv | hv
  · have h := s.first_support _ hp
    rw [hdiff] at h
    simp only [direction,blend,map_add,map_smul,smul_eq_mul,s.first_axis,s.first_start,
      mul_zero,zero_add] at h
    exact (h.not_gt (mul_pos hv (mul_pos hnorm (mul_pos ht.1 s.first_finish)))).elim
  · exact hv.symm
  · have h := s.last_support _ hp
    rw [hdiff] at h
    simp only [direction,blend,map_add,map_smul,smul_eq_mul,s.last_axis,s.last_finish,
      mul_zero,zero_add,add_zero] at h
    exact (h.not_gt (mul_pos_of_neg_of_neg hv (mul_neg_of_pos_of_neg hnorm
      (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) s.last_start)))).elim

/-- Except at the endpoint that makes it coplanar, a moving patch
meets even the entire first plane only at the hinge line. -/
theorem contact_first_plane {t u v : ℝ} (ht : t ≠ 0)
    (hp : s.first (s.place t u v-s.origin) = 0) : v = 0 := by
  have hdiff : s.place t u v-s.origin = u • s.axis + v • s.direction t := by
    unfold place
    abel
  rw [hdiff] at hp
  simp only [direction,blend,map_add,map_smul,smul_eq_mul,s.first_axis,s.first_start,
    mul_zero,zero_add] at hp
  exact (mul_eq_zero.mp hp).resolve_right (mul_ne_zero
    (inv_ne_zero (norm_ne_zero_iff.mpr (s.blend_ne_zero t))) (mul_ne_zero ht s.first_finish.ne'))

/-- A moving patch meets the entire last plane only at the hinge
line until the sweep finishes. -/
theorem contact_last_plane {t u v : ℝ} (ht : t ≠ 1)
    (hp : s.last (s.place t u v-s.origin) = 0) : v = 0 := by
  have hdiff : s.place t u v-s.origin = u • s.axis + v • s.direction t := by
    unfold place
    abel
  rw [hdiff] at hp
  simp only [direction,blend,map_add,map_smul,smul_eq_mul,s.last_axis,s.last_finish,
    mul_zero,zero_add,add_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_right (mul_ne_zero
    (inv_ne_zero (norm_ne_zero_iff.mpr (s.blend_ne_zero t)))
    (mul_ne_zero (sub_ne_zero.mpr ht.symm) s.last_start.ne))

end SupportingSweep

end Prismatoid.Bloom
