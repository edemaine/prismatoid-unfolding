import PrismatoidSolid

/-!
Coordinates of an isometric placement into a supporting plane.
Here `g` is the upper support minus the lower support, the negative
of the signed gap used in the paper. The direction `x` is measured
from the same fixed horizontal axis as the planar development.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors Coordinates Development

variable {h x g : ℝ} {a b p q : Point}

/-- Send the horizontal frame to the orthonormal frame of a plane
through the base pivot. The tangential direction stays horizontal. -/
def onPlane (h g x : ℝ) (b p : Point) : Space :=
  let u := proj x (p-b)
  let v := tangent x (p-b)
  (b + frame x (g / H h g * u) v, h / H h g * u)

theorem onPlane_pivot : onPlane h g x b b = lift 0 b := by
  ext <;> simp [onPlane,lift,frame,tangent,proj]

theorem onPlane_sub : onPlane h g x b p - onPlane h g x b q =
    (frame x (g / H h g * proj x (p-q)) (tangent x (p-q)),
      h / H h g * proj x (p-q)) := by
  ext <;> simp [onPlane,frame,tangent,proj] <;> ring

theorem onPlane_isometry (hh : 0 < h) :
    square (onPlane h g x b p - onPlane h g x b q) = FanMotion.sq (p-q) := by
  rw [onPlane_sub,square]
  simp only [FanMotion.sq_frame]
  have he : (g/H h g)^2 + (h/H h g)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,add_comm (g^2),← H_sq]
    exact div_self (pow_ne_zero _ (H_pos hh g).ne')
  have rhs := FanMotion.sq_frame x (proj x (p-q)) (tangent x (p-q))
  rw [point_frame] at rhs
  rw [rhs]
  linear_combination (proj x (p-q))^2 * he

theorem onPlane_affine (h g x : ℝ) (b : Point) : Aff (onPlane h g x b) := by
  intro a p u v huv
  rw [show v = 1-u by linarith]
  ext <;> simp [onPlane,frame,tangent,proj] <;> ring

theorem onPlane_continuous {g : ℝ → ℝ} (hh : 0 < h) (hg : Continuous g) (b : Point) :
    Continuous (fun z : ℝ × Point => onPlane h (g z.1) z.1 b z.2) := by
  have hH : Continuous (fun z : ℝ × Point => H h (g z.1)) := by
    unfold H
    fun_prop
  have hn (z : ℝ × Point) : H h (g z.1) ≠ 0 := (H_pos hh _).ne'
  have hg' : Continuous (fun z : ℝ × Point => g z.1 / H h (g z.1)) :=
    (hg.comp continuous_fst).div hH hn
  have hh' : Continuous (fun z : ℝ × Point => h / H h (g z.1)) :=
    continuous_const.div hH hn
  have hu : Continuous (fun z : ℝ × Point => proj z.1 (z.2-b)) := by
    unfold proj
    fun_prop
  have hv : Continuous (fun z : ℝ × Point => tangent z.1 (z.2-b)) := by
    unfold tangent proj
    fun_prop
  have hu' := hg'.mul hu
  have hframe : Continuous (fun z : ℝ × Point =>
      frame z.1 (g z.1 / H h (g z.1) * proj z.1 (z.2-b)) (tangent z.1 (z.2-b))) := by
    unfold frame
    fun_prop
  exact (continuous_const.add hframe).prodMk (hh'.mul hu)

theorem onPlane_height (hh : 0 < h) :
    (onPlane h g x b p).2 = 0 ↔ proj x (p-b) = 0 := by
  exact mul_eq_zero_iff_left (div_pos hh (H_pos hh g)).ne'

theorem onPlane_on_table (hh : 0 < h) (hp : (onPlane h g x b p).2 = 0) :
    onPlane h g x b p = lift 0 p := by
  have he := onPlane_height hh |>.mp hp
  apply Prod.ext
  · change b + frame x (g / H h g * proj x (p-b)) (tangent x (p-b)) = p
    rw [he,mul_zero,← he,point_frame,add_sub_cancel]
  · exact hp

/-- The horizontal coordinate of a point in the moving plane
satisfies its supporting-plane equation at every signed height. -/
theorem onPlane_equation (hh : 0 < h) :
    proj x ((onPlane h g x b p).1-b) = g * ((onPlane h g x b p).2 / h) := by
  change proj x (b + _ - b) = _
  simp only [add_sub_cancel_left,frame_proj,sub_self,cos_zero,sin_zero,mul_one,mul_zero,add_zero]
  change g / H h g * proj x (p-b) = g * (h / H h g * proj x (p-b) / h)
  field_simp

/-- The developed rib of altitude `H h g` goes to the spatial rib,
including when the same rib belongs to several support planes. -/
theorem onPlane_rib (hh : 0 < h) (ha : proj x (a-b) = g) :
    onPlane h g x b (b + frame x (H h g) (tangent x (a-b))) = lift h a := by
  have hp := (H_pos hh g).ne'
  have he : g / H h g * H h g = g := div_mul_cancel₀ _ hp
  have hz : h / H h g * H h g = h := div_mul_cancel₀ _ hp
  change (b + frame x _ _, _) = _
  simp only [add_sub_cancel_left,frame_proj,tangent_frame,sub_self,cos_zero,sin_zero,
    mul_one,mul_zero,add_zero,zero_add,he,hz]
  rw [← ha,point_frame,add_sub_cancel]
  rfl

end Prismatoid.Bloom
