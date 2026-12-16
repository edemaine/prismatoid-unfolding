import PrismatoidBloomSwing
import PrismatoidEuclidean
import Mathlib.LinearAlgebra.CrossProduct

/-!
Distance comparisons for a sweep about a slanted hinge. The supporting
planes determine the perpendicular directions on each side of the hinge.
The support inequalities at the two endpoints fix the signs of the
material-point coordinates in those directions.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors ArcTest Coordinates Development
open scoped NNReal Matrix RealInnerProductSpace

variable {h x : ℝ}

/-- When the shared rib runs from `(b, 0)` to `(b + d, h)`, this
outward normal describes the supporting plane at azimuth `x`. -/
def ribPlaneNormal (h : ℝ) (d : Point) (x : ℝ) : Spec.Space :=
  !₂[h*cos x, h*sin x, -proj x d]

private theorem ribPlaneNormal_ne_zero (hh : 0 < h) (d : Point) (x : ℝ) :
    ribPlaneNormal h d x ≠ 0 := by
  intro e
  have ec : h*cos x = 0 := congrArg (fun v : Spec.Space => v 0) e
  have es : h*sin x = 0 := congrArg (fun v : Spec.Space => v 1) e
  have hcos := (mul_eq_zero.mp ec).resolve_left hh.ne'
  have hsin := (mul_eq_zero.mp es).resolve_left hh.ne'
  have unit := sin_sq_add_cos_sq x
  norm_num [hcos,hsin] at unit

private theorem ribPlaneNormal_interpolate (hh : 0 < h) (d : Point) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hac : c-a < π) :
    InnerProductGeometry.angle (ribPlaneNormal h d a) (ribPlaneNormal h d c) =
      InnerProductGeometry.angle (ribPlaneNormal h d a) (ribPlaneNormal h d b) +
      InnerProductGeometry.angle (ribPlaneNormal h d b) (ribPlaneNormal h d c) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [InnerProductGeometry.angle_self (ribPlaneNormal_ne_zero hh d a)]
  rcases hbc.eq_or_lt with rfl | hbc
  · simp [InnerProductGeometry.angle_self (ribPlaneNormal_ne_zero hh d b)]
  apply (InnerProductGeometry.angle_eq_angle_add_angle_iff (ribPlaneNormal_ne_zero hh d b)).mpr
  right
  rw [Submodule.mem_span_pair]
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hab.trans hbc)) hac
  let A : ℝ≥0 := ⟨sin (c-b) / sin (c-a), div_nonneg
    (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hbc.le) (by linarith)) hs.le⟩
  let B : ℝ≥0 := ⟨sin (b-a) / sin (c-a), div_nonneg
    (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hab.le) (by linarith)) hs.le⟩
  refine ⟨A,B,?_⟩
  have inter (p : Point) : sin (c-b) / sin (c-a) * proj a p +
      sin (b-a) / sin (c-a) * proj c p = proj b p := by
    field_simp [hs.ne']
    linear_combination -(FanMotion.projection_interpolation a c b p)
  have cx := inter (1,0)
  have sx := inter (0,1)
  simp [proj] at cx sx
  ext i
  fin_cases i
  · change sin (c-b) / sin (c-a) * (h*cos a) + sin (b-a) / sin (c-a) * (h*cos c) = h*cos b
    linear_combination h*cx
  · change sin (c-b) / sin (c-a) * (h*sin a) + sin (b-a) / sin (c-a) * (h*sin c) = h*sin b
    linear_combination h*sx
  · change sin (c-b) / sin (c-a) * (-proj a d) + sin (b-a) / sin (c-a) * (-proj c d) = -proj b d
    linear_combination -(inter d)

/-- In an event gap shorter than π, the turning support plane
approaches the final support plane monotonically. -/
private theorem ribPlaneNormal_angle_antitone (hh : 0 < h) (d : Point) {a b : ℝ} (hab : b-a < π) :
    AntitoneOn (fun t => InnerProductGeometry.angle (ribPlaneNormal h d t) (ribPlaneNormal h d b))
      (Icc a b) := by
  intro s hs t ht hst
  change InnerProductGeometry.angle (ribPlaneNormal h d t) (ribPlaneNormal h d b) ≤
    InnerProductGeometry.angle (ribPlaneNormal h d s) (ribPlaneNormal h d b)
  rw [ribPlaneNormal_interpolate hh d hst ht.2 (by linarith [hs.1])]
  exact le_add_of_nonneg_left (InnerProductGeometry.angle_nonneg _ _)

/-- The same support planes turn monotonically away from the initial plane. -/
private theorem ribPlaneNormal_angle_monotone (hh : 0 < h) (d : Point) {a b : ℝ} (hab : b-a < π) :
    MonotoneOn (fun t => InnerProductGeometry.angle (ribPlaneNormal h d a) (ribPlaneNormal h d t))
      (Icc a b) := by
  intro s hs t ht hst
  change InnerProductGeometry.angle (ribPlaneNormal h d a) (ribPlaneNormal h d s) ≤
    InnerProductGeometry.angle (ribPlaneNormal h d a) (ribPlaneNormal h d t)
  rw [ribPlaneNormal_interpolate hh d hs.1 hst (by linarith [ht.2])]
  exact le_add_of_nonneg_right (InnerProductGeometry.angle_nonneg _ _)

private def ribVector (h : ℝ) (d : Point) : Spec.Space := !₂[d.1,d.2,h]

private def ribSide (h : ℝ) (d : Point) (x : ℝ) : Spec.Space :=
  ‖ribPlaneNormal h d x‖⁻¹ • WithLp.toLp 2
    ((ribVector h d).ofLp ⨯₃ (ribPlaneNormal h d x).ofLp)

private theorem inner_coordinates (p q : Spec.Space) :
    ⟪p,q⟫ = p.ofLp ⬝ᵥ q.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem rib_perpendicular (h : ℝ) (d : Point) (x : ℝ) :
    (ribVector h d).ofLp ⬝ᵥ (ribPlaneNormal h d x).ofLp = 0 := by
  change ![d.1,d.2,h] ⬝ᵥ ![h*cos x,h*sin x,-proj x d] = 0
  rw [Matrix.vec3_dotProduct]
  change d.1*(h*cos x)+d.2*(h*sin x)+h*(-proj x d) = 0
  unfold proj
  ring

private theorem normal_length (h : ℝ) (d : Point) (x : ℝ) :
    ‖ribPlaneNormal h d x‖ = H h (proj x d) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ H h (proj x d) from Real.sqrt_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq,H_sq,Fin.sum_univ_succ,Fin.sum_univ_two]
  change (h*cos x)^2 + ((h*sin x)^2 + (-proj x d)^2) = h^2+(proj x d)^2
  linear_combination h^2 * sin_sq_add_cos_sq x

private theorem ribSide_axis (h : ℝ) (d : Point) (x : ℝ) :
    ⟪ribVector h d,ribSide h d x⟫ = 0 := by
  rw [ribSide,real_inner_smul_right,inner_coordinates]
  change ‖ribPlaneNormal h d x‖⁻¹ * ((ribVector h d).ofLp ⬝ᵥ
    (ribVector h d).ofLp ⨯₃ (ribPlaneNormal h d x).ofLp) = 0
  rw [dot_self_cross,mul_zero]

private theorem ribSide_inner (hh : 0 < h) (d : Point) (x y : ℝ) :
    ⟪ribSide h d x,ribSide h d y⟫ = ‖ribVector h d‖^2 *
      cos (InnerProductGeometry.angle (ribPlaneNormal h d x) (ribPlaneNormal h d y)) := by
  have nx := norm_ne_zero_iff.mpr (ribPlaneNormal_ne_zero hh d x)
  have ny := norm_ne_zero_iff.mpr (ribPlaneNormal_ne_zero hh d y)
  rw [ribSide,ribSide,real_inner_smul_left,real_inner_smul_right,inner_coordinates]
  change ‖ribPlaneNormal h d x‖⁻¹ * (‖ribPlaneNormal h d y‖⁻¹ *
    ((ribVector h d).ofLp ⨯₃ (ribPlaneNormal h d x).ofLp ⬝ᵥ
      (ribVector h d).ofLp ⨯₃ (ribPlaneNormal h d y).ofLp)) = _
  rw [cross_dot_cross,rib_perpendicular,zero_mul,sub_zero,← inner_coordinates,
    real_inner_self_eq_norm_sq,← inner_coordinates,InnerProductGeometry.cos_angle]
  field_simp

private theorem normal_cross (h : ℝ) (d : Point) (x y : ℝ) :
    (ribPlaneNormal h d x).ofLp ⨯₃ (ribPlaneNormal h d y).ofLp =
      (h*sin (y-x)) • (ribVector h d).ofLp := by
  ext i
  fin_cases i
  · change h*sin x*(-proj y d)-(-proj x d)*(h*sin y) = h*sin (y-x)*d.1
    rw [sin_sub]; unfold proj; ring
  · change (-proj x d)*(h*cos y)-h*cos x*(-proj y d) = h*sin (y-x)*d.2
    rw [sin_sub]; unfold proj; ring
  · change h*cos x*(h*sin y)-h*sin x*(h*cos y) = h*sin (y-x)*h
    rw [sin_sub]; ring

private theorem ribSide_support (hh : 0 < h) (d : Point) (x y : ℝ) (hxy : x < y)
    (gap : y-x < π) : 0 < ⟪ribPlaneNormal h d y,ribSide h d x⟫ := by
  rw [ribSide,real_inner_smul_right,inner_coordinates]
  change 0 < ‖ribPlaneNormal h d x‖⁻¹ * ((ribPlaneNormal h d y).ofLp ⬝ᵥ
    (ribVector h d).ofLp ⨯₃ (ribPlaneNormal h d x).ofLp)
  rw [triple_product_permutation,normal_cross,dotProduct_smul,smul_eq_mul,← inner_coordinates,
    real_inner_self_eq_norm_sq]
  have hr : ribVector h d ≠ 0 := by
    intro e
    exact hh.ne' (congrArg (fun v : Spec.Space => v 2) e)
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (ribPlaneNormal_ne_zero hh d x)))
    (mul_pos (mul_pos hh (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) gap))
      (sq_pos_of_pos (norm_pos_iff.mpr hr)))

private theorem ribSide_support_reverse (hh : 0 < h) (d : Point) (x y : ℝ) (hxy : x < y)
    (gap : y-x < π) : ⟪ribPlaneNormal h d x,ribSide h d y⟫ < 0 := by
  rw [ribSide,real_inner_smul_right,inner_coordinates]
  change ‖ribPlaneNormal h d y‖⁻¹ * ((ribPlaneNormal h d x).ofLp ⬝ᵥ
    (ribVector h d).ofLp ⨯₃ (ribPlaneNormal h d y).ofLp) < 0
  rw [triple_product_permutation,← cross_anticomm (ribPlaneNormal h d x).ofLp,
    dotProduct_neg,normal_cross,dotProduct_smul,smul_eq_mul,← inner_coordinates,
    real_inner_self_eq_norm_sq]
  have hr : ribVector h d ≠ 0 := by
    intro e
    exact hh.ne' (congrArg (fun v : Spec.Space => v 2) e)
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (ribPlaneNormal_ne_zero hh d y)))
    (neg_neg_of_pos (mul_pos (mul_pos hh (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) gap))
      (sq_pos_of_pos (norm_pos_iff.mpr hr))))

private theorem ribSide_frame (hh : 0 < h) (d : Point) (x : ℝ) :
    ribSide h d x = Euclid.xyz (frame x (proj x d / H h (proj x d) * (-tangent x d))
      (H h (proj x d)),h / H h (proj x d) * (-tangent x d)) := by
  let g := proj x d
  let k := tangent x d
  let L := H h g
  have hL : L ≠ 0 := (H_pos hh g).ne'
  have hSq : L^2 = h^2+g^2 := H_sq h g
  have h1 : g*cos x-k*sin x = d.1 := congrArg Prod.fst (point_frame x d)
  have h2 : g*sin x+k*cos x = d.2 := congrArg Prod.snd (point_frame x d)
  rw [ribSide,normal_length]
  ext i
  fin_cases i
  · change L⁻¹*(d.2*(-g)-h*(h*sin x)) = g/L*(-k)*cos x-L*sin x
    rw [← h2]
    field_simp
    linear_combination sin x * hSq
  · change L⁻¹*(h*(h*cos x)-d.1*(-g)) = g/L*(-k)*sin x+L*cos x
    rw [← h1]
    field_simp
    linear_combination -cos x * hSq
  · change L⁻¹*(d.1*(h*sin x)-d.2*(h*cos x)) = h/L*(-k)
    rw [← h1,← h2]
    field_simp
    linear_combination -k * sin_sq_add_cos_sq x

private def quarterTurn (p : Point) : Point := (-p.2,p.1)

private theorem planar_decompose (r p : Point) (hr : r ≠ 0) :
    ∃ a b : ℝ, p = a • r + b • quarterTurn r := by
  let D := FanMotion.sq r
  have hn : D ≠ 0 := fun e => hr (sq_zero.mp e)
  refine ⟨(r.1*p.1+r.2*p.2)/D,(r.1*p.2-r.2*p.1)/D,?_⟩
  apply Prod.ext
  · change p.1 = (r.1*p.1+r.2*p.2)/D*r.1+(r.1*p.2-r.2*p.1)/D*(-r.2)
    field_simp
    dsimp [D,FanMotion.sq]
    ring
  · change p.2 = (r.1*p.1+r.2*p.2)/D*r.2+(r.1*p.2-r.2*p.1)/D*r.1
    field_simp
    dsimp [D,FanMotion.sq]
    ring

def ribChart (h : ℝ) (b d : Point) (θ x : ℝ) (p : Point) : Space :=
  onPlane h (proj x d) x b (twist b θ x p)

private theorem ribChart_expand (hh : 0 < h) {b d r p : Point} {θ x a v : ℝ}
    (fixed : ribChart h b d θ x r = lift h (b+d))
    (decomp : p-b = a • (r-b) + v • quarterTurn (r-b)) :
    Euclid.xyz (ribChart h b d θ x p-lift 0 b) = a • ribVector h d + v • ribSide h d x := by
  let g := proj x d
  let k := tangent x d
  let L := H h g
  have hL : L ≠ 0 := (H_pos hh g).ne'
  have hproj : proj x (b+d-b) = g := by rw [add_sub_cancel_left]
  have developed := onPlane_injective hh g x b
    (fixed.trans (onPlane_rib hh (b := b) hproj).symm)
  change b+frame x (proj θ (r-b)) (tangent θ (r-b)) = b+frame x L (tangent x (b+d-b)) at developed
  rw [add_sub_cancel_left] at developed
  have eqFrame := add_left_cancel developed
  have hr : proj θ (r-b) = L := by
    simpa [frame_proj] using congrArg (proj x) eqFrame
  have ht : tangent θ (r-b) = k := by
    simpa [tangent_frame,k] using congrArg (tangent x) eqFrame
  have rotateProj (q : Point) : proj θ (quarterTurn q) = -tangent θ q := by
    simp [proj,tangent,quarterTurn,cos_add_pi_div_two,sin_add_pi_div_two]
  have rotateTan (q : Point) : tangent θ (quarterTurn q) = proj θ q := by
    simp [proj,tangent,quarterTurn,cos_add_pi_div_two,sin_add_pi_div_two,add_comm]
  have pProj : proj θ (p-b) = a*L+v*(-k) := by
    rw [decomp,proj_linear,rotateProj,hr,ht]
  have pTan : tangent θ (p-b) = a*k+v*L := by
    rw [decomp,tangent_linear,rotateTan,hr,ht]
  have eval : ribChart h b d θ x p-lift 0 b =
      (frame x (g/L*(a*L+v*(-k))) (a*k+v*L), h/L*(a*L+v*(-k))) := by
    simp only [ribChart,twist,onPlane,add_sub_cancel_left,pProj,pTan,frame_proj,tangent_frame,
      sub_self,cos_zero,sin_zero,mul_one,mul_zero,zero_add,add_zero]
    ext <;> simp [lift,g,L]
  rw [eval,ribSide_frame hh]
  have h1 : g*cos x-k*sin x = d.1 := congrArg Prod.fst (point_frame x d)
  have h2 : g*sin x+k*cos x = d.2 := congrArg Prod.snd (point_frame x d)
  ext i
  fin_cases i
  · change g/L*(a*L+v*(-k))*cos x-(a*k+v*L)*sin x = a*d.1+v*(g/L*(-k)*cos x-L*sin x)
    rw [← h1]; field_simp; ring
  · change g/L*(a*L+v*(-k))*sin x+(a*k+v*L)*cos x = a*d.2+v*(g/L*(-k)*sin x+L*cos x)
    rw [← h2]; field_simp; ring
  · change h/L*(a*L+v*(-k)) = a*h+v*(h/L*(-k))
    field_simp

/-- Both sweep directions open the hinge when the original points lie
inside the two supporting halfspaces. -/
theorem ribChart_distances (hh : 0 < h) {b d r p q : Point} {l y : ℝ}
    (hly : l < y) (gap : y-l < π) (θ : ℝ → ℝ)
    (fixed : ∀ x ∈ Icc l y, ribChart h b d (θ x) x r = lift h (b+d))
    (hp : ⟪ribPlaneNormal h d y, Euclid.xyz (ribChart h b d (θ l) l p-lift 0 b)⟫ ≤ 0)
    (hq : ⟪ribPlaneNormal h d l, Euclid.xyz (ribChart h b d (θ y) y q-lift 0 b)⟫ ≤ 0) :
    MonotoneOn (fun x => square (ribChart h b d (θ x) x p-ribChart h b d (θ y) y q)) (Icc l y) ∧
    AntitoneOn (fun x => square (ribChart h b d (θ l) l p-ribChart h b d (θ x) x q)) (Icc l y) := by
  have hr : r-b ≠ 0 := by
    intro e
    have e' := sub_eq_zero.mp e
    have hf := fixed l ⟨le_rfl,hly.le⟩
    rw [e',ribChart,twist_center,onPlane_pivot] at hf
    exact hh.ne' ((congrArg Prod.snd hf).symm)
  obtain ⟨a,v,hP⟩ := planar_decompose (r-b) (p-b) hr
  obtain ⟨c,w,hQ⟩ := planar_decompose (r-b) (q-b) hr
  have axis (x : ℝ) : ⟪ribPlaneNormal h d x,ribVector h d⟫ = 0 := by
    rw [real_inner_comm,inner_coordinates,rib_perpendicular]
  rw [ribChart_expand hh (fixed l ⟨le_rfl,hly.le⟩) hP,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,axis,mul_zero,zero_add] at hp
  rw [ribChart_expand hh (fixed y ⟨hly.le,le_rfl⟩) hQ,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,axis,mul_zero,zero_add] at hq
  have hv : v ≤ 0 := nonpos_of_mul_nonpos_left hp (ribSide_support hh d l y hly gap)
  have hw : 0 ≤ w := nonneg_of_mul_nonpos_left hq (ribSide_support_reverse hh d l y hly gap)
  let D := ‖ribVector h d‖^2
  have hD : 0 ≤ -(2*v*w)*D := by
    exact mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hv) hw)) (sq_nonneg _)
  have sideNorm (x : ℝ) : ‖ribSide h d x‖^2 = D := by
    rw [← real_inner_self_eq_norm_sq,ribSide_inner hh,
      InnerProductGeometry.angle_self (ribPlaneNormal_ne_zero hh d x),cos_zero,mul_one]
  have formula (s t : ℝ) (hs : s ∈ Icc l y) (ht : t ∈ Icc l y) :
      square (ribChart h b d (θ s) s p-ribChart h b d (θ t) t q) =
        D*((a-c)^2+v^2+w^2) - 2*v*w*D*
          cos (InnerProductGeometry.angle (ribPlaneNormal h d s) (ribPlaneNormal h d t)) := by
    rw [← Euclid.xyz_sq,← Euclid.xyz_sub,
      ← sub_sub_sub_cancel_right (Euclid.xyz (ribChart h b d (θ s) s p))
        (Euclid.xyz (ribChart h b d (θ t) t q)) (Euclid.xyz (lift 0 b)),
      Euclid.xyz_sub,Euclid.xyz_sub,ribChart_expand hh (fixed s hs) hP,
      ribChart_expand hh (fixed t ht) hQ]
    rw [show a • ribVector h d + v • ribSide h d s -
        (c • ribVector h d + w • ribSide h d t) =
        (a-c) • ribVector h d + (v • ribSide h d s - w • ribSide h d t) by
      rw [sub_smul]; abel]
    rw [norm_add_sq_real,norm_sub_sq_real]
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,ribSide_axis,mul_zero,sub_zero,
      add_zero,sideNorm,ribSide_inner hh]
    unfold D
    ring
  constructor
  · intro s hs t ht hst
    change square (ribChart h b d (θ s) s p-ribChart h b d (θ y) y q) ≤
      square (ribChart h b d (θ t) t p-ribChart h b d (θ y) y q)
    rw [formula s y hs ⟨hly.le,le_rfl⟩,formula t y ht ⟨hly.le,le_rfl⟩]
    have he := ribPlaneNormal_angle_antitone hh d gap hs ht hst
    have hc := strictAntiOn_cos.antitoneOn
      ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩ he
    linarith only [mul_le_mul_of_nonneg_left hc hD]
  · intro s hs t ht hst
    change square (ribChart h b d (θ l) l p-ribChart h b d (θ t) t q) ≤
      square (ribChart h b d (θ l) l p-ribChart h b d (θ s) s q)
    rw [formula l t ⟨le_rfl,hly.le⟩ ht,formula l s ⟨le_rfl,hly.le⟩ hs]
    have he := ribPlaneNormal_angle_monotone hh d gap hs ht hst
    have hc := strictAntiOn_cos.antitoneOn
      ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩ he
    linarith only [mul_le_mul_of_nonneg_left hc hD]

theorem ribNormal_support {B A : Set Point} {a b : Point} {p : Space}
    (hh : 0 < h) (hb : Supports B x b) (ha : Supports A x a) (hp : p ∈ hull B A h) :
    ⟪ribPlaneNormal h (a-b) x,Euclid.xyz (p-lift 0 b)⟫ ≤ 0 := by
  rw [inner_coordinates]
  change ![h*cos x,h*sin x,-proj x (a-b)] ⬝ᵥ ![p.1.1-b.1,p.1.2-b.2,p.2-0] ≤ 0
  rw [Matrix.vec3_dotProduct]
  change h*cos x*(p.1.1-b.1)+h*sin x*(p.1.2-b.2)+(-proj x (a-b))*(p.2-0) ≤ 0
  have bound := hull_support_bound hh hb ha hp
  have eq : proj x (a-b)*(p.2/h)*h = proj x (a-b)*p.2 := by field_simp
  change cos x*(p.1.1-b.1)+sin x*(p.1.2-b.2) ≤ _ at bound
  linear_combination h*bound + eq

end Prismatoid.Bloom
