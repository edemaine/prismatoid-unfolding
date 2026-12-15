import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The marked-edge argument in petal-unfolding.tex. P is the largest
protrusion over marked edges. An unmarked edge of protrusion p lies
between two marked edges at L,R. The same opposite vertex is exposed
throughout this interval. q is the tangential coordinate of a point
of the unmarked edge relative to that vertex.
-/

noncomputable section

namespace Prismatoid.Petals

open Real

def U (h p : ℝ) := √(h^2+p^2)+p

variable {h p P L θ R q φ σ : ℝ}

theorem offset_pos (hh : 0 < h) (p : ℝ) : 0 < U h p := by
  have he := Real.sq_sqrt (show 0 ≤ h^2+p^2 by positivity)
  have hn := Real.sqrt_nonneg (h^2+p^2)
  unfold U
  nlinarith [sq_pos_of_pos hh]

theorem offset_mono (hh : 0 < h) (hp : p ≤ P) : U h p ≤ U h P := by
  have he : (U h p - U h P) * (U h p * U h P + h^2) = 2*(p-P)*U h p*U h P := by
    have ha : U h p ^ 2 = 2*p*U h p+h^2 := by
      unfold U
      linarith only [Real.sq_sqrt (show 0 ≤ h^2+p^2 by positivity)]
    have hb : U h P ^ 2 = 2*P*U h P+h^2 := by
      unfold U
      linarith only [Real.sq_sqrt (show 0 ≤ h^2+P^2 by positivity)]
    linarith only [congrArg (fun z => z*U h P) ha, congrArg (fun z => z*U h p) hb]
  have hp' := offset_pos hh p
  have hP' := offset_pos hh P
  by_contra! hf
  have hl := mul_pos (sub_pos.mpr hf)
    (add_pos (mul_pos hp' hP') (sq_pos_of_pos hh))
  have hr := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (show 2*(p-P) ≤ 0 by linarith) hp'.le) hP'.le
  linarith

theorem scaled_offset (hh : 0 < h) (hp : 0 < p) {c C : ℝ} (hc : 0 ≤ c)
    (hC : c < C) (hle : p*c ≤ P*C) : U h p * c < U h P * C := by
  have he : (√(h^2+p^2)*c)^2 < (√(h^2+P^2)*C)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h1 := mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hC) (sq_pos_of_pos hh)
    have h2 := pow_le_pow_left₀ (mul_nonneg hp.le hc) hle 2
    linarith
  have hl := mul_nonneg (Real.sqrt_nonneg (h^2+P^2)) (hc.trans hC.le)
  have hlt : √(h^2+p^2)*c < √(h^2+P^2)*C := by nlinarith
  unfold U
  linarith

def leftSupport (P p L θ q : ℝ) := p*cos (θ-L)-q*sin (θ-L) ≤ P
def rightSupport (P p θ R q : ℝ) := p*cos (R-θ)+q*sin (R-θ) ≤ P

structure Run (P p L θ R : ℝ) : Prop where
  start : 0 ≤ L
  left : L < θ
  right : θ < R
  width : R-L < π
  near : θ < π/2
  endBounds : ∃ q, leftSupport P p L θ q ∧ rightSupport P p θ R q

namespace Run

theorem interpolate (r : Run P p L θ R) :
    p * sin (R-L) ≤ P * (sin (θ-L) + sin (R-θ)) := by
  obtain ⟨q,hl,hr⟩ := r.endBounds
  unfold leftSupport at hl
  unfold rightSupport at hr
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr r.left) (by linarith [r.width,r.right])
  have ht := sin_pos_of_pos_of_lt_pi (sub_pos.mpr r.right) (by linarith [r.width,r.left])
  rw [show R-L = (θ-L)+(R-θ) by ring,sin_add]
  linarith only [mul_le_mul_of_nonneg_right hl ht.le, mul_le_mul_of_nonneg_right hr hs.le]

theorem positive (r : Run P p L θ R) (hp : P < p) : 0 < P := by
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr r.left) (by linarith [r.width,r.right])
  have ht := sin_pos_of_pos_of_lt_pi (sub_pos.mpr r.right) (by linarith [r.width,r.left])
  have hwide : sin (R-L) ≤ sin (θ-L) + sin (R-θ) := by
    rw [show R-L = (θ-L)+(R-θ) by ring,sin_add]
    linarith only [mul_le_mul_of_nonneg_left (cos_le_one (R-θ)) hs.le,
      mul_le_mul_of_nonneg_left (cos_le_one (θ-L)) ht.le]
  have hn := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (r.left.trans r.right)) r.width
  by_contra! hP
  linarith only [r.interpolate,mul_lt_mul_of_pos_right hp hn,mul_le_mul_of_nonpos_left hwide hP]

theorem lower_bound (r : Run P p L θ R) (hP : 0 < P) (hp : P < p)
    (hφ : 0 ≤ φ) (hQ : θ+φ ≤ π/2) (hb : leftSupport P p L θ q) :
    p*cos (θ+φ)-q*sin (θ+φ) ≤ P*cos φ := by
  have hθ := r.start.trans_lt r.left
  have hw := sub_pos.mpr r.left
  have hs := sin_pos_of_pos_of_lt_pi hw (by linarith [r.width,r.right])
  have ht := sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ θ+φ by linarith) (by linarith [pi_pos])
  have hl := sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ L+φ by linarith [r.start]) (by linarith [pi_pos,r.left])
  have hc := cos_le_cos_of_nonneg_of_le_pi hφ
    (show L+φ ≤ π by linarith [pi_pos,r.left]) (by linarith [r.start])
  have he : sin (θ+φ)*cos (θ-L)-cos (θ+φ)*sin (θ-L) = sin (L+φ) := by
    rw [← sin_sub,show (θ+φ)-(θ-L)=L+φ by ring]
  have hf : sin (θ-L)*cos (L+φ)+cos (θ-L)*sin (L+φ) = sin (θ+φ) := by
    rw [← sin_add,show (θ-L)+(L+φ)=θ+φ by ring]
  unfold leftSupport at hb
  apply le_of_mul_le_mul_right _ hs
  linarith only [mul_le_mul_of_nonneg_right hb ht,congrArg (fun x => p*x) he,
    congrArg (fun x => P*x) hf,mul_le_mul_of_nonneg_right hp.le hl,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cos_le_one (θ-L)) hP.le) hl,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hP.le) hs.le]

/-- Tilt as far as R when R is in the first quadrant. The sine
interpolation estimate becomes strict after projecting. -/
theorem tilted (r : Run P p L θ R) (hP : 0 < P) (hp : 0 < p) (hR : R ≤ π/2) :
    p*cos R < P*cos (R-θ) := by
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr r.left) (by linarith [r.width,r.right])
  have hz := sub_pos.mpr (r.left.trans r.right)
  have h1 := cos_lt_cos_of_nonneg_of_le_pi le_rfl r.width.le hz
  rw [cos_zero] at h1
  have hc : 0 ≤ cos (R-L) := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_pos]) (by linarith [r.start])
  have he : sin (R-L) * cos (R-θ) - sin (R-θ) * cos (R-L) = sin (θ-L) := by
    rw [mul_comm (sin (R-θ)) (cos (R-L)),← sin_sub,show (R-L)-(R-θ) = θ-L by ring]
  have hstrict : (sin (θ-L) + sin (R-θ)) * cos (R-L) < sin (R-L) * cos (R-θ) := by
    linarith only [he, mul_lt_mul_of_pos_left h1 hs]
  have hc' := cos_le_cos_of_nonneg_of_le_pi hz.le (show R ≤ π by linarith [pi_pos])
    (by linarith [r.start])
  have hh := mul_le_mul_of_nonneg_left hc' hp.le
  apply lt_of_le_of_lt hh
  apply lt_of_mul_lt_mul_right _ (sin_pos_of_pos_of_lt_pi hz r.width).le
  linarith only [mul_le_mul_of_nonneg_right r.interpolate hc,mul_lt_mul_of_pos_left hstrict hP]

end Run


/-- A direction for which every point of the bottom edge, and the tip,
lie strictly below the projection $U(P) cos φ$ relative to a. -/
structure Safe (h P p L θ R σ φ : ℝ) : Prop where
  angle : 0 ≤ φ ∧ θ + φ ≤ π/2
  reaches : σ + φ ≤ R
  tip : U h p * cos (θ+φ) < U h P * cos φ
  lower : ∀ q, leftSupport P p L θ q →
    p*cos (θ+φ)-q*sin (θ+φ) < U h P * cos φ

theorem Run.separator (hh : 0 < h) (r : Run P p L θ R) (hp : P < p) (hs : σ ≤ θ) :
    ∃ φ, Safe h P p L θ R σ φ := by
  have hP := r.positive hp
  have hpos := hP.trans hp
  have hθ := r.start.trans_lt r.left
  let φ := min R (π/2) - θ
  have hφ : 0 < φ := sub_pos.mpr (lt_min r.right r.near)
  have hR : θ + φ ≤ R := by
    dsimp [φ]
    linarith [min_le_left R (π/2)]
  have hQ : θ + φ ≤ π/2 := by
    dsimp [φ]
    linarith [min_le_right R (π/2)]
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hQ
  have hc1 := cos_lt_cos_of_nonneg_of_le_pi hφ.le
    (show θ+φ ≤ π by linarith [pi_pos]) (by linarith)
  have hb : p*cos (θ+φ) < P*cos φ := by
    by_cases hle : R ≤ π/2
    · simp only [φ,min_eq_left hle,show θ+(R-θ)=R by ring]
      exact r.tilted hP hpos hle
    · have he : θ+φ = π/2 := by
        dsimp [φ]
        rw [min_eq_right (le_of_not_ge hle)]
        ring
      have hcφ := cos_pos_of_mem_Ioo
        (show φ ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith⟩)
      rw [he,cos_pi_div_two,mul_zero]
      exact mul_pos hP hcφ
  have ho := scaled_offset hh hpos hc hc1 hb.le
  refine ⟨φ, ⟨hφ.le,hQ⟩, by linarith [r.left], ho, ?_⟩
  intro q hq
  have hcφ := cos_pos_of_mem_Ioo
    (show φ ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith⟩)
  have hu : P < U h P := by
    unfold U
    exact lt_add_of_pos_left _ (Real.sqrt_pos.mpr (by positivity))
  exact (r.lower_bound hP hp hφ.le hQ hq).trans_lt (mul_lt_mul_of_pos_right hu hcφ)

end Prismatoid.Petals
