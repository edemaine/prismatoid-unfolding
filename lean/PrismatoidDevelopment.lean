import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Angle and offset calculations for a prismatoid at an arbitrary positive
height. The support difference g is continuous. On a gap between events
it is the projection of a fixed difference of support vertices (a,b).
-/

noncomputable section

namespace Prismatoid.Development

open Real Set MeasureTheory

def H (h v : ℝ) : ℝ := √(h^2 + v^2)
def offset (h v : ℝ) : ℝ := H h v - v
def rate (h v : ℝ) : ℝ := v / H h v

variable {h : ℝ}

theorem H_sq (h v : ℝ) : H h v ^ 2 = h^2 + v^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg h) (sq_nonneg v))

theorem H_pos (hh : 0 < h) (v : ℝ) : 0 < H h v :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg v))

theorem H_bounds (hh : 0 < h) (v : ℝ) : -H h v < v ∧ v < H h v := by
  have hs : v ^ 2 < H h v ^ 2 := by linarith [H_sq h v, sq_pos_of_pos hh]
  have hp := H_pos hh v
  constructor <;> nlinarith

theorem offset_pos (hh : 0 < h) (v : ℝ) : 0 < offset h v :=
  sub_pos.mpr (H_bounds hh v).2

theorem rate_bounds (hh : 0 < h) (v : ℝ) : -1 < rate h v ∧ rate h v < 1 := by
  unfold rate
  rw [lt_div_iff₀ (H_pos hh v), div_lt_iff₀ (H_pos hh v), one_mul, neg_one_mul]
  exact H_bounds hh v

theorem H_deriv (hh : 0 < h) (v : ℝ) : HasDerivAt (H h) (rate h v) v := by
  have hp : 0 < h^2 + v^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg v)
  have hd := (((hasDerivAt_id' v).pow 2).const_add (h^2)).sqrt hp.ne'
  unfold rate H
  convert hd using 1
  simp only [Pi.pow_apply]
  ring

theorem rate_deriv (hh : 0 < h) (v : ℝ) :
    HasDerivAt (rate h) (h^2 / H h v ^ 3) v := by
  have hH := H_pos hh v
  have hd := (hasDerivAt_id' v).div (H_deriv hh v) hH.ne'
  unfold rate
  convert hd using 1
  unfold rate
  field_simp
  linarith [H_sq h v]

theorem rate_mono (hh : 0 < h) : StrictMono (rate h) :=
  strictMono_of_hasDerivAt_pos (rate_deriv hh)
    (fun v => div_pos (sq_pos_of_pos hh) (pow_pos (H_pos hh v) 3))

theorem rate_cont (hh : 0 < h) : Continuous (rate h) :=
  continuous_iff_continuousAt.mpr fun v => (rate_deriv hh v).continuousAt

theorem rate_odd (h v : ℝ) : rate h (-v) = -rate h v := by
  unfold rate H
  rw [neg_sq, neg_div]

theorem offset_anti (hh : 0 < h) : StrictAnti (offset h) :=
  strictAnti_of_hasDerivAt_neg (f' := fun v => rate h v - 1)
    (fun v => (H_deriv hh v).sub (hasDerivAt_id' v))
    (fun v => sub_neg.mpr (rate_bounds hh v).2)

/- Scalar contradiction in the ordered-arcs proof. Here d₁,d₂ are
the excesses at t and s in the two proposed maximizing directions. -/
theorem arc_obstruction (hh : 0 < h) {t s x y d₁ d₂ : ℝ}
    (ht : 0 < t) (hts : t < s)
    (h1 : d₁ = t * offset h x) (h2 : s * offset h y ≤ d₂)
    (hmax1 : d₂ + (s - t) * y ≤ d₁)
    (hmax2 : d₁ - (s - t) * x ≤ d₂) : False := by
  have hy : y ≤ x := by
    by_contra! hc
    linarith [mul_pos (sub_pos.mpr hts) (sub_pos.mpr hc)]
  have ho := mul_le_mul_of_nonneg_left ((offset_anti hh).antitone hy) ht.le
  have hp := mul_pos (sub_pos.mpr hts) (H_pos hh y)
  unfold offset at h1 h2 ho
  linarith

def gap (a b x : ℝ) : ℝ := a * cos x + b * sin x
def tang (a b x : ℝ) : ℝ := -a * sin x + b * cos x
def tilt (h a b x : ℝ) : ℝ := arctan (tang a b x / H h (gap a b x))
def bearing (h a b x : ℝ) : ℝ := x + tilt h a b x

theorem gap_deriv (a b x : ℝ) : HasDerivAt (gap a b) (tang a b x) x := by
  unfold gap tang
  convert ((hasDerivAt_cos x).const_mul a).add ((hasDerivAt_sin x).const_mul b) using 1
  ring

theorem tang_deriv (a b x : ℝ) : HasDerivAt (tang a b) (-gap a b x) x := by
  unfold gap tang
  convert ((hasDerivAt_sin x).const_mul (-a)).add ((hasDerivAt_cos x).const_mul b) using 1
  ring

private theorem tilt_algebra {g q H : ℝ} (hp : 0 < H) :
    1 / (1 + (q / H)^2) * ((-g * H - q * (g / H * q)) / H^2) = -(g / H) := by
  have hs : 0 < 1 + (q / H)^2 := by nlinarith [sq_nonneg (q / H)]
  have ht : 0 < H^2 + q^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg q)
  field_simp
  ring

theorem tilt_deriv (hh : 0 < h) (a b x : ℝ) :
    HasDerivAt (tilt h a b) (-rate h (gap a b x)) x := by
  have hp := H_pos hh (gap a b x)
  have hd := (H_deriv hh (gap a b x)).comp x (gap_deriv a b x)
  have hd' := ((tang_deriv a b x).div hd hp.ne').arctan
  unfold tilt rate
  convert hd' using 1
  · rfl
  · exact (tilt_algebra (g := gap a b x) (q := tang a b x) hp).symm

theorem bearing_deriv (hh : 0 < h) (a b x : ℝ) :
    HasDerivAt (bearing h a b) (1 - rate h (gap a b x)) x := by
  rw [sub_eq_add_neg]
  exact (hasDerivAt_id' x).add (tilt_deriv hh a b x)

theorem bearing_mono (hh : 0 < h) (a b : ℝ) : StrictMono (bearing h a b) :=
  strictMono_of_hasDerivAt_pos (bearing_deriv hh a b)
    (fun x => sub_pos.mpr (rate_bounds hh (gap a b x)).2)

theorem gap_cont (a b : ℝ) : Continuous (gap a b) :=
  continuous_iff_continuousAt.mpr fun x => (gap_deriv a b x).continuousAt

def turn (h : ℝ) (g : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, rate h (g t)

variable {g g' : ℝ → ℝ} {x y : ℝ}

theorem turn_reverse (h : ℝ) (g : ℝ → ℝ) (x y : ℝ) :
    turn h g y x = -turn h g x y := intervalIntegral.integral_symm x y

theorem turn_add (hh : 0 < h) (hg : Continuous g) (x y z : ℝ) :
    turn h g x y + turn h g y z = turn h g x z := by
  have hc : Continuous (fun t => rate h (g t)) := (rate_cont hh).comp hg
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable x y) (hc.intervalIntegrable y z)

theorem turn_contraction (hh : 0 < h) (hg : Continuous g) (hxy : x < y) :
    -(y - x) < turn h g x y ∧ turn h g x y < y - x := by
  have hc : Continuous (fun t => rate h (g t)) := (rate_cont hh).comp hg
  have lo : (∫ _t in x..y, (-1 : ℝ)) < turn h g x y :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hxy continuousOn_const hc.continuousOn (fun t _ => (rate_bounds hh (g t)).1.le)
      ⟨x, left_mem_Icc.mpr hxy.le, (rate_bounds hh (g x)).1⟩
  have hi : turn h g x y < (∫ _t in x..y, (1 : ℝ)) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hxy hc.continuousOn continuousOn_const (fun t _ => (rate_bounds hh (g t)).2.le)
      ⟨x, left_mem_Icc.mpr hxy.le, (rate_bounds hh (g x)).2⟩
  simpa [intervalIntegral.integral_const, smul_eq_mul] using And.intro lo hi

theorem turn_fixed_pair (hh : 0 < h) (a b x y : ℝ) :
    bearing h a b y - bearing h a b x = y - x - turn h (gap a b) x y := by
  have hc : Continuous (fun t => rate h (gap a b t)) :=
    (rate_cont hh).comp (gap_cont a b)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x) (b := y) (f := tilt h a b) (f' := fun t => -rate h (gap a b t))
    (fun t _ => tilt_deriv hh a b t) (hc.neg.intervalIntegrable x y)
  rw [intervalIntegral.integral_neg] at he
  unfold bearing turn
  linarith

theorem turn_compare (hh : 0 < h) (hg : Continuous g) (hg' : Continuous g')
    (hxy : x ≤ y) (hb : ∀ t ∈ Icc x y, g t ≤ g' t) :
    turn h g x y ≤ turn h g' x y := by
  have hc : Continuous (fun t => rate h (g t)) := (rate_cont hh).comp hg
  have hc' : Continuous (fun t => rate h (g' t)) := (rate_cont hh).comp hg'
  exact intervalIntegral.integral_mono_on hxy (hc.intervalIntegrable x y)
    (hc'.intervalIntegrable x y) (fun t ht => (rate_mono hh).monotone (hb t ht))

theorem turn_equality (hh : 0 < h) (hg : Continuous g) (hg' : Continuous g')
    (hxy : x < y) (hb : ∀ t ∈ Icc x y, g t ≤ g' t)
    (heq : turn h g x y = turn h g' x y) : ∀ t ∈ Icc x y, g t = g' t := by
  intro w hw
  by_contra hne
  have hc : Continuous (fun t => rate h (g t)) := (rate_cont hh).comp hg
  have hc' : Continuous (fun t => rate h (g' t)) := (rate_cont hh).comp hg'
  have hlt : turn h g x y < turn h g' x y :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hxy hc.continuousOn hc'.continuousOn
      (fun t ht => (rate_mono hh).monotone (hb t (Ioc_subset_Icc_self ht)))
      ⟨w, hw, rate_mono hh (lt_of_le_of_ne (hb w hw) hne)⟩
  exact hlt.ne heq

/- With x an exposing direction and y the actual root, the developed
rib angle agrees with a native one at an intermediate direction s.
The two equality statements control boundary contacts. -/
theorem fan_envelope (hh : 0 < h) (a b : ℝ) (hg : Continuous g)
    (active : g x = gap a b x) (hb : ∀ t ∈ uIcc x y, gap a b t ≤ g t) :
    ∃ s ∈ uIcc x y, bearing h a b s = bearing h a b x + (y - x - turn h g x y) ∧
      (s = x → y = x) ∧ (s = y → ∀ t ∈ uIcc x y, gap a b t = g t) := by
  have hc : Continuous (bearing h a b) := continuous_iff_continuousAt.mpr
    fun t => (bearing_deriv hh a b t).continuousAt
  have he := turn_fixed_pair hh a b x y
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · rw [uIcc_of_le hxy.le] at hb ⊢
    have h1 := (turn_contraction hh hg hxy).2
    have h2 := turn_compare hh (gap_cont a b) hg hxy.le hb
    obtain ⟨s, hs, eq⟩ := intermediate_value_Icc hxy.le hc.continuousOn
      (show bearing h a b x + (y - x - turn h g x y) ∈
        Icc (bearing h a b x) (bearing h a b y) from ⟨by linarith, by linarith⟩)
    refine ⟨s, hs, eq, ?_, ?_⟩
    · intro h
      rw [h] at eq
      linarith
    · intro hs'
      rw [hs'] at eq
      exact turn_equality hh (gap_cont a b) hg hxy hb (by linarith)
  · subst y
    exact ⟨x, by simp, by simp [turn], by simp, by simpa using active.symm⟩
  · rw [uIcc_of_ge hyx.le] at hb ⊢
    have h1 := (turn_contraction hh hg hyx).2
    have h2 := turn_compare hh (gap_cont a b) hg hyx.le hb
    have eg := turn_reverse h g y x
    have eb := turn_reverse h (gap a b) y x
    obtain ⟨s, hs, eq⟩ := intermediate_value_Icc hyx.le hc.continuousOn
      (show bearing h a b x + (y - x - turn h g x y) ∈
        Icc (bearing h a b y) (bearing h a b x) from ⟨by linarith, by linarith⟩)
    refine ⟨s, hs, eq, ?_, ?_⟩
    · intro h
      rw [h] at eq
      linarith
    · intro hs'
      rw [hs'] at eq
      exact turn_equality hh (gap_cont a b) hg hyx hb (by linarith)

/- Cartesian form of the fan envelope. The bottom pivot is the
origin and (a,b) is the horizontal difference of the two support points. -/
def ribLength (h a b : ℝ) := √(h^2+a^2+b^2)

def spoke (h a b θ : ℝ) :=
  (ribLength h a b * cos θ, ribLength h a b * sin θ)

def nativeTip (h a b θ : ℝ) :=
  (a + offset h (gap a b θ) * cos θ, b + offset h (gap a b θ) * sin θ)

theorem gap_tang_sq (a b x : ℝ) : gap a b x ^ 2 + tang a b x ^ 2 = a^2+b^2 := by
  unfold gap tang
  linarith only [congrArg (fun s => (a^2+b^2)*s) (sin_sq_add_cos_sq x)]

theorem rib_tilt (hh : 0 < h) (a b x : ℝ) :
    ribLength h a b * cos (tilt h a b x) = H h (gap a b x) ∧
    ribLength h a b * sin (tilt h a b x) = tang a b x := by
  let g := gap a b x
  let q := tang a b x
  have hH := H_pos hh g
  have hL : 0 ≤ ribLength h a b := Real.sqrt_nonneg _
  have hsq : ribLength h a b ^ 2 = h^2+a^2+b^2 :=
    Real.sq_sqrt (by positivity)
  have hs : 0 < 1 + (q/H h g)^2 := by positivity
  have he : ribLength h a b = H h g * √(1+(q/H h g)^2) := by
    have h2 : ribLength h a b ^ 2 = (H h g * √(1+(q/H h g)^2))^2 := by
      rw [mul_pow,Real.sq_sqrt hs.le,mul_add,mul_one,
        ← mul_pow,mul_div_cancel₀ _ hH.ne',hsq,H_sq]
      unfold g q
      linarith [gap_tang_sq a b x]
    have hpos := mul_pos hH (Real.sqrt_pos.mpr hs)
    nlinarith
  change ribLength h a b * cos (arctan (q / H h g)) = H h g ∧
    ribLength h a b * sin (arctan (q / H h g)) = q
  rw [he,cos_arctan,sin_arctan]
  have hp := Real.sqrt_pos.mpr hs
  constructor <;> field_simp

theorem rib_frame (hh : 0 < h) (a b x ψ : ℝ) :
    spoke h a b (ψ + tilt h a b x) =
    (H h (gap a b x)*cos ψ - tang a b x*sin ψ,
      H h (gap a b x)*sin ψ + tang a b x*cos ψ) := by
  obtain ⟨hc,hs⟩ := rib_tilt hh a b x
  unfold spoke
  rw [cos_add,sin_add,← hc,← hs]
  apply Prod.ext <;> dsimp <;> ring

theorem native_rib (hh : 0 < h) (a b x : ℝ) :
    spoke h a b (bearing h a b x) = nativeTip h a b x := by
  unfold bearing nativeTip offset
  rw [rib_frame hh]
  generalize H h (gap a b x) = R
  unfold tang gap
  apply Prod.ext
  · simp only
    linarith only [congrArg (fun s => a*s) (sin_sq_add_cos_sq x)]
  · simp only
    linarith only [congrArg (fun s => b*s) (sin_sq_add_cos_sq x)]

/-- Place a rib in the frame reached by developing from y to x.
Its endpoint is a native tip for the same support pair at some
intermediate angle. The equality statements govern contact at a ray. -/
theorem fan_tip (hh : 0 < h) (a b : ℝ) (hg : Continuous g)
    (active : g x = gap a b x) (hb : ∀ t ∈ uIcc x y, gap a b t ≤ g t) :
    ∃ s ∈ uIcc x y, spoke h a b (y + turn h g y x + tilt h a b x) = nativeTip h a b s ∧
      (s = x → y = x) ∧ (s = y → ∀ t ∈ uIcc x y, gap a b t = g t) := by
  obtain ⟨s,hs,he,hx,hy⟩ := fan_envelope hh a b hg active hb
  refine ⟨s,hs,?_,hx,hy⟩
  rw [← native_rib hh, he, turn_reverse h g x y]
  unfold bearing
  exact congrArg (spoke h a b) (by ring)

theorem projection_in_frame (a b x y : ℝ) :
    gap a b y = gap a b x * cos (y-x) + tang a b x * sin (y-x) := by
  unfold gap tang
  rw [cos_sub, sin_sub]
  calc
    _ = (a * cos y + b * sin y) * (sin x ^ 2 + cos x ^ 2) := by
      rw [sin_sq_add_cos_sq, mul_one]
    _ = _ := by ring

/- The sign of a support difference in an event gap can be determined
from the two endpoint tests, with no evaluation of an integral. -/
theorem interpolate (a b : ℝ) {t : ℝ} (hxt : x ≤ t) (hty : t ≤ y)
    (hxy : x < y) (hwidth : y - x < π)
    (hleft : gap a b x < 0) (hright : gap a b y < 0) : gap a b t < 0 := by
  have hid : gap a b t * sin (y-x) =
      gap a b x * sin (y-t) + gap a b y * sin (t-x) := by
    unfold gap
    rw [sin_sub, sin_sub, sin_sub]
    ring
  rcases hty.eq_or_lt with e | e
  · exact e.symm ▸ hright
  have hl := sin_pos_of_pos_of_lt_pi (sub_pos.mpr e) (by linarith)
  have hr := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hxt) (by linarith)
  apply neg_of_mul_neg_left _ (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) hwidth).le
  rw [hid]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hleft hl)
    (mul_nonpos_of_nonpos_of_nonneg hright.le hr)

/- The first zero uses the incoming support pair, even at an event. -/
theorem positive_tangent (a b : ℝ) (hxy : x < y) (hwidth : y - x < π)
    (hneg : gap a b x < 0) (hz : gap a b y = 0) : 0 < tang a b y := by
  rw [projection_in_frame a b y x, hz, zero_mul, zero_add,
    ← neg_sub y x, sin_neg, mul_neg] at hneg
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) hwidth
  by_contra! hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hn hp.le]

theorem tangent_gap (a b : ℝ) (hz : gap a b x = 0) (hq : 0 < tang a b x)
    (hxy : x < y) (hwidth : y - x < π) : 0 < gap a b y := by
  rw [projection_in_frame a b x y, hz, zero_mul, zero_add]
  exact mul_pos hq (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) hwidth)

theorem turn_negative (hh : 0 < h) (hg : Continuous g) (hxy : x < y)
    (hn : ∀ t ∈ Icc x y, g t ≤ 0) (hs : g x < 0) :
    turn h g x y < 0 := by
  have hc : Continuous (fun t => rate h (g t)) := (rate_cont hh).comp hg
  have hz : rate h 0 = 0 := by simp [rate]
  have hlt : turn h g x y < (∫ _t in x..y, (0 : ℝ)) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hxy hc.continuousOn continuousOn_const
      (fun t ht => ((rate_mono hh).monotone (hn t (Ioc_subset_Icc_self ht))).trans hz.le)
      ⟨x, left_mem_Icc.mpr hxy.le, (rate_mono hh hs).trans_eq hz⟩
  simpa using hlt

private theorem symmetric_gap (a b y t : ℝ) :
    gap a b t + gap a b (y-t) = 2 * gap a b (y/2) * cos (t-y/2) := by
  unfold gap
  rw [show a * cos t + b * sin t + (a * cos (y - t) + b * sin (y - t)) =
      a * (cos t + cos (y - t)) + b * (sin t + sin (y - t)) by ring,
    cos_add_cos, sin_add_sin, show (t + (y-t))/2 = y/2 by ring,
    show (t - (y-t))/2 = t-y/2 by ring]
  ring

/- On a mixed adjacent pair, the record comparison gives the sign
of the net turn even when the gap changes sign inside the interval. -/
theorem adjacent_turn (hh : 0 < h) (a b : ℝ) (hy : 0 < y) (hπ : y < π)
    (hends : gap a b 0 + gap a b y ≤ 0) : turn h (gap a b) 0 y ≤ 0 := by
  have mid : gap a b (y/2) ≤ 0 := by
    have he := symmetric_gap a b y 0
    rw [sub_zero, zero_sub, cos_neg] at he
    have hp : 0 < cos (y/2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    by_contra! h
    linarith [mul_pos h hp]
  let F := fun t => rate h (gap a b t)
  have hc : Continuous F := (rate_cont hh).comp (gap_cont a b)
  have hr : Continuous (fun t => F (y-t)) := hc.comp (continuous_const.sub continuous_id)
  have hle : (∫ t in (0 : ℝ)..y, F (y-t)) ≤ ∫ t in (0 : ℝ)..y, -F t := by
    apply intervalIntegral.integral_mono_on hy.le (hr.intervalIntegrable 0 y)
      (hc.neg.intervalIntegrable 0 y)
    intro t ht
    have hcos : 0 ≤ cos (t-y/2) := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [ht.1]) (by linarith [ht.2])
    unfold F
    rw [Pi.neg_apply, ← rate_odd]
    apply (rate_mono hh).monotone
    linarith [symmetric_gap a b y t, mul_nonpos_of_nonpos_of_nonneg mid hcos]
  rw [intervalIntegral.integral_comp_sub_left F y, sub_self, sub_zero,
    intervalIntegral.integral_neg] at hle
  change (∫ t in (0 : ℝ)..y, F t) ≤ 0
  linarith

end Prismatoid.Development
