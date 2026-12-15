import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The stopping-direction argument in prismatoid-unfolding.tex.

This is the nonadjacent case. Both neighbors of the original unshared
root are bottom events. Each walk supplies a first bottom angle ξ, a
first upper angle η, and consecutive bottom angles m,R around max(η,π/2).
The functions on the two walks are g(x) and g(-x). The scalar hypotheses
in Side are the record and supporting-line inequalities of Section 6.
-/

noncomputable section

namespace Prismatoid.Stopping

open Real Set

def rev (g : ℝ → ℝ) : ℝ → ℝ := fun x => g (-x)

structure Side (k : ℝ) (g : ℝ → ℝ) where
  ξ : ℝ
  η : ℝ
  q : ℝ
  m : ℝ
  R : ℝ
  first : 0 < ξ ∧ ξ ≤ η ∧ η < π
  record : k ≤ k * cos ξ + q * sin ξ
  bound : ∀ x, 0 ≤ x → x ≤ η → g x ≤ k * cos x + q * sin x
  gap : 0 ≤ m ∧ m ≤ max η (π / 2) ∧ max η (π / 2) < R ∧ R - m < π

def negativeTo (g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, 0 ≤ x → x ≤ a → g x < 0

def arrives (g : ℝ → ℝ) (r : ℝ) : Prop :=
  (∀ x, 0 ≤ x → x < r → g x < 0) ∧ g r ≤ 0

/- In order: first zero through a quarter-turn, ordinary long sweep,
late hinge change, reverse walk, early hinge change. The last quantified
inequality applies even when the entire terminal gap exceeds a quarter-turn. -/
def Stops (g : ℝ → ℝ) (η δ m R : ℝ) : Prop :=
  (∃ r, η < r ∧ r ≤ π / 2 ∧ arrives g r ∧ g r = 0) ∨
  (∃ r, max η (π / 2) ≤ r ∧ r ≤ π ∧ r ≤ η + π / 2 ∧ r < R ∧
    arrives g r ∧ R ≤ 3 * π / 2 ∧ (R - r ≤ π / 2 ∨ g r = 0)) ∨
  (π / 2 < m ∧ m ≤ η ∧ η - m < π / 2 ∧ π / 2 < R - m ∧
    ∀ x, m - π / 2 ≤ x → x ≤ η → g x < 0) ∨
  (δ ≤ π / 2 - η ∧ π / 2 < 2 * π - R ∧ 2 * π - R < π ∧
    ∃ r, δ ≤ r ∧ r ≤ π / 2 ∧ arrives (rev g) r ∧ (r = π / 2 ∨ rev g r = 0)) ∨
  (η < m ∧ m ≤ π / 2 ∧ π / 2 < R - m ∧ π / 2 < m + δ ∧
    m + (2 * π - R) < 3 * π / 2 ∧
    (∀ x, m - π / 2 ≤ x → x ≤ m → g x < 0) ∧
    ∀ a b, m + δ ≤ a → b ≤ m + (2 * π - R) → b - a < π / 2)

variable {g : ℝ → ℝ} {k : ℝ}

theorem first_zero {a b : ℝ} (hc : Continuous g) (ha : 0 ≤ a)
    (neg : negativeTo g a) (fail : ¬negativeTo g b) :
    ∃ r, a < r ∧ r ≤ b ∧ arrives g r ∧ g r = 0 := by
  have cross : ∀ x, 0 ≤ x → 0 ≤ g x → ∃ t ∈ Icc 0 x, g t = 0 := by
    intro x hx h
    exact intermediate_value_Icc hx hc.continuousOn
      (show (0 : ℝ) ∈ Icc (g 0) (g x) from ⟨(neg 0 le_rfl ha).le, h⟩)
  have hn : (Icc 0 b ∩ {x | g x = 0}).Nonempty := by
    by_contra hempty
    apply fail
    intro x hx hxb
    by_contra! h
    obtain ⟨t, ⟨ht, htx⟩, ht0⟩ := cross x hx h
    exact hempty ⟨t, ⟨ht, htx.trans hxb⟩, ht0⟩
  obtain ⟨r, hr, hmin⟩ := (isCompact_Icc.inter_right
    (isClosed_eq hc continuous_const)).exists_isLeast hn
  obtain ⟨⟨hr0, hrb⟩, (he : g r = 0)⟩ := hr
  refine ⟨r, ?_, hrb, ⟨?_, he.le⟩, he⟩
  · by_contra! h
    exact (neg r hr0 h).ne he
  · intro x hx hxr
    by_contra! h
    obtain ⟨t, ⟨ht, htx⟩, ht0⟩ := cross x hx h
    exact (not_lt_of_ge (hmin (show t ∈ Icc 0 b ∩ {x | g x = 0} from
      ⟨⟨ht, htx.trans (hxr.le.trans hrb)⟩, ht0⟩))) (htx.trans_lt hxr)

theorem stop_by {a b : ℝ} (hc : Continuous g) (ha : 0 ≤ a)
    (hab : a ≤ b) (neg : negativeTo g a) :
    ∃ r, a ≤ r ∧ r ≤ b ∧ arrives g r ∧ (r = b ∨ g r = 0) := by
  by_cases h : negativeTo g b
  · exact ⟨b, hab, le_rfl, ⟨fun x hx hxb => h x hx hxb.le, (h b (ha.trans hab) le_rfl).le⟩,
      Or.inl rfl⟩
  obtain ⟨r, hr, hrb, reach, he⟩ := first_zero hc ha neg h
  exact ⟨r, hr.le, hrb, reach, Or.inr he⟩

theorem negative_record (u : Side k g) (hq : u.q < 0) : k < 0 := by
  obtain ⟨h0, h1, h2⟩ := u.first
  by_contra! hk
  have hs := mul_neg_of_neg_of_pos hq (sin_pos_of_pos_of_lt_pi h0 (h1.trans_lt h2))
  have hc := mul_le_mul_of_nonneg_left (cos_le_one u.ξ) hk
  linarith [u.record]

theorem negative_walk (u : Side k g) (v : Side k (rev g))
    (hwidth : u.η + v.η < π) (hsum : u.q + v.q < 0) (hk : k < 0) :
    negativeTo g u.η ∨ negativeTo (rev g) v.η := by
  unfold negativeTo
  by_contra! h
  obtain ⟨⟨x, hx0, hx, hxg⟩, ⟨y, hy0, hy, hyg⟩⟩ := h
  have h1 := hxg.trans (u.bound x hx0 hx)
  have h2 := hyg.trans (v.bound y hy0 hy)
  have hxpos : 0 < x := by
    by_contra! hn
    rw [show x = 0 by linarith, sin_zero, cos_zero] at h1
    linarith
  have hsinx := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
  have hsiny := sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith)
  have hxy : 0 ≤ k * sin (x + y) + (u.q + v.q) * (sin x * sin y) := by
    rw [sin_add]
    linarith [mul_nonneg h1 hsiny, mul_nonneg h2 hsinx]
  have hneg := mul_neg_of_neg_of_pos hk
    (sin_pos_of_pos_of_lt_pi (show 0 < x + y by linarith) (by linarith))
  linarith [mul_nonpos_of_nonpos_of_nonneg hsum.le (mul_nonneg hsinx hsiny)]

/- Multiply by sin ξ. The entire estimate then reduces to the strict
increase of sin from t to t+ξ in the first quadrant. -/
theorem reverse_negative (u : Side k g) (v : Side k (rev g))
    (hk : k < 0) (hsum : u.q + v.q < 0) {t : ℝ} (ht : 0 ≤ t)
    (htv : t ≤ v.η) (htu : t ≤ π / 2 - u.η) : rev g t < 0 := by
  obtain ⟨h0, h1, h2⟩ := u.first
  have hs := sin_pos_of_pos_of_lt_pi h0 (h1.trans_lt h2)
  have hst := sin_nonneg_of_nonneg_of_le_pi ht (htv.trans v.first.2.2.le)
  have hmore : sin t < sin (t + u.ξ) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have hrec : v.q * sin u.ξ ≤ k * cos u.ξ - k := by
    linarith [u.record, mul_neg_of_neg_of_pos hsum hs]
  refine lt_of_le_of_lt (v.bound t ht htv) (neg_of_mul_neg_left ?_ hs.le)
  have hneg := mul_neg_of_neg_of_pos hk (sub_pos.mpr hmore)
  rw [sin_add] at hneg
  linarith [mul_le_mul_of_nonneg_right hrec hst]

theorem directed_stop (hc : Continuous g) (u : Side k g) (v : Side k (rev g))
    (hk : k < 0) (hsum : u.q + v.q < 0) (neg : negativeTo g u.η) :
    Stops g u.η v.η u.m u.R := by
  obtain ⟨hξ, hξη, hηπ⟩ := u.first
  obtain ⟨_, hm, hR, hgap⟩ := u.gap
  have hη : 0 < u.η := hξ.trans_le hξη
  have hp := pi_pos
  let z := max u.η (π / 2)
  have hzη : u.η ≤ z := le_max_left _ _
  have hzQ : π / 2 ≤ z := le_max_right _ _
  change u.m ≤ z at hm
  change z < u.R at hR
  by_cases hz : negativeTo g z
  case neg =>
    obtain ⟨r, hra, hrz, hr, he⟩ := first_zero hc hη.le neg hz
    have hrQ : r ≤ π / 2 := (le_max_iff.mp hrz).resolve_left (not_le_of_gt hra)
    exact Or.inl ⟨r, hra, hrQ, hr, he⟩
  right
  by_cases ok : u.R ≤ 3 * π / 2 ∧ u.R ≤ π + u.η
  · left
    let c := max z (u.R - π / 2)
    have hzc : z ≤ c := le_max_left _ _
    have hrc : u.R - π / 2 ≤ c := le_max_right _ _
    have hc1 : c ≤ π := max_le (max_le hηπ.le (by linarith)) (by linarith [ok.1])
    have hc2 : c ≤ u.η + π / 2 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith [ok.2])
    have hc3 : c < u.R := max_lt hR (by linarith)
    obtain ⟨r, hzr, hrc', hreach, hstop⟩ := stop_by hc (hη.le.trans hzη) hzc hz
    refine ⟨r, hzr, hrc'.trans hc1, hrc'.trans hc2, hrc'.trans_lt hc3, hreach, ok.1, ?_⟩
    exact hstop.imp_left (fun eq => by linarith)
  right
  by_cases late : π / 2 < u.η
  · left
    have h3 : 3 * π / 2 < u.R := by
      by_contra! h
      exact ok ⟨h, by linarith⟩
    have he : z = u.η := max_eq_left late.le
    refine ⟨by linarith, hm.trans he.le, by linarith, by linarith, ?_⟩
    intro x hx hxe
    exact neg x (by linarith) hxe
  right
  have he : z = π / 2 := max_eq_right (le_of_not_gt late)
  have hπ : π + u.η < u.R := by
    by_contra! h
    exact ok ⟨by linarith, h⟩
  have hv : 0 < v.η := v.first.1.trans_le v.first.2.1
  by_cases short : v.η ≤ π / 2 - u.η
  · left
    have nv : negativeTo (rev g) v.η :=
      fun _ ht hv' => reverse_negative u v hk hsum ht hv' (hv'.trans short)
    have cr : Continuous (rev g) := hc.comp continuous_neg
    exact ⟨short, by linarith, by linarith, stop_by cr hv.le (by linarith) nv⟩
  right
  refine ⟨by linarith, hm.trans he.le, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro x hx hxm
    rcases le_total 0 x with h | h
    · exact hz x h (hxm.trans hm)
    · have hn := reverse_negative u v hk hsum (t := -x) (by linarith)
        (by linarith) (by linarith)
      simpa [rev] using hn
  · intro a b ha hb
    linarith

private def twice (u : Side k g) : Side k (rev (rev g)) where
  ξ := u.ξ
  η := u.η
  q := u.q
  m := u.m
  R := u.R
  first := u.first
  record := u.record
  bound := by simpa [rev] using u.bound
  gap := u.gap

/- The two end components sum to minus the length of the chosen bottom
edge. The two first upper angles sum to the angle of a normal cone.
Neither nesting, strict general position, nor a height assumption occurs. -/
theorem stopping_direction (hc : Continuous g) (u : Side k g) (v : Side k (rev g))
    (hwidth : u.η + v.η < π) (hsum : u.q + v.q < 0) :
    Stops g u.η v.η u.m u.R ∨ Stops (rev g) v.η u.η v.m v.R := by
  have hk : k < 0 := by
    rcases lt_or_ge u.q 0 with h | h
    · exact negative_record u h
    · exact negative_record v (by linarith)
  rcases negative_walk u v hwidth hsum hk with fwd | back
  · exact Or.inl (directed_stop hc u v hk hsum fwd)
  · exact Or.inr (directed_stop (hc.comp continuous_neg) v (twice u) hk (by
      change v.q + u.q < 0
      linarith) back)

end Prismatoid.Stopping
