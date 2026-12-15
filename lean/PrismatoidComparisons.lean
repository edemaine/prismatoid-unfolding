import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Real inequalities for the long sweep in prismatoid-unfolding.tex.

Angles are in radians. An upper edge of length L and normal θ contributes
L (-sin θ, cos θ) to the original cap boundary. In the forward strip its
normal becomes ψ. In a reverse fan, ν is measured in the reflected frame.
All projections are relative to the initial developed upper vertex.

This file checks the comparisons given the scalar constraints derived
geometrically in the paper. It does not formalize the polyhedral surface.
-/

noncomputable section

namespace Prismatoid

open Real

variable {ι : Type*}

def nativeProjection (s : Finset ι) (L θ : ι → ℝ) (d r : ℝ) : ℝ :=
  ∑ i ∈ s, if θ i < r then L i * sin (d - θ i) else 0

def stripProjection (s : Finset ι) (L θ ψ : ι → ℝ) (d x : ℝ) : ℝ :=
  ∑ i ∈ s, if θ i < x then L i * sin (d + ψ i) else 0

def reverseProjection (s : Finset ι) (L θ ν : ι → ℝ) (γ r : ℝ) : ℝ :=
  ∑ i ∈ s, if θ i < r then 0 else L i * (-sin (γ + ν i))

structure Cap (s : Finset ι) (L θ : ι → ℝ) : Prop where
  length : ∀ i ∈ s, 0 ≤ L i
  angle : ∀ i ∈ s, 0 ≤ θ i ∧ θ i ≤ 2 * π
  closedX : ∑ i ∈ s, L i * sin (θ i) = 0
  closedY : ∑ i ∈ s, L i * cos (θ i) = 0

/- x is the current event and -d its developed angle. Only the preceding
upper angles are needed, from the first upper hinge through the prefix. -/
structure Sweep (s : Finset ι) (θ ψ : ι → ℝ) (d x : ℝ) : Prop where
  range : π / 2 ≤ d ∧ d ≤ x ∧ x ≤ π
  reach : ∀ i ∈ s, θ i < x → x - θ i ≤ π / 2
  turn : ∀ i ∈ s, θ i < x → -θ i ≤ ψ i ∧ 0 ≤ d + ψ i ∧ d + ψ i ≤ x - θ i

/- The original reverse prefix consists of exactly the edges with θ ≥ r.
For each such edge α = 2π - θ is its original clockwise angle. Before
the fan starts use ν = α. After that the two turn bounds follow from
contraction on a fan of width at most π/2. -/
def ReverseFan (s : Finset ι) (θ ν : ι → ℝ) (r : ℝ) : Prop :=
  ∀ i ∈ s, r ≤ θ i →
    0 ≤ 2 * π - θ i + ν i ∧ 2 * π - θ i + ν i ≤ 2 * π ∧
    0 ≤ 2 * π - θ i - ν i ∧ 2 * π - θ i - ν i ≤ π

variable {s : Finset ι} {L θ ψ ν : ι → ℝ} {d x r : ℝ}

theorem Cap.closedProjection (h : Cap s L θ) (d : ℝ) :
    ∑ i ∈ s, L i * sin (d - θ i) = 0 := by
  calc
    _ = sin d * (∑ i ∈ s, L i * cos (θ i)) -
        cos d * (∑ i ∈ s, L i * sin (θ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [sin_sub]
      ring
    _ = 0 := by rw [h.closedX, h.closedY]; ring

/- For a strip face with developed normal P x, choose any support
direction ρ up to η + P η - P x. The choice at the upper end of this
range separates the lid. Taking ρ = -P x handles the opposite fans.
At a shared root, put the initial upper edge at 2π in the cyclic list. -/
structure FaceTurn (s : Finset ι) (θ : ι → ℝ) (P : ℝ → ℝ) (η x : ℝ) : Prop where
  start : ∀ i ∈ s, η ≤ θ i
  prior : x ≤ η → P η ≤ P x
  decrease : ∀ i ∈ s, θ i < x → P x ≤ P (θ i)
  contract : ∀ a b, a < b → -(b-a) < P b - P a ∧ P b - P a < b-a
  reach : x ≤ η + π / 2

variable {P : ℝ → ℝ} {η ρ : ℝ}

theorem FaceTurn.early (f : FaceTurn s θ P η x) (hd : ρ ≤ η + P η - P x)
    {i : ι} (hi : i ∈ s) (he : θ i < ρ ∨ (η < θ i ∧ θ i ≤ ρ)) : θ i < x := by
  rcases lt_or_ge η x with hx | hx
  · have h := (f.contract η x hx).1
    rcases he with h' | h' <;> linarith
  · have h := f.prior hx
    rcases he with h' | h' <;> linarith [f.start i hi]

theorem FaceTurn.increment (f : FaceTurn s θ P η x)
    {i : ι} (hi : i ∈ s) (hx : θ i < x) :
    0 ≤ -P x + P (θ i) ∧ -P x + P (θ i) < π/2 :=
  ⟨by linarith [f.decrease i hi hx],
   by linarith [(f.contract (θ i) x hx).1, f.start i hi, f.reach]⟩

theorem FaceTurn.surplus (f : FaceTurn s θ P η x) (hd : ρ ≤ η + P η - P x)
    {i : ι} (hi : i ∈ s) :
    ρ - θ i ≤ -P x + P (θ i) ∧ (η < θ i → ρ - θ i < -P x + P (θ i)) := by
  have hstrict (hlt : η < θ i) : ρ - θ i < -P x + P (θ i) := by
    linarith [(f.contract η (θ i) hlt).1]
  refine ⟨?_,hstrict⟩
  rcases lt_or_eq_of_le (f.start i hi) with hlt | heq
  · exact (hstrict hlt).le
  · rw [← heq]
    linarith

theorem face_support (h : Cap s L θ) (f : FaceTurn s θ P η x)
    (hd : ρ ≤ η + P η - P x) :
    nativeProjection s L θ ρ ρ ≤ stripProjection s L θ (fun i => P (θ i)) (-P x) x ∧
    (∀ i ∈ s, 0 < L i → η < θ i → θ i ≤ ρ →
      nativeProjection s L θ ρ ρ < stripProjection s L θ (fun j => P (θ j)) (-P x) x) := by
  unfold nativeProjection stripProjection
  have le (i) (hi : i ∈ s) :
      (if θ i < ρ then L i * sin (ρ-θ i) else 0) ≤
      (if θ i < x then L i * sin (-P x + P (θ i)) else 0) := by
    by_cases he : θ i < ρ
    · have hx := f.early hd hi (.inl he)
      rw [ite_eq_left he, ite_eq_left hx]
      apply mul_le_mul_of_nonneg_left _ (h.length i hi)
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
        (f.increment hi hx).2.le (f.surplus hd hi).1
    rw [ite_eq_right he]
    split
    · next hx =>
        obtain ⟨h0,hq⟩ := f.increment hi hx
        exact mul_nonneg (h.length i hi) (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos]))
    · exact le_rfl
  refine ⟨Finset.sum_le_sum le,?_⟩
  intro i hi hl hη hρ
  have hx := f.early hd hi (.inr ⟨hη,hρ⟩)
  apply Finset.sum_lt_sum le
  refine ⟨i,hi,?_⟩
  rw [ite_eq_left hx]
  have hs := mul_lt_mul_of_pos_left (sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π/2) ≤ ρ-θ i by linarith [pi_pos]) (f.increment hi hx).2.le
    ((f.surplus hd hi).2 hη)) hl
  rcases lt_or_eq_of_le hρ with hlt | heq
  · rwa [ite_eq_left hlt]
  · simpa [heq] using hs

theorem strip_nonneg (h : Cap s L θ) (w : Sweep s θ ψ d x) :
    0 ≤ stripProjection s L θ ψ d x := by
  unfold stripProjection
  apply Finset.sum_nonneg
  intro i hi
  split
  · next hix =>
      obtain ⟨_, h0, h1⟩ := w.turn i hi hix
      exact mul_nonneg (h.length i hi)
        (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [w.reach i hi hix, pi_pos]))
  · exact le_rfl

/- A prefix of developed increments covers every native projection at ρ
if it pays for each native increase up to ρ. For r past π+ρ, where
the summands change sign a second time, use closure of the cap. -/
theorem cap_comparison (h : Cap s L θ) {ρ φ : ℝ}
    (wrap : ∀ i ∈ s, θ i ≤ 2 * π + ρ) (hρ : ρ ≤ x)
    (positive : ∀ i ∈ s, θ i < x → 0 ≤ φ + ψ i ∧ φ + ψ i ≤ π)
    (compare : ∀ i ∈ s, θ i < ρ → ρ - θ i ≤ φ + ψ i ∧ φ + ψ i ≤ π / 2)
    (r : ℝ) :
    nativeProjection s L θ ρ r ≤ stripProjection s L θ ψ φ x := by
  have hlocal (i) (hi : i ∈ s) :
      0 ≤ if θ i < x then L i * sin (φ + ψ i) else 0 := by
    split
    · next hix =>
        obtain ⟨h0, h1⟩ := positive i hi hix
        exact mul_nonneg (h.length i hi) (sin_nonneg_of_nonneg_of_le_pi h0 h1)
    · exact le_rfl
  by_cases hr : r ≤ π + ρ
  · unfold nativeProjection stripProjection
    apply Finset.sum_le_sum
    intro i hi
    by_cases hir : θ i < r
    · rw [ite_eq_left hir]
      by_cases hiρ : θ i < ρ
      · rw [ite_eq_left (hiρ.trans_le hρ)]
        obtain ⟨h1, h2⟩ := compare i hi hiρ
        exact mul_le_mul_of_nonneg_left
          (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h2 h1) (h.length i hi)
      · have hs : 0 ≤ sin (θ i - ρ) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [← neg_sub (θ i) ρ, sin_neg]
        exact (mul_nonpos_of_nonneg_of_nonpos (h.length i hi)
          (neg_nonpos.mpr hs)).trans (hlocal i hi)
    · rw [ite_eq_right hir]
      exact hlocal i hi
  · refine le_trans ?_ (show 0 ≤ stripProjection s L θ ψ φ x from Finset.sum_nonneg hlocal)
    rw [← h.closedProjection ρ]
    unfold nativeProjection
    apply Finset.sum_le_sum
    intro i hi
    split
    · exact le_rfl
    · next hir =>
        apply mul_nonneg (h.length i hi)
        rw [← sin_add_two_pi (ρ - θ i)]
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith [wrap i hi]) (by linarith)

theorem native_le_strip (h : Cap s L θ) (w : Sweep s θ ψ d x) (r : ℝ) :
    nativeProjection s L θ d r ≤ stripProjection s L θ ψ d x := by
  obtain ⟨hd, hdx, _⟩ := w.range
  apply cap_comparison h _ hdx _ _ r
  · intro i hi
    linarith [(h.angle i hi).2, pi_pos]
  · intro i hi hix
    obtain ⟨_, h0, h1⟩ := w.turn i hi hix
    exact ⟨h0, by linarith [w.reach i hi hix, pi_pos]⟩
  · intro i hi hid
    have hix := hid.trans_le hdx
    obtain ⟨hψ, _, h1⟩ := w.turn i hi hix
    exact ⟨by linarith, h1.trans (w.reach i hi hix)⟩

theorem reverse_sine {α ν γ : ℝ} (hg : 0 ≤ γ ∧ γ ≤ π / 2)
    (h : 0 ≤ α + ν ∧ α + ν ≤ 2 * π ∧ 0 ≤ α - ν ∧ α - ν ≤ π) :
    -sin (γ + ν) ≤ sin (α - γ) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨hg0, hg1⟩ := hg
  rw [neg_le_iff_add_nonneg']
  rw [sin_add_sin]
  exact mul_nonneg (mul_nonneg (by norm_num)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))

theorem reverse_le_native (h : Cap s L θ) (w : Sweep s θ ψ d x)
    (f : ReverseFan s θ ν r) :
    reverseProjection s L θ ν (π - d) r ≤ nativeProjection s L θ d r := by
  obtain ⟨hd, hdx, hx⟩ := w.range
  apply sub_nonpos.mp
  unfold reverseProjection nativeProjection
  rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [← neg_zero, ← h.closedProjection d, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hir : θ i < r
  · rw [ite_eq_left hir, ite_eq_left hir, zero_sub]
  · rw [ite_eq_right hir, ite_eq_right hir, sub_zero, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (h.length i hi)
    have hs := reverse_sine (γ := π - d) ⟨by linarith, by linarith⟩ (f i hi (le_of_not_gt hir))
    rw [show 2 * π - θ i - (π - d) = π - (-(d - θ i)) by ring,
        sin_pi_sub, sin_neg] at hs
    exact hs

theorem reverse_le_strip (h : Cap s L θ) (w : Sweep s θ ψ d x)
    (f : ReverseFan s θ ν r) :
    reverseProjection s L θ ν (π - d) r ≤ stripProjection s L θ ψ d x :=
  (reverse_le_native h w f).trans (native_le_strip h w r)

theorem offset_le {a γ u v : ℝ} (ha : 0 ≤ a ∧ a ≤ π / 2)
    (hg : 0 ≤ γ ∧ γ ≤ π / 2) (hu : 0 ≤ u ∧ u ≤ v) :
    u * cos (a + γ) ≤ v * cos γ := by
  have hc := cos_le_cos_of_nonneg_of_le_pi hg.1
    (show a + γ ≤ π by linarith [ha.2, hg.2]) (by linarith [ha.1])
  exact (mul_le_mul_of_nonneg_left hc hu.1).trans
    (mul_le_mul_of_nonneg_right hu.2
      (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hg.1, pi_pos]) hg.2))

/- Lid comparison. Here b is the fan root angle, σ is signed according
to the walk, and j is the upper triangle under consideration. The prefix
up to b uses the native angles. Edges after b use their developed angles. -/
structure LidFan (s : Finset ι) (θ ν : ι → ℝ) (b σ : ℝ) (j : ι) : Prop where
  root : 0 ≤ b ∧ b < π / 2
  edge : j ∈ s ∧ b < θ j ∧ θ j ≤ b + π / 2
  cone : ∀ i ∈ s, σ ≤ θ i ∧ θ i ≤ 2 * π + σ
  before : ∀ i ∈ s, θ i ≤ b → ν i = θ i
  turn : ∀ i ∈ s, b < θ i → θ i ≤ θ j →
    2 * b - θ i < ν i ∧ ν i ≤ θ i ∧ σ ≤ θ i + ν i
  spread : ∀ i ∈ s, b < θ i → θ i ≤ θ j →
    ∀ k ∈ s, b < θ k → θ k ≤ θ j → ν i - ν k ≤ π / 2

def LidBound (s : Finset ι) (L θ ν : ι → ℝ) (b σ u v φ x : ℝ) : Prop :=
  ∀ r, nativeProjection s L θ (σ + φ) r ≤
    v * cos φ - u * cos (b + φ) + stripProjection s L θ ν φ x

/- The normal -φ separates the lid from the start of edge j. The other
endpoint can only lose projection. For φ>0 a preceding edge k or j itself
also has this bound and is perpendicular to that normal, which controls
the common pivot. When φ=0 the pivot is already behind the root edge. -/
theorem lid_separator {b σ u v : ℝ} {j : ι} (h : Cap s L θ)
    (f : LidFan s θ ν b σ j) (hoff : 0 ≤ u ∧ u ≤ v) :
    ∃ φ, 0 ≤ φ ∧ φ < π / 2 ∧ 0 ≤ sin (φ + ν j) ∧
      LidBound s L θ ν b σ u v φ (θ j) ∧
      (φ = 0 ∨ ∃ k ∈ s, b < θ k ∧ θ k ≤ θ j ∧ φ + ν k = 0 ∧
        LidBound s L θ ν b σ u v φ (θ k)) := by
  obtain ⟨hb, hbQ⟩ := f.root
  obtain ⟨hj, hbj, hjQ⟩ := f.edge
  let members := s.filter fun i => b < θ i ∧ θ i ≤ θ j
  have mem (i) (hi : i ∈ s) (hbi : b < θ i) (hij : θ i ≤ θ j) : i ∈ members :=
    Finset.mem_filter.mpr ⟨hi, hbi, hij⟩
  obtain ⟨k, hkm, hmin⟩ :=
    Finset.exists_min_image members ν ⟨j, mem j hj hbj le_rfl⟩
  obtain ⟨hk, hbk, hkj⟩ := Finset.mem_filter.mp hkm
  have wrap (i) (hi : i ∈ s) := (f.cone i hi).2
  have base : 0 ≤ b ∧ b ≤ π / 2 := ⟨hb, hbQ.le⟩
  by_cases hn : 0 ≤ ν k
  · have angle_range (i) (hi : i ∈ s) (hij : θ i ≤ θ j) :
        0 ≤ 0 + ν i ∧ 0 + ν i ≤ π := by
      by_cases hbi : b < θ i
      · have hlo := hn.trans (hmin i (mem i hi hbi hij))
        have hhi := (f.turn i hi hbi hij).2.1
        exact ⟨by linarith, by linarith⟩
      · rw [f.before i hi (le_of_not_gt hbi)]
        exact ⟨by linarith [(h.angle i hi).1], by linarith⟩
    obtain ⟨h0, hπ⟩ := angle_range j hj le_rfl
    refine ⟨0, le_rfl, by linarith, sin_nonneg_of_nonneg_of_le_pi h0 hπ, ?_, Or.inl rfl⟩
    intro r
    have ho := offset_le base (γ := 0) ⟨le_rfl, by linarith⟩ hoff
    refine le_trans ?_ (le_add_of_nonneg_left (sub_nonneg.mpr ho))
    apply cap_comparison h _ (show σ + 0 ≤ θ j by linarith [(f.cone j hj).1]) _ _ r
    · intro i hi
      linarith [wrap i hi]
    · intro i hi hij
      exact angle_range i hi hij.le
    · intro i hi hiσ
      exfalso
      linarith [(f.cone i hi).1]
  · let φ := -ν k
    have hφ : 0 < φ := neg_pos.mpr (lt_of_not_ge hn)
    have hφk : φ + ν k = 0 := neg_add_cancel (ν k)
    obtain ⟨hklo, _, hkσ⟩ := f.turn k hk hbk hkj
    have hbφ : b + φ < π / 2 := by linarith
    have hf : φ < π / 2 := by linarith
    have bounds (i) (hi : i ∈ s) (hij : θ i ≤ θ j) :
        0 ≤ φ + ν i ∧ φ + ν i ≤ π / 2 ∧ σ ≤ θ i + ν i := by
      by_cases hbi : b < θ i
      · have h1 := hmin i (mem i hi hbi hij)
        have h2 := f.spread i hi hbi hij k hk hbk hkj
        exact ⟨by linarith, by linarith, (f.turn i hi hbi hij).2.2⟩
      · rw [f.before i hi (le_of_not_gt hbi)]
        have hz := (h.angle i hi).1
        exact ⟨by linarith, by linarith, by linarith [(f.cone i hi).1]⟩
    have bound (y : ℝ) (hky : θ k ≤ y) (hyj : y ≤ θ j) :
        LidBound s L θ ν b σ u v φ y := by
      intro r
      have ho := offset_le base ⟨hφ.le, hf.le⟩ hoff
      have need : σ + φ ≤ y := by linarith
      refine le_trans ?_ (le_add_of_nonneg_left (sub_nonneg.mpr ho))
      apply cap_comparison h _ need _ _ r
      · intro i hi
        linarith [wrap i hi]
      · intro i hi hiy
        obtain ⟨h0, h1, _⟩ := bounds i hi (hiy.le.trans hyj)
        exact ⟨h0, by linarith⟩
      · intro i hi hiσ
        obtain ⟨_, h1, h2⟩ := bounds i hi ((hiσ.le.trans need).trans hyj)
        exact ⟨by linarith, h1⟩
    obtain ⟨h0, h1, _⟩ := bounds j hj le_rfl
    exact ⟨φ, hφ.le, hf, sin_nonneg_of_nonneg_of_le_pi h0 (by linarith),
      bound _ hkj le_rfl, Or.inr ⟨k, hk, hbk, hkj, hφk, bound _ le_rfl hkj⟩⟩

abbrev Point := ℝ × ℝ

def proj (γ : ℝ) (p : Point) : ℝ := cos γ * p.1 + sin γ * p.2

def bary (u v w : ℝ) (a b c : Point) : Point :=
  (u * a.1 + v * b.1 + w * c.1, u * a.2 + v * b.2 + w * c.2)

theorem bary_le {u v w D γ : ℝ} {a b c : Point}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1)
    (ha : proj γ a ≤ D) (hb : proj γ b ≤ D) (hc : proj γ c ≤ D) :
    proj γ (bary u v w a b c) ≤ D := by
  calc
    _ = u * proj γ a + v * proj γ b + w * proj γ c := by unfold proj bary; dsimp; ring
    _ ≤ u * D + v * D + w * D := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv))
      (mul_le_mul_of_nonneg_left hc hw)
    _ = D := by rw [← add_mul, ← add_mul, hs, one_mul]

private theorem change_axis {φ γ : ℝ} {p : Point}
    (hf : 0 < sin φ) (hg : 0 ≤ sin γ)
    (hx : p.1 * (sin φ * cos γ - cos φ * sin γ) ≤ 0)
    (hp : proj φ p ≤ 0) : proj γ p ≤ 0 := by
  have h : sin φ * proj γ p ≤ 0 := by
    calc
      _ = p.1 * (sin φ * cos γ - cos φ * sin γ) + sin γ * proj φ p := by
        unfold proj
        ring
      _ ≤ 0 := add_nonpos hx (mul_nonpos_of_nonneg_of_nonpos hg hp)
  by_contra! hpos
  exact (not_lt_of_ge h) (mul_pos hf hpos)

/- The triangle is on the nonpositive side of the lid comparison at φ.
The pivot c has x ≤ 0. Only the two upper vertices a,b need the new
bound at γ. This algebraic proof avoids any general position convention. -/
theorem clipped_triangle {u v w D γ φ : ℝ} {a b c : Point}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1)
    (hf : 0 < sin φ) (hg : 0 ≤ sin γ) (hD : 0 ≤ D)
    (hfa : proj φ a ≤ 0) (hfb : proj φ b ≤ 0) (hfc : proj φ c ≤ 0)
    (ha : proj γ a ≤ D) (hb : proj γ b ≤ D)
    (hc : c.1 ≤ 0) (hx : 0 ≤ (bary u v w a b c).1) :
    proj γ (bary u v w a b c) ≤ D := by
  rcases le_total (sin φ * cos γ - cos φ * sin γ) 0 with h | h
  · exact (change_axis hf hg (mul_nonpos_of_nonneg_of_nonpos hx h)
      (bary_le hu hv hw hs hfa hfb hfc)).trans hD
  · exact bary_le hu hv hw hs ha hb
      ((change_axis hf hg (mul_nonpos_of_nonpos_of_nonneg hc h) hfc).trans hD)

/- A reverse upper vertex is reached from the initial vertex by a native
offset change and a reverse prefix. Different endpoints may use different
prefixes. Coordinates are relative to e₀. -/
def ReverseEndpoint (s : Finset ι) (L θ : ι → ℝ) (γ : ℝ) (p : Point) : Prop :=
  ∃ (ν : ι → ℝ) (r a u v : ℝ), ReverseFan s θ ν r ∧
    (0 ≤ a ∧ a ≤ π / 2) ∧ (0 ≤ u ∧ u ≤ v) ∧
    proj γ p = u * cos (a + γ) - v * cos γ + reverseProjection s L θ ν γ r

theorem endpoint_le_strip (h : Cap s L θ) (sweep : Sweep s θ ψ d x)
    {p : Point} (hp : ReverseEndpoint s L θ (π - d) p) :
    proj (π - d) p ≤ stripProjection s L θ ψ d x := by
  obtain ⟨ν, r, a, u, v, fan, ha, hu, he⟩ := hp
  obtain ⟨hd, hdx, hx⟩ := sweep.range
  have hoff := offset_le (γ := π - d) ha ⟨by linarith, by linarith⟩ hu
  rw [he]
  exact (add_le_of_nonpos_left (sub_nonpos.mpr hoff)).trans (reverse_le_strip h sweep fan)

/- No point of the reverse triangle past the initial altitude can be a
point of the moved face with positive distance to its upper support. -/
theorem long_face_clear (h : Cap s L θ) (sweep : Sweep s θ ψ d x)
    {u v w φ : ℝ} {a b c p : Point}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1)
    (hf : 0 < φ ∧ φ < π / 2)
    (hfa : proj φ a ≤ 0) (hfb : proj φ b ≤ 0) (hfc : proj φ c ≤ 0)
    (ha : ReverseEndpoint s L θ (π - d) a) (hb : ReverseEndpoint s L θ (π - d) b)
    (hc : c.1 ≤ 0) (hx : 0 ≤ p.1)
    (hmoved : stripProjection s L θ ψ d x < proj (π - d) p) :
    p ≠ bary u v w a b c := by
  intro he
  subst p
  obtain ⟨hd, hdx, hπ⟩ := sweep.range
  have hφ := sin_pos_of_pos_of_lt_pi hf.1 (by linarith [hf.2, pi_pos])
  have hγ : 0 ≤ sin (π - d) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [pi_pos])
  exact (not_lt_of_ge (clipped_triangle hu hv hw hs hφ hγ (strip_nonneg h sweep)
    hfa hfb hfc (endpoint_le_strip h sweep ha) (endpoint_le_strip h sweep hb) hc hx)) hmoved

end Prismatoid
