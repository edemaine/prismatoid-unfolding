import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Graph comparison for finite strips in the (X,Y) coordinates of the
strip projection lemma. No general position assumption on ribs is used.
Either rail may repeat a vertex. Each face has two parallel supporting
lines, possibly touching the face at just one vertex.
-/

noncomputable section

namespace Prismatoid

open Set Real

structure Strip where
  n : ℕ
  lower : ℕ → ℝ × ℝ
  upper : ℕ → ℝ × ℝ
  m : ℕ → ℝ
  advanceLower : ∀ i < n, (lower i).1 ≤ (lower (i+1)).1
  advanceUpper : ∀ i < n, (upper i).1 ≤ (upper (i+1)).1
  advance : ∀ i < n, (lower i).1 < (lower (i+1)).1 ∨ (upper i).1 < (upper (i+1)).1
  slopeLower : ∀ i < n, (lower (i+1)).2 - m i * (lower (i+1)).1 =
    (lower i).2 - m i * (lower i).1
  slopeUpper : ∀ i < n, (upper (i+1)).2 - m i * (upper (i+1)).1 =
    (upper i).2 - m i * (upper i).1
  thickness : ∀ i < n, (lower i).2 - m i * (lower i).1 < (upper i).2 - m i * (upper i).1

/-- Local geometry in coordinates (t_ω,n_ω). For θ = ψ - ω
the forward edge vector is (cos θ, -sin θ). The upward rib has
coordinates (H,q) along the face normal and the forward vector.
There are no assumed comparisons between nonconsecutive faces. -/
structure Frames where
  n : ℕ
  lower : ℕ → ℝ × ℝ
  upper : ℕ → ℝ × ℝ
  θ : ℕ → ℝ
  B : ℕ → ℝ
  A : ℕ → ℝ
  H : ℕ → ℝ
  q : ℕ → ℝ
  axis : ∀ i < n, |θ i| < π/2
  lengths : ∀ i < n, 0 ≤ B i ∧ 0 ≤ A i ∧ 0 < B i + A i ∧ 0 < H i
  lowerX : ∀ i < n, (lower (i+1)).1 = (lower i).1 + B i * cos (θ i)
  lowerY : ∀ i < n, (lower (i+1)).2 = (lower i).2 - B i * sin (θ i)
  upperX : ∀ i < n, (upper (i+1)).1 = (upper i).1 + A i * cos (θ i)
  upperY : ∀ i < n, (upper (i+1)).2 = (upper i).2 - A i * sin (θ i)
  ribX : ∀ i < n, (upper i).1 - (lower i).1 = H i * sin (θ i) + q i * cos (θ i)
  ribY : ∀ i < n, (upper i).2 - (lower i).2 = H i * cos (θ i) - q i * sin (θ i)

theorem Frames.cos_pos (f : Frames) (i : ℕ) (hi : i < f.n) : 0 < cos (f.θ i) :=
  cos_pos_of_mem_Ioo (abs_lt.mp (f.axis i hi))

theorem Frames.thickness (f : Frames) (i : ℕ) (hi : i < f.n) :
    (f.lower i).2 - (-sin (f.θ i) / cos (f.θ i)) * (f.lower i).1 <
    (f.upper i).2 - (-sin (f.θ i) / cos (f.θ i)) * (f.upper i).1 := by
  have h := f.cos_pos i hi
  have d : ((f.upper i).2 - (f.lower i).2)*cos (f.θ i) +
        ((f.upper i).1 - (f.lower i).1)*sin (f.θ i) = f.H i := by
    rw [f.ribX i hi,f.ribY i hi]
    linarith only [congrArg (fun k => f.H i * k) (sin_sq_add_cos_sq (f.θ i))]
  field_simp
  linarith only [d,(f.lengths i hi).2.2.2]

/-- The planar strip of the graph comparison is obtained from the
local edge and rib formulas, with either cap length allowed to vanish. -/
def Frames.toStrip (f : Frames) : Strip where
  n := f.n
  lower := f.lower
  upper := f.upper
  m := fun i => -sin (f.θ i) / cos (f.θ i)
  advanceLower i hi := by
    rw [f.lowerX i hi]
    exact le_add_of_nonneg_right (mul_nonneg (f.lengths i hi).1 (f.cos_pos i hi).le)
  advanceUpper i hi := by
    rw [f.upperX i hi]
    exact le_add_of_nonneg_right (mul_nonneg (f.lengths i hi).2.1 (f.cos_pos i hi).le)
  advance i hi := by
    rw [f.lowerX i hi, f.upperX i hi]
    rcases lt_or_ge 0 (f.B i) with h | h
    · exact Or.inl (lt_add_of_pos_right _ (mul_pos h (f.cos_pos i hi)))
    · have hA : 0 < f.A i := by linarith [(f.lengths i hi).2.2.1]
      exact Or.inr (lt_add_of_pos_right _ (mul_pos hA (f.cos_pos i hi)))
  slopeLower i hi := by
    rw [f.lowerX i hi,f.lowerY i hi]
    have h := f.cos_pos i hi
    field_simp
    ring
  slopeUpper i hi := by
    rw [f.upperX i hi,f.upperY i hi]
    have h := f.cos_pos i hi
    field_simp
    ring
  thickness := f.thickness

namespace Strip

def ribX (s : Strip) (i : ℕ) (v : ℝ) : ℝ :=
  (1-v) * (s.lower i).1 + v * (s.upper i).1

def ribY (s : Strip) (i : ℕ) (v : ℝ) : ℝ :=
  (1-v) * (s.lower i).2 + v * (s.upper i).2

def ordinate (s : Strip) (i : ℕ) (X v : ℝ) : ℝ :=
  s.m i * X + (1-v) * ((s.lower i).2 - s.m i * (s.lower i).1) +
    v * ((s.upper i).2 - s.m i * (s.upper i).1)

structure OnFace (s : Strip) (i : ℕ) (X v : ℝ) : Prop where
  index : i < s.n
  parameter : v ∈ Icc (0 : ℝ) 1
  left : s.ribX i v ≤ X
  right : X ≤ s.ribX (i+1) v

variable {s : Strip} {i j : ℕ} {v w t X : ℝ}

theorem rib_step (hi : i < s.n) (hv : v ∈ Icc (0 : ℝ) 1) :
    s.ribX i v ≤ s.ribX (i+1) v :=
  add_le_add (mul_le_mul_of_nonneg_left (s.advanceLower i hi) (sub_nonneg.mpr hv.2))
    (mul_le_mul_of_nonneg_left (s.advanceUpper i hi) hv.1)

theorem rib_mono (hij : i ≤ j) (hj : j ≤ s.n) (hv : v ∈ Icc (0 : ℝ) 1) :
    s.ribX i v ≤ s.ribX j v := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (rib_step (by omega) hv)

theorem at_left (s : Strip) (i : ℕ) (v : ℝ) :
    s.ordinate i (s.ribX i v) v = s.ribY i v := by
  unfold ordinate ribX ribY
  ring

theorem at_right (hi : i < s.n) (v : ℝ) :
    s.ordinate i (s.ribX (i+1) v) v = s.ribY (i+1) v := by
  unfold ordinate ribX ribY
  rw [← s.slopeLower i hi, ← s.slopeUpper i hi]
  ring

theorem on_one_face (hi : i < s.n) (X : ℝ) : StrictMono (s.ordinate i X) := by
  intro v w hvw
  unfold ordinate
  linarith [mul_pos (sub_pos.mpr hvw) (sub_pos.mpr (s.thickness i hi))]

structure SameOrder (v w y z : ℝ) : Prop where
  lt : v < w → y < z
  eq : v = w → y = z
  gt : w < v → z < y

variable {y z u : ℝ}

theorem SameOrder.symm (h : SameOrder v w y z) : SameOrder w v z y :=
  ⟨h.gt, fun hw => (h.eq hw.symm).symm, h.lt⟩

private theorem forward (a : SameOrder v t y u) (b : SameOrder t w u z)
    (ht : t ∈ uIcc v w) (h : v < w) : y < z := by
  rw [uIcc_of_le h.le] at ht
  rcases ht.1.eq_or_lt with hv | hv
  · exact (a.eq hv).trans_lt (b.lt (hv ▸ h))
  · rcases ht.2.eq_or_lt with hw | hw
    · exact (a.lt hv).trans_eq (b.eq hw)
    · exact (a.lt hv).trans (b.lt hw)

theorem SameOrder.chain (a : SameOrder v t y u) (b : SameOrder t w u z)
    (ht : t ∈ uIcc v w) : SameOrder v w y z := by
  refine ⟨forward a b ht, ?_, forward b.symm a.symm (by rwa [uIcc_comm])⟩
  intro h
  subst w
  have htv : t = v := by simpa using ht
  exact (a.eq htv.symm).trans (b.eq htv)

theorem SameOrder.parameters (a : SameOrder v w y z) (h : y = z) : v = w := by
  rcases lt_trichotomy v w with lt | eq | gt
  · exact ((a.lt lt).ne h).elim
  · exact eq
  · exact ((a.gt gt).ne h.symm).elim

/- At a fixed abscissa, moving from one material level to another
orders the ordinates strictly, even if the two faces are far apart. -/
theorem ordered {i : ℕ} {v : ℝ} (hij : i ≤ j) (a : s.OnFace i X v) (b : s.OnFace j X w) :
    SameOrder v w (s.ordinate i X v) (s.ordinate j X w) := by
  have localOrder (r t : ℝ) : SameOrder r t (s.ordinate i X r) (s.ordinate i X t) :=
    ⟨fun h => on_one_face a.index X h, congrArg _, fun h => on_one_face a.index X h⟩
  rcases hij.eq_or_lt with heq | hlt
  · subst j
    exact localOrder v w
  have hr : s.ribX (i+1) w ≤ X :=
    (rib_mono hlt b.index.le b.parameter).trans b.left
  have hc : Continuous (s.ribX (i+1)) := by
    unfold ribX
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  obtain ⟨t, ht, htx⟩ := intermediate_value_uIcc hc.continuousOn
    (show X ∈ uIcc (s.ribX (i+1) v) (s.ribX (i+1) w) by
      rw [uIcc_of_ge (hr.trans a.right)]
      exact ⟨hr, a.right⟩)
  have ht' : t ∈ Icc (0 : ℝ) 1 :=
    uIcc_subset_Icc a.parameter b.parameter ht
  have htcell : s.OnFace (i+1) X t :=
    ⟨by have := b.index; omega, ht', htx.le,
      htx.ge.trans (rib_step (by have := b.index; omega) ht')⟩
  have hmatch : s.ordinate i X t = s.ordinate (i+1) X t := by
    rw [← htx, at_right a.index, at_left]
  have hi := localOrder v t
  rw [hmatch] at hi
  exact hi.chain (ordered (i := i+1) (v := t) hlt htcell b) ht
termination_by j - i
decreasing_by omega

/- Coincident points on distinct faces have the same material level and
lie on every intervening rib at that level. In particular no two face
interiors overlap. -/
theorem coincident (hij : i < j) (a : s.OnFace i X v) (b : s.OnFace j X w)
    (h : s.ordinate i X v = s.ordinate j X w) :
    v = w ∧ ∀ k, i < k → k ≤ j → s.ribX k v = X := by
  have he := (ordered hij.le a b).parameters h
  subst w
  refine ⟨rfl, ?_⟩
  intro k hik hkj
  exact le_antisymm ((rib_mono hkj b.index.le a.parameter).trans b.left)
    (a.right.trans (rib_mono hik (hkj.trans b.index.le) a.parameter))

/- Represent a point of a face by convex weights on its four corners,
allowing a duplicated corner for a triangle. -/
structure Blend (s : Strip) (i : ℕ) (p : ℝ × ℝ) (a b c d : ℝ) : Prop where
  index : i < s.n
  weights : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d
  total : a + b + c + d = 1
  px : p.1 = a * (s.lower i).1 + b * (s.lower (i+1)).1 +
    c * (s.upper i).1 + d * (s.upper (i+1)).1
  py : p.2 = a * (s.lower i).2 + b * (s.lower (i+1)).2 +
    c * (s.upper i).2 + d * (s.upper (i+1)).2

variable {a b c d : ℝ} {p : ℝ × ℝ}

theorem Blend.right_margin (h : s.Blend i p a b c d) :
    s.ribX (i+1) (c+d) - p.1 =
      a * ((s.lower (i+1)).1 - (s.lower i).1) + c * ((s.upper (i+1)).1 - (s.upper i).1) := by
  unfold ribX
  rw [h.px, show 1 - (c+d) = a+b by linarith [h.total]]
  ring

theorem Blend.on_face (h : s.Blend i p a b c d) : s.OnFace i p.1 (c+d) := by
  obtain ⟨ha, hb, hc, hd⟩ := h.weights
  have hl := sub_nonneg.mpr (s.advanceLower i h.index)
  have hu := sub_nonneg.mpr (s.advanceUpper i h.index)
  refine ⟨h.index, ⟨add_nonneg hc hd, by linarith [h.total]⟩, ?_, ?_⟩
  · unfold ribX
    rw [h.px, show 1 - (c+d) = a+b by linarith [h.total]]
    linarith [mul_nonneg hb hl, mul_nonneg hd hu]
  · apply sub_nonneg.mp
    rw [h.right_margin]
    exact add_nonneg (mul_nonneg ha hl) (mul_nonneg hc hu)

theorem Blend.value (h : s.Blend i p a b c d) : s.ordinate i p.1 (c+d) = p.2 := by
  unfold ordinate
  rw [h.px, h.py, show 1 - (c+d) = a+b by linarith [h.total]]
  linarith [congrArg (b * ·) (s.slopeLower i h.index),
    congrArg (d * ·) (s.slopeUpper i h.index)]

theorem no_overlap {a' b' c' d' : ℝ} (hij : i < j)
    (first : s.Blend i p a b c d) (second : s.Blend j p a' b' c' d')
    (ha : 0 < a) (hc : 0 < c) : False := by
  have heq := (coincident hij first.on_face second.on_face
    (first.value.trans second.value.symm)).2 (i+1) (Nat.lt_succ_self i) hij
  have hp : 0 < s.ribX (i+1) (c+d) - p.1 := by
    rw [first.right_margin]
    rcases s.advance i first.index with lower | upper
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (sub_pos.mpr lower))
        (mul_nonneg hc.le (sub_nonneg.mpr (s.advanceUpper i first.index)))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le
        (sub_nonneg.mpr (s.advanceLower i first.index))) (mul_pos hc (sub_pos.mpr upper))
  exact (ne_of_gt hp) (sub_eq_zero.mpr heq)

/-- Any coincidence between points of two closed faces is a chain of
prescribed hinge identifications. With an intermediate face this can
happen only at a vertex, shared through every intervening hinge. -/
theorem contacts {a' b' c' d' : ℝ} (hij : i < j)
    (first : s.Blend i p a b c d) (second : s.Blend j p a' b' c' d') :
    c+d = c'+d' ∧
    (∀ k, i < k → k ≤ j → (s.ribX k (c+d), s.ribY k (c+d)) = p) ∧
    (i+1 < j → c+d = 0 ∨ c+d = 1) := by
  obtain ⟨ht,he⟩ := coincident hij first.on_face second.on_face
    (first.value.trans second.value.symm)
  have hv := first.on_face.parameter
  refine ⟨ht,?_,?_⟩
  · intro k hik hkj
    have hk := hkj.trans_lt second.index
    have e := he k hik hkj
    have hc : s.OnFace k p.1 (c+d) :=
      ⟨hk,hv,e.le,e.ge.trans (rib_step hk hv)⟩
    have hy := (ordered hik.le first.on_face hc).eq rfl
    rw [first.value, ← e, at_left] at hy
    exact Prod.ext e hy.symm
  · intro hg
    by_contra! hn
    have h0 := hv.1.lt_of_ne hn.1.symm
    have h1 := sub_pos.mpr (hv.2.lt_of_ne hn.2)
    have hj := hg.trans second.index
    have hh : s.ribX (i+1) (c+d) < s.ribX (i+1+1) (c+d) := by
      unfold ribX
      rcases s.advance (i+1) hj with h | h
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h h1)
          (mul_le_mul_of_nonneg_left (s.advanceUpper _ hj) h0.le)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (s.advanceLower _ hj) h1.le)
          (mul_lt_mul_of_pos_left h h0)
    rw [he _ (by omega) hg.le, he _ (by omega) hg] at hh
    exact (lt_irrefl _) hh

/-- In projection coordinates the outward ray of the first upper
endpoint, beyond the endpoint itself, misses the whole closed strip. -/
theorem initial_ray (point : s.Blend i p a b c d) (hx : p.1 = (s.upper 0).1) :
    p.2 ≤ (s.upper 0).2 := by
  have h0 : 0 < s.n := (Nat.zero_le i).trans_lt point.index
  have he : s.ribX 0 1 = p.1 := by simp [ribX,hx]
  have hf : s.OnFace 0 p.1 1 :=
    ⟨h0,⟨zero_le_one,le_rfl⟩,he.le,he.ge.trans (rib_step h0 ⟨zero_le_one,le_rfl⟩)⟩
  have hy : s.ordinate 0 p.1 1 = (s.upper 0).2 := by
    rw [← he,at_left]
    simp [ribY]
  have hm := ordered (Nat.zero_le i) hf point.on_face
  rw [hy,point.value] at hm
  rcases point.on_face.parameter.2.eq_or_lt with eq | lt
  · exact (hm.eq eq.symm).symm.le
  · exact (hm.gt lt).le

end Strip

/- For a negative sweep, all angles lie between q and 0.
Use the bisector as the normal defining the projection coordinates. -/
theorem strip_axis {q a : ℝ} (h : -π < q) (ha : q ≤ a) (ha0 : a ≤ 0) :
    |a - q/2| < π / 2 := by
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/- After the root every genuine, nonvertical rail increment moves
strictly away from the base. -/
theorem away_from_base {a L : ℝ} (ha : -π < a) (ha0 : a < 0) (hL : 0 < L) :
    0 < -L * sin a := by
  have h := mul_pos hL (sin_pos_of_pos_of_lt_pi (neg_pos.mpr ha0)
    (show -a < π by linarith))
  rwa [sin_neg, mul_neg, ← neg_mul] at h

end Prismatoid
