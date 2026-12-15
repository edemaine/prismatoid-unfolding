import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The finite comparison for the petal construction. A linear height
functional vanishes on the horizontal tangents and is positive on
the upward ribs. No differentiability or small-height limit is used.
-/

noncomputable section

namespace Prismatoid.Angles

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {u v w : V} {T α x y : ℝ}

def tilt (u w : V) : ℝ := π/2 - angle u w

theorem tilt_eq (u w : V) : tilt u w = arcsin (⟪u,w⟫ / (‖u‖*‖w‖)) := by
  unfold tilt angle
  rw [arccos_eq_pi_div_two_sub_arcsin]
  ring

theorem tilt_comm (u w : V) : tilt u w = tilt w u := by
  unfold tilt
  rw [angle_comm]

theorem latitude (u v w : V) : |tilt u w - tilt v w| ≤ angle u v := by
  have h := angle_le_angle_add_angle v u w
  rw [angle_comm v u] at h
  unfold tilt
  exact abs_le.mpr ⟨by linarith [angle_le_angle_add_angle u v w],by linarith⟩

theorem no_straight (Z : V →ₗ[ℝ] ℝ) (hu : Z u = 0) (hw : 0 < Z w) : angle u w ≠ π := by
  intro e
  obtain ⟨_,r,_,hr⟩ := angle_eq_pi_iff.mp e
  rw [hr, map_smul, hu, smul_zero] at hw
  exact lt_irrefl _ hw

theorem no_between (Z : V →ₗ[ℝ] ℝ) (hu : Z u = 0) (hv : Z v = 0) (hw : 0 < Z w)
    (hd : 0 < angle u v) (hv' : v ≠ 0) : angle u w < angle u v + angle v w := by
  refine lt_of_le_of_ne (angle_le_angle_add_angle u v w) ?_
  intro e
  rcases (angle_eq_angle_add_angle_iff hv').mp e with h | h
  · exact no_straight Z hu hw h
  rw [Submodule.mem_span_pair] at h
  obtain ⟨a,b,he⟩ := h
  have hb := congrArg Z he
  rw [map_add,NNReal.smul_def,NNReal.smul_def,map_smul,map_smul,hu,smul_zero,
    zero_add,hv,smul_eq_mul] at hb
  have h0 := (mul_eq_zero.mp hb).resolve_right hw.ne'
  rw [NNReal.smul_def b,h0,zero_smul,add_zero,NNReal.smul_def a] at he
  have ha : (0 : ℝ) < a := by
    rcases a.coe_nonneg.eq_or_lt with hz | hz
    · rw [← hz,zero_smul] at he
      exact (hv' he.symm).elim
    · exact hz
  have hu' : u ≠ 0 := by
    intro hu0
    rw [hu0,smul_zero] at he
    exact hv' he.symm
  exact hd.ne' (angle_eq_zero_iff.mpr ⟨hu',a,ha,he.symm⟩)

theorem strict_latitude (Z : V →ₗ[ℝ] ℝ) (hu : Z u = 0) (hv : Z v = 0) (hw : 0 < Z w)
    (hd : 0 < angle u v) (hu' : u ≠ 0) (hv' : v ≠ 0) :
    |tilt u w - tilt v w| < angle u v := by
  have ht := no_between Z hv hu hw (show 0 < angle v u by rwa [angle_comm]) hu'
  rw [angle_comm v u] at ht
  unfold tilt
  exact abs_lt.mpr ⟨by linarith [no_between Z hu hv hw hd hv'],by linarith⟩

/-- One common rib. The two frames have been lifted so the expressed
direction of this rib is identical on both sides. -/
theorem one_gap (Z : V →ₗ[ℝ] ℝ) (hu : Z u = 0) (hv : Z v = 0)
    (hw : 0 < Z w) (hu' : u ≠ 0) (hv' : v ≠ 0) (hxy : x < y)
    (hd : angle u v = y-x) {β γ : ℝ}
    (he : β + tilt w u = γ + tilt w v) : -(y-x) < γ-β ∧ γ-β < y-x := by
  have hh := strict_latitude Z hu hv hw (by rw [hd]; exact sub_pos.mpr hxy) hu' hv'
  rw [hd, tilt_comm u w,tilt_comm v w,abs_lt] at hh
  constructor <;> linarith [hh.1,hh.2]


/-- At an upper edge the two successive upward ribs differ by the
oriented edge itself. Thus their spherical angle equals the increase
in tilt measured at the event, with no orientation hypothesis. -/
theorem jump {l : ℝ} (hl : 0 ≤ l) (hv : v ≠ 0) (he : v = u + l • w) :
    tilt v w - tilt u w = angle u v := by
  have ha : angle u w = angle u v + angle v w := by
    apply (angle_eq_angle_add_angle_iff hv).mpr
    right
    rw [Submodule.mem_span_pair]
    refine ⟨1,⟨l,hl⟩,?_⟩
    rw [one_smul]
    exact he.symm
  unfold tilt
  linarith

theorem nonzero (Z : V →ₗ[ℝ] ℝ) (h : 0 < Z u) : u ≠ 0 := by
  intro e
  rw [e,map_zero] at h
  exact lt_irrefl _ h

theorem jump_pos (Z : V →ₗ[ℝ] ℝ) (hu : 0 < Z u) (hw : Z w = 0) (hne : w ≠ 0)
    {l : ℝ} (hl : 0 < l) (he : v = u + l • w) : 0 < angle u v := by
  refine lt_of_le_of_ne (angle_nonneg _ _) ?_
  intro h
  obtain ⟨_,c,_,hc⟩ := angle_eq_zero_iff.mp h.symm
  have hh := congrArg Z (he.symm.trans hc)
  rw [map_add,map_smul,hw,smul_zero,add_zero,map_smul,smul_eq_mul] at hh
  have hc1 : c = 1 := mul_right_cancel₀ hu.ne' (by rwa [one_mul,eq_comm])
  rw [hc1,one_smul] at hc
  have h0 := he.symm.trans hc
  exact (smul_ne_zero hl.ne' hne) (add_left_cancel (h0.trans (add_zero _).symm))

/-- Data of a fan traversed from its root in its travel frame.
Event 0 is the native bottom face. At event i+1 the incoming rib r i
is followed by rib r (i+1) along an upper edge. Zero length permits
an auxiliary direction or an incoming rib as the final sample. -/
structure Fan (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  Z : V →ₗ[ℝ] ℝ
  t : ℝ → V
  horiz : ∀ x, Z (t x) = 0
  regular : ∀ x, t x ≠ 0
  continuous : Continuous t
  separation : ∀ {x y}, x < y → y-x < π → angle (t x) (t y) = y-x
  n : ℕ
  x : ℕ → ℝ
  ψ : ℕ → ℝ
  r : ℕ → V
  l : ℕ → ℝ
  root : ψ 0 = x 0
  up : ∀ i, i ≤ n → 0 < Z (r i)
  gap : ∀ i, i < n → x i < x (i+1) ∧ x (i+1) - x i < π
  frame : ∀ i, i < n → ψ i + tilt (r i) (t (x i)) = ψ (i+1) + tilt (r i) (t (x (i+1)))
  length : ∀ i, i < n → 0 ≤ l i
  edge : ∀ i, i < n → r (i+1) = r i + l i • t (x (i+1))

namespace Fan

variable (f : Fan V) {i j : ℕ}

def native (u : V) (s : ℝ) : ℝ := s + tilt u (f.t s)

def bearing (i : ℕ) : ℝ := f.ψ i + tilt (f.r i) (f.t (f.x i))

theorem native_lt (hu : 0 < f.Z u) (ha : x < y) (hd : y-x < π) :
    f.native u x < f.native u y := by
  have he := f.separation ha hd
  have hh := strict_latitude f.Z (f.horiz x) (f.horiz y) hu
    (by rw [he]; exact sub_pos.mpr ha) (f.regular x) (f.regular y)
  rw [he, tilt_comm (f.t x), tilt_comm (f.t y),abs_lt] at hh
  unfold native
  linarith [hh.2]

theorem native_continuous (hu : 0 < f.Z u) : Continuous (f.native u) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have ha := continuousAt_angle (x := (u, f.t s)) (nonzero f.Z hu) (f.regular s)
  have hc : ContinuousAt (fun x => (u,f.t x)) s :=
    continuousAt_const.prodMk f.continuous.continuousAt
  exact continuousAt_id.add (continuousAt_const.sub (ha.comp (f := fun x : ℝ => (u,f.t x)) hc))

theorem step (hi : i < f.n) :
    -(f.x (i+1) - f.x i) < f.ψ (i+1) - f.ψ i ∧
      f.ψ (i+1) - f.ψ i < f.x (i+1) - f.x i :=
  one_gap f.Z (f.horiz _) (f.horiz _) (f.up i hi.le) (f.regular _) (f.regular _)
    (f.gap i hi).1 (f.separation (f.gap i hi).1 (f.gap i hi).2) (f.frame i hi)

theorem contraction (hij : i < j) (hj : j ≤ f.n) :
    -(f.x j - f.x i) < f.ψ j - f.ψ i ∧ f.ψ j - f.ψ i < f.x j - f.x i := by
  induction j with
  | zero => exact (Nat.not_lt_zero _ hij).elim
  | succ j ih =>
    obtain ⟨ha,hb⟩ := f.step hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hij | hij
    · obtain ⟨hc,hd⟩ := ih hij (Nat.le_of_succ_le hj)
      constructor <;> linarith
    · subst i
      exact ⟨ha,hb⟩

theorem increase (hi : i < f.n) :
    f.bearing (i+1) - f.bearing i = angle (f.r i) (f.r (i+1)) := by
  unfold bearing
  rw [f.frame i hi,add_sub_add_left_eq_sub]
  exact jump (f.length i hi) (nonzero f.Z (f.up (i+1) hi)) (f.edge i hi)

theorem strict_increase (hi : i < f.n) (hl : 0 < f.l i) :
    f.bearing i < f.bearing (i+1) := by
  apply sub_pos.mp
  rw [f.increase hi]
  exact jump_pos f.Z (f.up i hi.le) (f.horiz _) (f.regular _) hl (f.edge i hi)

theorem lower (hi : i ≤ f.n) : f.native (f.r i) (f.x 0) ≤ f.bearing i := by
  induction i with
  | zero => simp [bearing,native,f.root]
  | succ i ih =>
    have he := f.increase hi
    have hx := ih (Nat.le_of_succ_le hi)
    have hl := (abs_le.mp (latitude (f.r i) (f.r (i+1)) (f.t (f.x 0)))).1
    unfold native at *
    linarith

theorem upper (h0 : 0 < i) (hi : i ≤ f.n) :
    f.bearing i < f.native (f.r i) (f.x i) := by
  have hb := (f.contraction h0 hi).2
  rw [f.root] at hb
  unfold bearing native
  linarith

/-- The direction to a developed upper vertex occurs on its native
comparison arc. The comparison parameter is strictly below the event. -/
theorem envelope (h0 : 0 < i) (hi : i ≤ f.n) :
    ∃ s ∈ Ico (f.x 0) (f.x i), f.native (f.r i) s = f.bearing i := by
  obtain ⟨ha,hb⟩ := f.contraction h0 hi
  have hx : f.x 0 ≤ f.x i := by linarith
  exact intermediate_value_Ico hx (f.native_continuous (f.up i hi)).continuousOn
    ⟨f.lower hi, f.upper h0 hi⟩

end Fan


/-- In root coordinates let the tangential coordinate of the common
rib be q, with normal coordinate -P. At η the normal coordinate
is -p. Comparing the two marked scores implies β ≤ 0. -/
theorem adjacent_sign {P p q η β : ℝ} (h0 : 0 < η) (hπ : η < π)
    (hp : p = P*cos η-q*sin η) (hmax : -p ≤ P)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huq : ⟪w,u⟫ = q)
    (hvq : ⟪w,v⟫ = P*sin η+q*cos η)
    (hframe : tilt w u = β+tilt w v) : β ≤ 0 := by
  have hs := sin_pos_of_pos_of_lt_pi h0 hπ
  have hc := cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
  rw [cos_pi] at hc
  have hq : q ≤ P*sin η+q*cos η := by
    have he : (P*sin η+q*cos η-q)*(1+cos η) = (P+p)*sin η := by
      rw [hp]
      linarith only [congrArg (fun t => q*t) (sin_sq_add_cos_sq η)]
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_left
      (he.symm ▸ mul_nonneg (by linarith : 0 ≤ P+p) hs.le) (by linarith)
  have ht : tilt w u ≤ tilt w v := by
    rw [tilt_eq,tilt_eq,hu,hv,huq,hvq]
    exact arcsin_le_arcsin (div_le_div_of_nonneg_right hq (by simp))
  linarith

theorem adjacent_frame (Z : V →ₗ[ℝ] ℝ) {P p q η β : ℝ} (h0 : 0 < η) (hπ : η < π)
    (hp : p = P*cos η-q*sin η) (hmax : -p ≤ P) (zu : Z u = 0) (zv : Z v = 0)
    (hw : 0 < Z w) (hd : angle u v = η) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huq : ⟪w,u⟫ = q) (hvq : ⟪w,v⟫ = P*sin η+q*cos η)
    (hframe : tilt w u = β+tilt w v) : -η < β ∧ β ≤ 0 ∧ 0 < η+β ∧ η+β ≤ η := by
  have he := adjacent_sign h0 hπ hp hmax hu hv huq hvq hframe
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hh := strict_latitude Z zu zv hw (hd.symm ▸ h0) hu' hv'
  rw [hd,tilt_comm u w,tilt_comm v w,abs_lt] at hh
  refine ⟨?_,he,?_,?_⟩ <;> linarith [hh.1]

end Prismatoid.Angles
