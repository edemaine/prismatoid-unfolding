import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Separating projections at a first zero and the wide terminal fan.

At a first zero r, ψ is the developed angle there and θ = arctan(q/h).
The native terminal rib has length D and direction r+θ. The developed
one has the same length and direction ψ+θ. A projection on t_a is a
signed distance to a line in direction n_a.
-/

noncomputable section

namespace Prismatoid.Cuts

open Real

variable {ι : Type*} {r ψ θ D a : ℝ}

structure Crossing (r ψ θ : ℝ) : Prop where
  stop : 0 < r ∧ r < π / 2
  turn : -r < ψ ∧ ψ < 0
  rib : 0 < θ ∧ θ < π / 2

def Axis (r ψ a : ℝ) : Prop := a ≤ ψ + π / 2 ∧ (r ≤ a ∨ a = ψ + π / 2)

def advances (ψ a : ℝ) : Prop := ∀ p, ψ ≤ p → p ≤ 0 → 0 ≤ cos (p-a)

def displacement (s : Finset ι) (L x p : ι → ℝ) (a : ℝ) : ℝ :=
  ∑ i ∈ s, L i * (cos (p i - a) - cos (x i - a))

structure BottomEdges (s : Finset ι) (L x p : ι → ℝ) (r ψ : ℝ) : Prop where
  length : ∀ i ∈ s, 0 < L i
  angle : ∀ i ∈ s, 0 < x i ∧ x i < r
  turn : ∀ i ∈ s, -x i ≤ p i ∧ ψ ≤ p i ∧ p i ≤ 0 ∧ p i - ψ ≤ r - x i

variable {s : Finset ι} {L x p : ι → ℝ}

theorem axis_advances (c : Crossing r ψ θ) (h : Axis r ψ a) : advances ψ a := by
  obtain ⟨hr, hr'⟩ := c.stop
  obtain ⟨hl, _⟩ := c.turn
  obtain ⟨ha, he⟩ := h
  intro q hq hq'
  apply cos_nonneg_of_neg_pi_div_two_le_of_le
  · linarith
  · rcases he with h | h <;> linarith

theorem moved_edge (c : Crossing r ψ θ) (h : Axis r ψ a)
    (e : BottomEdges s L x p r ψ) (i : ι) (hi : i ∈ s) :
    L i * (cos (p i - a) - cos (x i - a)) < 0 := by
  obtain ⟨h0, h1⟩ := e.angle i hi
  obtain ⟨hl, hp, hp0, hreach⟩ := e.turn i hi
  obtain ⟨ha, he⟩ := h
  have hmid : x i + p i < 2*a := by
    rcases he with h | h <;> linarith [c.stop.2]
  have habs : |x i - a| < -(p i - a) := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hc := cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) (by linarith) habs
  rw [cos_abs, cos_neg] at hc
  exact mul_neg_of_pos_of_neg (e.length i hi) (sub_neg.mpr hc)

theorem moved_nonpos (c : Crossing r ψ θ) (h : Axis r ψ a)
    (e : BottomEdges s L x p r ψ) : displacement s L x p a ≤ 0 :=
  Finset.sum_nonpos fun i hi => (moved_edge c h e i hi).le

/- The chosen line puts the actual strip and the native segment on
opposite sides. Either this already clears the ray, or the direction
r is a second advancing axis on which both end projections are lower
than the level D sin θ of the ray. -/
theorem first_cut (c : Crossing r ψ θ) (e : BottomEdges s L x p r ψ) (hd : 0 < D) :
    ∃ ω, advances ψ ω ∧ displacement s L x p ω ≤ 0 ∧
      displacement s L x p ω + D * sin (ψ + θ - ω) < 0 ∧
      0 ≤ D * sin (r + θ - ω) ∧
      (0 ≤ sin (r - ω) ∨
        (advances ψ r ∧ displacement s L x p r ≤ 0 ∧
         displacement s L x p r + D * sin (ψ + θ - r) < D * sin θ)) := by
  let ω := min (r+θ) (ψ+π/2)
  obtain ⟨hr, hr'⟩ := c.stop
  obtain ⟨hψ, hψ'⟩ := c.turn
  obtain ⟨ht, ht'⟩ := c.rib
  have hlo : 0 < ω := lt_min (by linarith) (by linarith)
  have h1 : ω ≤ r + θ := min_le_left _ _
  have h2 : ω ≤ ψ + π/2 := min_le_right _ _
  have h3 : ψ + θ < ω := lt_min (by linarith) (by linarith)
  have axis : Axis r ψ ω := by
    refine ⟨h2, ?_⟩
    rcases le_total (r+θ) (ψ+π/2) with h | h
    · left
      exact le_trans (le_add_of_nonneg_right ht.le) (min_eq_left h).ge
    · exact Or.inr (min_eq_right h)
  have hs := moved_nonpos c axis e
  refine ⟨ω, axis_advances c axis, hs, ?_, ?_, ?_⟩
  · have hsin : 0 < sin (ω - (ψ+θ)) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [← neg_sub ω (ψ+θ), sin_neg, mul_neg]
    linarith [mul_pos hd hsin]
  · exact mul_nonneg hd.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · by_cases hw : ω ≤ r
    · exact Or.inl (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    right
    have ar : Axis r ψ r := ⟨by linarith, Or.inl le_rfl⟩
    have hsr := moved_nonpos c ar e
    refine ⟨axis_advances c ar, hsr, ?_⟩
    have hsin : sin (ψ + θ - r) < sin θ := by
      apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
    linarith [mul_lt_mul_of_pos_left hsin hd]

/- In the frame of the left comparison arc, a native vertex (X,Y)
with Y below q can only occur after an edge beyond a quarter-turn.
At the developed vertex, even equality with q forces X' ≤ 0. -/
theorem wide_vertex {X Y q u α s : ℝ} (hx : X ≤ 0) (hbelow : Y < q → π / 2 < α)
    (hs : 0 < s ∧ s < π) (ha : α ≤ s) (hu : 0 < u)
    (hy : Y + u * sin s ≤ q) : X + u * cos s ≤ 0 := by
  have hp := mul_pos hu (sin_pos_of_pos_of_lt_pi hs.1 hs.2)
  have hw := hbelow (by linarith)
  exact add_nonpos hx (mul_nonpos_of_nonneg_of_nonpos hu.le
    (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hs.2, pi_pos])))

private theorem polar_y {L a q : ℝ} (hL : 0 < L) (hq : q < 0)
    (ha : -(π/2) < a) (ha' : a < π)
    (safe : L * sin a ≤ q → L * cos a ≤ 0) : q < L * sin a := by
  by_contra! h
  rcases lt_or_ge a 0 with hneg | hpos
  · have hp := cos_pos_of_mem_Ioo (x := a) ⟨ha, by linarith [pi_pos]⟩
    exact (not_lt_of_ge (safe h)) (mul_pos hL hp)
  · have hp := mul_nonneg hL.le (sin_nonneg_of_nonneg_of_le_pi hpos ha'.le)
    linarith

/- A closed triangle with its pivot at the origin cannot hit (x,q)
with x positive. This includes boundary contacts with the open ray. -/
theorem terminal_ray {a b U V q u v : ℝ}
    (ha : -(π/2) < a) (hb : b < π + π/2) (hab : a < b) (hwidth : b-a < π)
    (hU : 0 < U) (hV : 0 < V) (hq : q < 0)
    (sa : U * sin a ≤ q → U * cos a ≤ 0)
    (sb : V * sin b ≤ q → V * cos b ≤ 0)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u + v ≤ 1)
    (hx : 0 < u * (U * cos a) + v * (V * cos b))
    (hy : u * (U * sin a) + v * (V * sin b) = q) : False := by
  have hbπ : b < π := by
    by_contra! hπ
    have ha0 : 0 < a := by linarith
    have hal : a < π/2 := by
      by_contra! hl
      have hc := cos_nonpos_of_pi_div_two_le_of_le hl (hab.le.trans hb.le)
      have hd := cos_nonpos_of_pi_div_two_le_of_le (hπ.trans' (by linarith [pi_pos])) hb.le
      exact (not_lt_of_ge (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hu (mul_nonpos_of_nonneg_of_nonpos hU.le hc))
        (mul_nonpos_of_nonneg_of_nonpos hv (mul_nonpos_of_nonneg_of_nonpos hV.le hd)))) hx
    have hc := cos_pos_of_mem_Ioo (x := a) ⟨ha, hal⟩
    have hs := sin_pos_of_pos_of_lt_pi ha0 (by linarith)
    have hdet := mul_nonneg (mul_nonneg hv hV.le)
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hab.le) hwidth.le)
    rw [sin_sub] at hdet
    have hn := mul_neg_of_pos_of_neg hc hq
    rw [← hy] at hn
    linarith [mul_pos hs hx]
  have ya := polar_y hU hq ha (hab.trans hbπ) sa
  have yb := polar_y hV hq (ha.trans hab) hbπ sb
  have hsum : 0 < u+v := by
    by_contra! hn
    rw [show u = 0 by linarith, show v = 0 by linarith] at hx
    linarith
  have hstrict : (u+v)*q < u*(U*sin a)+v*(V*sin b) := by
    rcases lt_or_ge 0 u with hp | hnp
    · linarith [mul_lt_mul_of_pos_left ya hp, mul_le_mul_of_nonneg_left yb.le hv]
    · linarith [mul_lt_mul_of_pos_left yb (show 0 < v by linarith),
        mul_le_mul_of_nonneg_left ya.le hu]
  linarith [mul_le_mul_of_nonpos_right hw hq.le]

/- The wide adjacent case. Translate the initial tip to 0 and write
the pivot as (X,Y) and the other hinge endpoint as z=(x,y).
The pivot is strictly on the interior side of that upper edge. -/
theorem wide_hinge {X Y x y β ℓ : ℝ}
    (hβ : -π < β) (hturn : β < -(π/2)) (hl : 0 < ℓ)
    (hx : x = -ℓ * sin β) (hy : y = ℓ * cos β) (hX : X < 0)
    (hp : X * cos β + Y * sin β < 0) :
    x > 0 ∧ y < 0 ∧ Y > 0 ∧ x*Y-y*X > 0 := by
  have hsin := sin_pos_of_pos_of_lt_pi (show 0 < -β by linarith [pi_pos])
    (show -β < π by linarith)
  rw [sin_neg] at hsin
  have hcos : cos β < 0 := by
    rw [← cos_neg,← cos_pi_div_two] -- compare with the right angle
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) (by linarith)
  have hx' : 0 < x := by rw [hx,neg_mul,← mul_neg]; exact mul_pos hl hsin
  have hy' : y < 0 := by rw [hy]; exact mul_neg_of_pos_of_neg hl hcos
  have hd : 0 < x*Y-y*X := by
    rw [hx,hy]
    linarith only [mul_neg_of_pos_of_neg hl hp]
  have hY := pos_of_mul_pos_right (show 0 < x*Y by linarith [mul_pos_of_neg_of_neg hy' hX]) hx'.le
  exact ⟨hx',hy',hY,hd⟩

/-- The part of the closed triangle on y ≤ 0 is a nonnegative
horizontal translate of the hinge, strictly positive off that edge. -/
theorem wide_translate {X Y x y w v : ℝ}
    (hy : y < 0) (hY : 0 < Y) (hd : 0 < x*Y-y*X)
    (hw : 0 ≤ w) (ht : w+v ≤ 1) (hp : w*Y+v*y ≤ 0) :
    ∃ t δ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ δ ∧ (0 < w → 0 < δ) ∧
      w*X+v*x = t*x+δ ∧ w*Y+v*y = t*y := by
  let t := (w*Y+v*y)/y
  have he : t*y = w*Y+v*y := div_mul_cancel₀ _ hy.ne
  have ht0 : 0 ≤ t := div_nonneg_of_nonpos hp hy.le
  have htv : t ≤ v := le_of_mul_le_mul_right
    (show t*(-y) ≤ v*(-y) by linarith [mul_nonneg hw hY.le]) (neg_pos.mpr hy)
  let δ := w*X+v*x-t*x
  have hδ : δ * (-y) = w*(x*Y-y*X) := by
    unfold δ
    linarith only [congrArg (fun s => x*s) he]
  have hδ0 : 0 ≤ δ :=
    nonneg_of_mul_nonneg_left (hδ.ge.trans' (mul_nonneg hw hd.le)) (neg_pos.mpr hy)
  refine ⟨t,δ,ht0,by linarith,hδ0,?_,by unfold δ; ring,he.symm⟩
  intro hw'
  exact pos_of_mul_pos_left ((mul_pos hw' hd).trans_eq hδ.symm) (neg_pos.mpr hy).le

end Prismatoid.Cuts
