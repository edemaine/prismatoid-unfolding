import PrismatoidSectors
import PrismatoidDevelopment

/-!
The outward rays at the two ends of a bottom normal gap. Coordinates
are relative to the common pivot. L is the root in the travel frame.
The opposite-ray proof applies to all gaps shorter than π. It uses the
two exposed vertices of the original lid and the fan envelope.
-/

noncomputable section

namespace Prismatoid.Rays

open Real Set Petals Sectors

variable {x y l r L R t u v α s h : ℝ} {a b c p e z : Point}

/-- The open extension past a native tip e. -/
def Beyond (L : ℝ) (e p : Point) : Prop := ∃ t : ℝ, 0 < t ∧ p = e + frame L t 0

theorem Beyond.projections (h : Beyond L e p) :
    proj L e < proj L p ∧ tangent L p = tangent L e := by
  obtain ⟨t,ht,rfl⟩ := h
  simp [proj_plus,tangent_plus,proj_frame,tangent_polar,ht]

/-- At the initial ray a positive tangential coordinate already suffices.
Every point beyond the tip lies strictly before the attached rib. -/
theorem initial_angle (f : InSector L R l r x y a b)
    (he : Polar l e) (hq : 0 < tangent L e)
    (hp : p ∈ triangle 0 a b) : ¬Beyond L e p := by
  intro h
  have hL := f.sector.start
  have h₁ : L < l := by
    rcases lt_trichotomy l L with h' | h' | h'
    · linarith [he.right (by linarith [hL.1,pi_pos]) h']
    · rw [h'] at he
      linarith [he.radial.2]
    · exact h'
  have h₂ := (he.positive hL.1 hL.2).trans h.projections.1
  have hn : p ≠ 0 := by
    intro g
    simp [g,proj] at h₂
  obtain ⟨t,ht,hp'⟩ := f.polar hp hn
  have h₃ := hp'.near (y := L) (by linarith [ht.1,pi_pos])
    (by linarith [ht.2,f.sector.stop.2,f.sector.short]) h₂
  have h₄ : 0 ≤ tangent l p := by
    rcases ht.1.eq_or_lt with h' | h'
    · rw [h',hp'.radial.2]
    · exact (hp'.left h' (by linarith [h₃.2,pi_pos])).le
  obtain ⟨u,hu,rfl⟩ := h
  rw [tangent_plus,he.radial.2,zero_add,tangent_polar] at h₄
  exact h₄.not_gt (mul_neg_of_pos_of_neg hu (sin_neg_of_neg_of_neg_pi_lt
    (by linarith) (by linarith [hL.2,pi_pos])))

/-- At the far ray with nonpositive tangential coordinate the direction
is at or beyond the terminal rib, even for the tip itself. -/
theorem terminal_angle (f : InSector L R l r x y a b)
    (he : Polar r e) (hq : tangent R e ≤ 0)
    (hp : p ∈ triangle 0 a b) (hu : 0 ≤ u) : p ≠ e + frame R u 0 := by
  intro h
  have hR := f.sector.stop
  have h₁ : r ≤ R := by
    by_contra! h'
    exact hq.not_gt (he.left h' (by linarith [hR.2,pi_pos]))
  have h₂ : 0 < proj R p := by
    rw [h,proj_plus,proj_frame,sub_self,cos_zero,mul_one]
    exact add_pos_of_pos_of_nonneg (he.positive hR.1 hR.2) hu
  have hn : p ≠ 0 := by
    intro g
    simp [g,proj] at h₂
  obtain ⟨t,ht,hp'⟩ := f.polar hp hn
  have h₃ := hp'.near (y := R)
    (by linarith [ht.1,f.sector.start.1,f.sector.short]) (by linarith [ht.2,pi_pos]) h₂
  have h₄ := hp'.right (by linarith [h₃.1,pi_pos]) ht.2
  rw [h,tangent_plus,he.radial.2,zero_add,tangent_polar] at h₄
  exact h₄.not_ge (mul_nonneg hu (sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith [hR.1,pi_pos])))

/-- The upper vertex c maximizes at α and z maximizes at R.
This reciprocal support comparison gives the tangential order
up to one quarter-turn back, without summing edge lengths. -/
theorem support_order (hw : R-π/2 ≤ α) (ha : α < R)
    (hc : proj α z ≤ proj α c) (hz : proj R c ≤ proj R z) :
    tangent R c ≤ tangent R z := by
  rw [proj_rotate α R z,proj_rotate α R c] at hc
  have hcos := cos_nonneg_of_neg_pi_div_two_le_of_le
    (show -(π/2) ≤ α-R by linarith) (by linarith [pi_pos])
  have hsin := sin_neg_of_neg_of_neg_pi_lt
    (show α-R < 0 by linarith) (by linarith [pi_pos])
  exact le_of_mul_le_mul_right
    (by linarith only [hc,mul_le_mul_of_nonneg_right hz hcos] :
      tangent R c * -sin (α-R) ≤ tangent R z * -sin (α-R)) (neg_pos.mpr hsin)

/-- The developed endpoint a comes from a vertex c exposed at α.
If the upper edge at R is included, z is its outgoing endpoint.
For an excluded edge at R, one can always use α < R. -/
def Endpoint (L R : ℝ) (z a : Point) : Prop :=
  ∃ (c : Point) (α s u : ℝ),
    L ≤ s ∧ s ≤ α ∧ α ≤ R ∧ s < R ∧ 0 < u ∧ a = c + frame s u 0 ∧
    0 < proj s a ∧ proj α z ≤ proj α c ∧ proj R c ≤ proj R z ∧
    (α = R → tangent R c ≤ tangent R z)

theorem from_native (hh : 0 < h) (hs : L ≤ s) (ha : s ≤ α) (hb : α ≤ R) (hr : s < R)
    (he : a = Development.nativeTip h c.1 c.2 s)
    (hc : proj α z ≤ proj α c) (hz : proj R c ≤ proj R z)
    (ht : α = R → tangent R c ≤ tangent R z) : Endpoint L R z a := by
  let g := Development.gap c.1 c.2 s
  have h₁ : a = c + frame s (Development.offset h g) 0 := by
    rw [he]
    ext <;> simp [Development.nativeTip,frame,g]
  refine ⟨c,α,s,Development.offset h g,hs,ha,hb,hr,Development.offset_pos hh g,h₁,?_,hc,hz,ht⟩
  have h₂ : proj s c = g := by unfold proj g Development.gap; ring
  rw [h₁,proj_plus,proj_frame,sub_self,cos_zero,mul_one,h₂,Development.offset]
  linarith [Development.H_pos hh g]

/-- A developed endpoint pointing beyond R would have a strictly
smaller tangential coordinate than the bounding ray. -/
theorem Endpoint.strict (h : Endpoint L R z a) (hw : R-L < π)
    (ha : Polar x a) (hl : R < x) (hr : x < R+π/2) :
    tangent R a < tangent R z := by
  obtain ⟨c,α,s,u,hs,he,hb,hs',hu,eq,hp,hc,hz,ht⟩ := h
  have h₁ := ha.near (y := s) (by linarith [pi_pos]) (by linarith) hp
  have h₂ : tangent R c ≤ tangent R z := by
    rcases hb.eq_or_lt with h' | h'
    · exact ht h'
    · exact support_order (by linarith [h₁.2]) h' hc hz
  rw [eq,tangent_plus,tangent_polar]
  exact lt_of_lt_of_le (add_lt_of_neg_right _
    (mul_neg_of_pos_of_neg hu (sin_neg_of_neg_of_neg_pi_lt
      (by linarith) (by linarith)))) h₂

theorem Endpoint.below (h : Endpoint L R z a) (hw : R-L < π)
    (ha : Polar x a) (hl : R-π < x) (hr : x < R+π/2) (hq : 0 < tangent R z) :
    tangent R a < tangent R z := by
  rcases lt_trichotomy x R with h' | h' | h'
  · exact (ha.right hl h').trans hq
  · rw [← h',ha.radial.2]
    exact h' ▸ hq
  · exact h.strict hw ha h' hr

/-- Both developed endpoints have the envelope representation. The
terminal ray keeps the tangential coordinate of its original support z.
Any contact would put the contact's angle past R, hence both endpoints
past R-π. Both would then be strictly below the ray. -/
theorem terminal_positive (f : InSector L R l r x y a b)
    (he : Polar r e) (hz : tangent R e = tangent R z)
    (ha : Endpoint L R z a) (hb : Endpoint L R z b)
    (hq : 0 < tangent R e) (hp : p ∈ triangle 0 a b) (hu : 0 ≤ u) :
    p ≠ e + frame R u 0 := by
  intro h
  have hR := f.sector.stop
  have h₂ : 0 < proj R p := by
    rw [h,proj_plus,proj_frame,sub_self,cos_zero,mul_one]
    exact add_pos_of_pos_of_nonneg (he.positive hR.1 hR.2) hu
  have hn : p ≠ 0 := by
    intro g
    simp [g,proj] at h₂
  have ht : tangent R p = tangent R z := by
    rw [h,tangent_plus,tangent_polar,sub_self,sin_zero,mul_zero,add_zero,hz]
  rw [hz] at hq
  obtain ⟨t,ht',hp'⟩ := f.wedge.polar hp hn
  have h₃ := hp'.near (y := R)
    (by linarith [ht'.1,f.start,f.sector.start.1,f.sector.short])
    (by linarith [ht'.2,f.stop,hR.2,pi_pos]) h₂
  have h₄ : R < t := by
    rcases lt_trichotomy t R with g | g | g
    · linarith [hp'.right (by linarith [h₃.1,pi_pos]) g]
    · rw [g] at hp'
      linarith [hp'.radial.2]
    · exact g
  have h₅ := ha.below f.sector.short f.wedge.left
    (by linarith [ht'.2,f.wedge.width]) (by linarith [ht'.1,ht'.2,hR.2,f.stop]) hq
  have h₆ := hb.below f.sector.short f.wedge.right
    (by linarith [ht'.2,pi_pos]) (f.stop.trans hR.2) hq
  exact ht.not_lt (tri_lt (d := R+π/2) hp (by simpa [proj,tangent] using hq) h₅ h₆)

theorem terminal (f : InSector L R l r x y a b)
    (he : Polar r e) (hz : tangent R e = tangent R z)
    (ha : Endpoint L R z a) (hb : Endpoint L R z b)
    (hp : p ∈ triangle 0 a b) (hu : 0 ≤ u) :
    p ≠ e + frame R u 0 := by
  rcases le_or_gt (tangent R e) 0 with hq | hq
  · exact terminal_angle f he hq hp hu
  · exact terminal_positive f he hz ha hb hq hp hu

/-- Strict advance of the chain from the root in the tangent direction.
An unchanged endpoint is allowed at the start. -/
def Advances (L : ℝ) (e a : Point) : Prop :=
  a = e ∨ tangent L e < tangent L a

theorem initial_progress (h₁ : 0 < proj L e) (hq : tangent L e ≤ 0)
    (ha : Advances L e a) (hb : Advances L e b)
    (hp : p ∈ triangle 0 a b) : ¬Beyond L e p := by
  intro h
  obtain ⟨u,v,hu,hv,hw,rfl⟩ := coefficients hp
  obtain ⟨h₂,h₃⟩ := h.projections
  rw [tangent_linear] at h₃
  have h₄ (w : ℝ) (hw : 0 ≤ w) (c : Point) (hc : Advances L e c) :
      w*tangent L e ≤ w*tangent L c := by
    rcases hc with rfl | h'
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left h'.le hw
  have h₅ := mul_le_mul_of_nonpos_right hw hq
  rw [add_mul,one_mul] at h₅
  have h₆ (w : ℝ) (hw : 0 ≤ w) (c : Point) (hc : Advances L e c)
      (ht : w*tangent L c ≤ w*tangent L e) : w*proj L c = w*proj L e := by
    rcases hc with rfl | h'
    · rfl
    · rcases hw.eq_or_lt with g | g
      · simp [← g]
      · exact (ht.not_gt (mul_lt_mul_of_pos_left h' g)).elim
  have ha' := h₆ u hu a ha (by linarith only [h₃,h₅,h₄ v hv b hb])
  have hb' := h₆ v hv b hb (by linarith only [h₃,h₅,h₄ u hu a ha])
  rw [proj_linear,ha',hb',← add_mul] at h₂
  exact h₂.not_ge (mul_le_of_le_one_left h₁.le hw)

theorem initial (f : InSector L R l r x y a b) (he : Polar l e)
    (h₁ : (Advances L e a ∧ Advances L e b) ∨
      (proj L a ≤ proj L e ∧ proj L b ≤ proj L e))
    (hp : p ∈ triangle 0 a b) : ¬Beyond L e p := by
  have h' := he.positive f.sector.start.1 f.sector.start.2
  rcases h₁ with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rcases le_or_gt (tangent L e) 0 with hq | hq
    · exact initial_progress h' hq ha hb hp
    · exact initial_angle f he hq hp
  · intro h
    exact h.projections.1.not_ge
      (tri_le hp (by simpa [proj] using h'.le) ha hb)


end Prismatoid.Rays
