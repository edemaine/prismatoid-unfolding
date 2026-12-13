import PrismatoidAssembly
import Mathlib.Analysis.Convex.Join

/-!
Angular sectors of the developed upper triangles. The common bottom
vertex is the origin. Angles are lifted to ℝ, including for a sector
that crosses the positive horizontal axis.
-/

noncomputable section

namespace Prismatoid.Sectors

open Real Set Petals

variable {x y l r L R t u v : ℝ} {a b c p : Point}

def tangent (x : ℝ) (a : Point) := proj (x+π/2) a

def Polar (x : ℝ) (a : Point) : Prop := ∃ u : ℝ, 0 < u ∧ a = frame x u 0

theorem proj_frame (x y u : ℝ) : proj x (frame y u 0) = u * cos (y-x) := by
  rw [frame_proj,← neg_sub y x,cos_neg]
  ring

theorem tangent_frame (x y u v : ℝ) :
    tangent x (frame y u v) = u*sin (y-x)+v*cos (y-x) := by
  rw [tangent,frame_proj,show x+π/2-y = π/2-(y-x) by ring,
    cos_pi_div_two_sub,sin_pi_div_two_sub]

theorem tangent_polar (x y u : ℝ) : tangent x (frame y u 0) = u * sin (y-x) := by
  rw [tangent_frame,zero_mul,add_zero]

theorem tangent_plus (x : ℝ) (a b : Point) :
    tangent x (a+b) = tangent x a + tangent x b := proj_plus _ _ _

theorem tangent_linear (x u v : ℝ) (a b : Point) :
    tangent x (u • a + v • b) = u*tangent x a + v*tangent x b :=
  proj_linear _ _ _ _ _

theorem tangent_smul (x u : ℝ) (a : Point) : tangent x (u • a) = u*tangent x a := by
  simpa using tangent_linear x u 0 a 0

theorem point_frame (x : ℝ) (a : Point) : frame x (proj x a) (tangent x a) = a := by
  unfold tangent proj frame
  rw [cos_add_pi_div_two,sin_add_pi_div_two]
  apply Prod.ext
  · simp only
    linarith only [congrArg (fun s => a.1*s) (sin_sq_add_cos_sq x)]
  · simp only
    linarith only [congrArg (fun s => a.2*s) (sin_sq_add_cos_sq x)]

theorem proj_rotate (x y : ℝ) (a : Point) :
    proj x a = proj y a * cos (x-y) + tangent y a * sin (x-y) := by
  exact (congrArg (proj x) (point_frame y a).symm).trans (frame_proj x y _ _)

theorem Polar.radial (ha : Polar x a) : 0 < proj x a ∧ tangent x a = 0 := by
  obtain ⟨u,hu,rfl⟩ := ha
  simp [proj_frame,tangent_polar,hu]

theorem Polar.ne_zero (ha : Polar x a) : a ≠ 0 := by
  intro he
  have hh := ha.radial.1
  simp [he,proj] at hh

theorem Polar.smul (ha : Polar x a) (ht : 0 < t) : Polar x (t • a) := by
  obtain ⟨u,hu,rfl⟩ := ha
  refine ⟨t*u,mul_pos ht hu,?_⟩
  ext <;> simp [frame,mul_assoc]

theorem Polar.positive (ha : Polar x a) (hl : y-π/2 < x) (hr : x < y+π/2) :
    0 < proj y a := by
  obtain ⟨u,hu,rfl⟩ := ha
  rw [proj_frame]
  exact mul_pos hu (cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)

theorem Polar.near (ha : Polar x a) (hl : y-3*π/2 < x) (hr : x < y+3*π/2)
    (hp : 0 < proj y a) : y-π/2 < x ∧ x < y+π/2 := by
  obtain ⟨u,hu,rfl⟩ := ha
  rw [proj_frame] at hp
  have pos := pos_of_mul_pos_right hp hu.le
  constructor
  · by_contra! h
    rw [← cos_neg (x-y)] at pos
    exact pos.not_ge (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
  · by_contra! h
    exact pos.not_ge (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))

theorem Polar.left (ha : Polar x a) (hl : y < x) (hr : x < y+π) :
    0 < tangent y a := by
  obtain ⟨u,hu,rfl⟩ := ha
  rw [tangent_polar]
  exact mul_pos hu (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem Polar.right (ha : Polar x a) (hl : y-π < x) (hr : x < y) :
    tangent y a < 0 := by
  obtain ⟨u,hu,rfl⟩ := ha
  rw [tangent_polar]
  exact mul_neg_of_pos_of_neg hu (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

theorem Polar.unique (ha : Polar x a) (hb : Polar y a)
    (hl : y-2*π < x) (hr : x < y+2*π) : x = y := by
  have avoid {u v : ℝ} (hu : Polar u a) (hv : Polar v a) (he : u < v) (hw : v < u+2*π) :
      False := by
    rcases le_or_gt (v-u) π with h | h
    · have h₁ := hv.near (y := u) (by linarith [pi_pos]) (by linarith [pi_pos]) hu.radial.1
      exact (hv.left he (by linarith [h₁.2,pi_pos])).ne' hu.radial.2
    obtain ⟨t,ht,eq⟩ := hv
    have hh := hu.radial.2
    rw [eq,tangent_polar,← sin_sub_two_pi] at hh
    exact (mul_neg_of_pos_of_neg ht
      (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))).ne hh
  exact le_antisymm (le_of_not_gt (fun h => avoid hb ha h hr))
    (le_of_not_gt (fun h => avoid ha hb h (by linarith)))

theorem coefficients (hp : p ∈ triangle 0 a b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ p = u • a + v • b := by
  rw [triangle,← convexJoin_singleton_segment,mem_convexJoin] at hp
  obtain ⟨_,rfl,_,⟨x,y,hx,hy,hxy,rfl⟩,r,t,hr,ht,hrt,rfl⟩ := hp
  refine ⟨t*x,t*y,mul_nonneg ht hx,mul_nonneg ht hy,?_,?_⟩
  · rw [← mul_add, hxy,mul_one]
    linarith
  · simp [smul_add,mul_smul]

theorem interpolate {u v : ℝ} (ha : Polar x a) (hb : Polar y b)
    (ho : x < y) (hw : y-x < π) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hn : u • a + v • b ≠ 0) :
    ∃ t ∈ Icc x y, Polar t (u • a + v • b) := by
  let m := (x+y)/2
  have hpm : 0 < proj m (u • a + v • b) := by
    have h1 := ha.positive (y := m) (by unfold m; linarith) (by unfold m; linarith)
    have h2 := hb.positive (y := m) (by unfold m; linarith) (by unfold m; linarith)
    rw [proj_linear]
    rcases hu.eq_or_lt with he | he
    · have h : 0 < v := hv.lt_of_ne fun e => hn (by simp [← he,← e])
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu h1.le) (mul_pos h h2)
    · exact add_pos_of_pos_of_nonneg (mul_pos he h1) (mul_nonneg hv h2.le)
  have hc : Continuous (fun t => -tangent t (u • a + v • b)) := by
    unfold tangent proj
    fun_prop
  have h₁ : -tangent x (u • a + v • b) ≤ 0 := by
    rw [tangent_linear,ha.radial.2,mul_zero,zero_add]
    exact neg_nonpos.mpr (mul_nonneg hv (hb.left ho (by linarith)).le)
  have h₂ : 0 ≤ -tangent y (u • a + v • b) := by
    rw [tangent_linear,hb.radial.2,mul_zero,add_zero]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hu (ha.right (by linarith) ho).le)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc ho.le hc.continuousOn
    (show 0 ∈ Icc (-tangent x (u • a + v • b)) (-tangent y (u • a + v • b)) from ⟨h₁,h₂⟩)
  have ht0 := neg_eq_zero.mp ht'
  refine ⟨t,ht,proj t (u • a + v • b),?_,?_⟩
  · rw [proj_rotate m t,ht0,zero_mul,add_zero] at hpm
    exact pos_of_mul_pos_left hpm (cos_pos_of_mem_Ioo
      ⟨by unfold m; linarith [ht.2],by unfold m; linarith [ht.1]⟩).le
  · rw [← ht0,point_frame]

/-- The two boundary angles of the gap are in the open semicircles
of their normals. A fan lies between them, strictly short of the far rib. -/
structure Sector (L R l r : ℝ) : Prop where
  gap : L < R
  short : R-L < π
  start : L-π/2 < l ∧ l < L+π/2
  stop : R-π/2 < r ∧ r < R+π/2
  order : l < r

theorem Sector.width (s : Sector L R l r) : r-l < 2*π := by
  linarith [s.start.1,s.stop.2,s.short]

theorem Sector.outside (s : Sector L R l r) (hp : Polar t p) (hl : l ≤ t) (hr : t ≤ r) :
    0 < proj L p ∨ 0 < proj R p := by
  rcases lt_or_ge t (L+π/2) with h | h
  · exact Or.inl (hp.positive (s.start.1.trans_le hl) h)
  · exact Or.inr (hp.positive (by linarith [s.short]) (hr.trans_lt s.stop.2))

theorem Sector.unique (s : Sector L R l r)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (h₁ : Polar x p) (h₂ : Polar y p) : x = y :=
  h₁.unique h₂ (by linarith [s.width,hx.1,hy.2]) (by linarith [s.width,hx.2,hy.1])

structure Wedge (x y : ℝ) (a b : Point) : Prop where
  left : Polar x a
  right : Polar y b
  less : x < y
  width : y-x < π

def rib (a : Point) : Set Point := {p | ∃ s ∈ Icc (0 : ℝ) 1, p = s • a}

theorem Wedge.polar (w : Wedge x y a b) (hp : p ∈ triangle 0 a b) (hn : p ≠ 0) :
    ∃ t ∈ Icc x y, Polar t p := by
  obtain ⟨u,v,hu,hv,_,rfl⟩ := coefficients hp
  exact interpolate w.left w.right w.less w.width hu hv hn

theorem Wedge.left_contact (w : Wedge x y a b) (hp : p ∈ triangle 0 a b)
    (hd : Polar x p) : p ∈ rib a := by
  obtain ⟨u,v,hu,hv,hw,rfl⟩ := coefficients hp
  have he := hd.radial.2
  rw [tangent_linear,w.left.radial.2,mul_zero,zero_add] at he
  have h0 := (mul_eq_zero.mp he).resolve_right
    (w.right.left w.less (by linarith [w.width])).ne'
  exact ⟨u,⟨hu,by linarith⟩,by rw [h0,zero_smul,add_zero]⟩

theorem Wedge.right_contact (w : Wedge x y a b) (hp : p ∈ triangle 0 a b)
    (hd : Polar y p) : p ∈ rib b := by
  obtain ⟨u,v,hu,hv,hw,rfl⟩ := coefficients hp
  have he := hd.radial.2
  rw [tangent_linear,w.right.radial.2,mul_zero,add_zero] at he
  have h0 := (mul_eq_zero.mp he).resolve_right
    (w.left.right (by linarith [w.width]) w.less).ne
  exact ⟨v,⟨hv,by linarith⟩,by rw [h0,zero_smul,zero_add]⟩

/-- Ordered triangles meet off the pivot only in equal endpoint
directions, and then only on the respective two rib segments. -/
theorem Wedge.contact {d : Point} (w : Wedge x y a b) (w' : Wedge u v c d)
    (ho : y ≤ u) (hw : v-x < 2*π)
    (hp : p ∈ triangle 0 a b) (hp' : p ∈ triangle 0 c d) (hn : p ≠ 0) :
    y = u ∧ p ∈ rib b ∧ p ∈ rib c := by
  obtain ⟨s,hs,h⟩ := w.polar hp hn
  obtain ⟨s',hs',h'⟩ := w'.polar hp' hn
  have e := h.unique h' (by linarith [hs.1,hs'.2]) (by linarith [hs.2,hs'.1,pi_pos])
  have ey : y = s := by linarith [hs.2,hs'.1]
  have eu : u = s' := by linarith [hs.2,hs'.1]
  exact ⟨by linarith,w.right_contact hp (ey.symm ▸ h),w'.left_contact hp' (eu.symm ▸ h')⟩

structure InSector (L R l r x y : ℝ) (a b : Point) : Prop where
  sector : Sector L R l r
  wedge : Wedge x y a b
  start : l ≤ x
  stop : y < r

theorem InSector.polar (f : InSector L R l r x y a b)
    (hp : p ∈ triangle 0 a b) (hn : p ≠ 0) :
    ∃ t ∈ Ico l r, Polar t p := by
  obtain ⟨t,ht,h⟩ := f.wedge.polar hp hn
  exact ⟨t,⟨f.start.trans ht.1, ht.2.trans_lt f.stop⟩,h⟩

theorem InSector.outside (f : InSector L R l r x y a b)
    (hp : p ∈ triangle 0 a b) (hn : p ≠ 0) : 0 < proj L p ∨ 0 < proj R p := by
  obtain ⟨t,ht,h⟩ := f.polar hp hn
  exact f.sector.outside h ht.1 ht.2.le

theorem InSector.far_rib (f : InSector L R l r x y a b)
    (hp : p ∈ triangle 0 a b) : ¬Polar r p := by
  intro h
  obtain ⟨t,ht,h'⟩ := f.polar hp h.ne_zero
  exact ht.2.ne (f.sector.unique ⟨ht.1,ht.2.le⟩ ⟨f.sector.order.le,le_rfl⟩ h' h)

theorem InSector.near_rib (f : InSector L R l r x y a b)
    (hp : p ∈ triangle 0 a b) (h : Polar l p) :
    l = x ∧ p ∈ rib a := by
  obtain ⟨t,ht,h'⟩ := f.wedge.polar hp h.ne_zero
  have e := f.sector.unique ⟨le_rfl,f.sector.order.le⟩
    ⟨f.start.trans ht.1, ht.2.trans f.stop.le⟩ h h'
  have he := le_antisymm f.start (ht.1.trans_eq e.symm)
  exact ⟨he,f.wedge.left_contact hp (he ▸ h)⟩


end Prismatoid.Sectors
