import PrismatoidFanPatch
import PrismatoidReflection
import PrismatoidContacts

/-!
The developed fan triangles of the arc test, compared to the
reflected polygon. The angular bounds, the root projection for a
nonpositive turn and the pivot-altitude tests are derived here.
-/

noncomputable section

namespace Prismatoid.FanChain.Fan

open Set Real Petals Sectors ArcTest FanMotion Coordinates
open TurnedFan Contacts

variable {f : Fan} {h x y r d η v : ℝ} {p : Point}

/-- In the travel frame d is the reference normal, η is the original
hinge normal and d+r is the reflection parameter. The first alternative
for span covers ordinary fans away from the hinge. The second covers
the initial fan, including either sign of the turn. -/
structure Near (f : Fan) (h d r η : ℝ) : Prop where
  reference : d < π/2
  near : f.L-d < π/2
  cone : ∀ i ∈ f.s, d ≤ i ∧ η ≤ i ∧ i ≤ 2*π+η
  side : (0 < r ∧ r ≤ η) ∨ (η ≤ r ∧ r ≤ 0)
  span :
    (d+r ≤ 2*f.L ∧ ∀ i, f.takes i → i-f.L ≤ π/2) ∨
    (f.L = 0 ∧ f.takes η ∧ d+r = η+angleAt h f.upper f.L η ∧
      ((∀ i, f.takes i → i ≤ π/2) ∨
       (0 ≤ d ∧ d = angleAt h f.upper f.L η ∧ ∀ i, f.takes i → i-η ≤ π/2)))

theorem Near.bounds (n : Near f h d r η) (hi : x ∈ f.s) :
    d ≤ x ∧ r ≤ x ∧ x ≤ 2*π+r := by
  obtain ⟨hu,hv,hw⟩ := n.cone x hi
  have h₁ : x ≤ 2*π := (f.cap.cap.angle _ hi).2
  have h₂ := (f.cap.strict _ hi).1
  rcases n.side with hs | hs
  · exact ⟨hu,hs.2.trans hv,by linarith [hs.1]⟩
  · exact ⟨hu,by linarith [hs.2],by linarith [hs.1]⟩

theorem Near.low (n : Near f h d r η) (hi : x ∈ f.s)
    (he : x = r) : sin (η-x) = 0 := by
  have e : η = x := by
    rcases n.side with hs | hs
    · linarith [(n.cone _ hi).2.1,hs.2]
    · linarith [(f.cap.strict _ hi).1,hs.2]
  rw [e,sub_self,sin_zero]

theorem Near.high (n : Near f h d r η) (hi : x ∈ f.s)
    (he : x = 2*π+r) : sin (η-x) = 0 := by
  have e : x = 2*π+η := by
    rcases n.side with hs | hs
    · have h₁ : x ≤ 2*π := (f.cap.cap.angle _ hi).2
      linarith [hs.1]
    · linarith [(n.cone _ hi).2.2,hs.1]
  rw [e,show η-(2*π+η) = -(2*π) by ring,sin_neg,sin_two_pi,neg_zero]

theorem Near.fits (hh : 0 < h) (n : Near f h d r η) : f.fits h := by
  rcases n.span with hs | ⟨hl,_,_,hs | ⟨hd,he,hw⟩⟩
  · exact f.short hh hs.2
  · exact f.short hh (fun i hi => by linarith [hs _ hi])
  · exact f.special hh (x := η) (by linarith) (by linarith [n.reference])
      (fun i hi => (n.cone i hi.1).2.1) hw

theorem Near.width (n : Near f h d r η) (hx : f.takes x) (hy : f.takes y) : x-y ≤ π/2 := by
  rcases n.span with hs | ⟨hl,_,_,hs | ⟨_,_,hw⟩⟩
  · linarith [hs.2 _ hx,hy.2.1]
  · linarith [hs _ hx,hy.2.1]
  · linarith [hw _ hx,(n.cone _ hy.1).2.1]

theorem Near.arc (hh : 0 < h) (n : Near f h d r η) (hx : f.takes x) :
    f.L-f.γ h x < π/2 ∧ f.γ h x-d ≤ π ∧ d+r ≤ x+f.γ h x ∧
    (d+r = x+f.γ h x → x = η) := by
  rw [γ,ite_eq_right (not_le.mpr hx.2.1)]
  obtain ⟨h₁,h₂⟩ := angle_root_bounds hh f.compact hx.2.1
  rcases n.span with hs | ⟨hl,_,he,hw⟩
  · have hb := hs.2 _ hx
    exact ⟨by linarith,by linarith [n.near],by linarith [hs.1],by intro; linarith [hs.1]⟩
  have h₃ : d+r ≤ x+angleAt h f.upper f.L x ∧ (d+r = x+angleAt h f.upper f.L x → x = η) := by
    rcases (n.cone _ hx.1).2.1.eq_or_lt with e | e
    · rw [e] at he
      exact ⟨he.le,fun _ => e.symm⟩
    · have ht := (contraction hh f.compact f.L e).1
      exact ⟨by linarith, by intro; linarith⟩
  refine ⟨?_,?_,h₃⟩
  · rcases hw with hw | ⟨hd,hd',hw⟩
    · linarith [hw _ hx]
    rcases (n.cone _ hx.1).2.1.eq_or_lt with e | e
    · rw [e] at hd'
      linarith [pi_pos]
    · linarith [hw _ hx,(contraction hh f.compact f.L e).1]
  · rcases hw with hw | ⟨hd,hd',hw⟩
    · linarith [hw _ hx,n.near]
    rcases (n.cone _ hx.1).2.1.eq_or_lt with e | e
    · rw [e] at hd'
      linarith [pi_pos]
    · linarith [hw _ hx,(contraction hh f.compact f.L e).2,pi_pos]

theorem Near.frame (hh : 0 < h) (n : Near f h d r η) (hx : f.takes x) :
    Frame f.s (f.γ h) f.L d r x := by
  refine ⟨f.start,n.reference,n.near,⟨hx.1,hx.2.1⟩,
    fun _ hi => n.bounds hi,fun i _ hi => by simp [γ,hi],?_,?_⟩
  · intro i hi hli hix
    obtain ⟨h₁,h₂,h₃,_⟩ := n.arc hh (f.prior_arc hx hi hli hix)
    exact ⟨h₁,h₂,h₃⟩
  · intro i hi hli hix k hk hlk hkx
    have ht := f.prior_arc hx hi hli hix
    have hu := f.prior_arc hx hk hlk hkx
    rw [γ,γ,ite_eq_right (not_le.mpr hli),ite_eq_right (not_le.mpr hlk)]
    rcases lt_trichotomy i k with h | h | h
    · linarith [n.width hu ht,(contraction hh f.compact f.L h).1]
    · rw [h,sub_self]; linarith [pi_pos]
    · exact (contraction hh f.compact f.L h).2.le.trans (n.width ht hu)

theorem Near.hinge (hh : 0 < h) (n : Near f h d r η) (hx : f.takes x) :
    Hinge f.s (f.γ h) d r x η := by
  refine ⟨fun _ hi => n.low hi,fun _ hi => n.high hi,?_⟩
  intro i hi hix he
  rcases le_or_gt i f.L with h | h
  · rw [γ,ite_eq_left h] at he
    obtain ⟨hd,hr,_⟩ := n.bounds hi
    exact n.low hi (by linarith)
  · have h' := (n.arc hh (f.prior_arc hx hi h hix)).2.2.2 he.symm
    rw [h',sub_self,sin_zero]

/-- The two scalar bounds required from the base and its native face. -/
structure Below (f : Fan) (h d v : ℝ) : Prop where
  offset : 0 < v
  pivot : proj d f.b < v*cos d
  tip : proj d (f.attached h) ≤ v*cos d
  tight : proj d (f.attached h) = v*cos d → f.L = 0

theorem attached_eq (f : Fan) (h : ℝ) :
    f.attached h = Assembly.afterVertex f.s f.ℓ f.L + frame f.L (f.u h) 0 := by
  unfold attached tip u
  rw [← add_assoc]
  simp [initial,z]

theorem Below.native (hh : 0 < h) (hl : f.L < π/2)
    {G : ℝ} (hg : G ≤ proj f.L f.initial) (hb : proj 0 f.b ≤ -G) :
    Below f h 0 (Development.offset h G) := by
  have h₁ := Development.offset_pos hh G
  have h₂ : f.u h ≤ Development.offset h G := (Development.offset_anti hh).antitone hg
  have h₃ : 0 < f.u h := Development.offset_pos hh _
  have h₄ : proj 0 (Assembly.afterVertex f.s f.ℓ f.L) ≤ 0 := by
    simpa [proj] using Assembly.native_x f.cap.cap (show f.L ≤ π by linarith [pi_pos])
  have h₅ := (mul_le_of_le_one_right h₃.le (cos_le_one f.L)).trans h₂
  constructor
  · exact h₁
  · rw [cos_zero,mul_one,Development.offset]
    linarith only [hb,Development.H_pos hh G]
  · rw [attached_eq,proj_plus,proj_frame,sub_zero,cos_zero,mul_one]
    linarith
  · rw [attached_eq,proj_plus,proj_frame,sub_zero,cos_zero,mul_one]
    intro e
    rcases f.start.eq_or_lt with h | h
    · exact h.symm
    · have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl (show f.L ≤ π by linarith [pi_pos]) h
      rw [cos_zero] at hc
      linarith only [h₂,h₄,e,mul_lt_mul_of_pos_left hc h₃]

theorem Near.separates (hh : 0 < h) (n : Near f h d r η) (hb : Below f h d v)
    (hx : f.takes x) :
    Clears (f.triangleAt h x) (lid f.s f.ℓ id (d+r) v) := by
  have ho := hb.tip
  rw [attached_eq] at ho
  obtain ⟨φ,hc,hs⟩ := TurnedFan.separates f.cap.cap (n.frame hh hx)
    hb.offset.le ho hb.pivot (fun _ hi hl hr => f.start_above_pivot hh (f.prior_arc hx hi hl hr))
  exact ⟨φ,hc,fun y hy z hz => (hs z hz).2 y hy⟩

theorem Near.line (hh : 0 < h) (n : Near f h d r η) (hb : Below f h d v)
    (hx : f.takes x) {a : ℝ} (hi : Hinge f.s (f.γ h) d r x a)
    (hp : p ∈ f.triangleAt h x) (hz : p ∈ lid f.s f.ℓ id (d+r) v) :
    f.L = 0 ∧ proj (d+r-a) p = v*cos (d+r-a) := by
  have ho := hb.tip
  have he := hb.tight
  rw [attached_eq] at ho he
  exact fan_contact f.cap.cap (n.frame hh hx) hi f.cap.strict hb.offset.le ho he hb.pivot
    (fun _ ha hl hr => f.start_above_pivot hh (f.prior_arc hx ha hl hr)) hz hp

def lifted (η : ℝ) := if 0 < η then η else 2*π+η

/-- Equality in the comparison confines the contact to the actual
hinge segment of the reflected lid. -/
theorem Near.contact (hh : 0 < h) (n : Near f h d r η) (hb : Below f h d v)
    (hx : f.takes x) (hp : p ∈ f.triangleAt h x) (hz : p ∈ lid f.s f.ℓ id (d+r) v) :
    f.L = 0 ∧ p ∈ Reflection.hinge f.s f.ℓ (d+r) v (lifted η) := by
  obtain ⟨he,hp'⟩ := n.line hh hb hx (n.hinge hh hx) hp hz
  have hs := Reflection.supports_zero f.cap (fun i hi => (n.cone i hi).2)
  have hw : x ≤ 2*π := (f.cap.cap.angle _ hx.1).2
  obtain ⟨_,h₁,h₂⟩ := n.cone _ hx.1
  refine ⟨he,?_⟩
  unfold lifted
  split
  · next h' => exact (Reflection.on_edge f.cap ⟨h',h₁.trans hw⟩ hs hz).mp hp'
  · next h' => exact (Reflection.on_edge_reverse f.cap
      ⟨by linarith [(f.cap.strict _ hx.1).1],le_of_not_gt h'⟩ hs hz).mp hp'

/-- In the reverse frame for a strictly negative turn, even a wide
hinge can touch this fan only at its starting tip. The extremal
support is a single point, detected by two independent projections. -/
theorem Near.reverse_point (hh : 0 < h) (n : Near f h 0 r η) (hb : Below f h 0 v)
    (hx : f.takes x) (hr : η < r) (hr' : r < 0)
    (hp : p ∈ f.triangleAt h x) (hz : p ∈ lid f.s f.ℓ id (0+r) v) :
    f.L = 0 ∧ p = (v,0) := by
  have hi (a : ℝ) : Hinge f.s (f.γ h) 0 r x a := by
    constructor
    · intro i hi h'
      linarith [(f.cap.strict i hi).1]
    · intro i hi h'
      linarith [(n.cone i hi).2.2]
    · intro i hi _ h'
      rw [γ] at h'
      split at h'
      · linarith [(f.cap.strict i hi).1]
      · next h'' =>
        linarith [f.start,(angle_root_bounds hh f.compact (not_le.mp h'')).1]
  obtain ⟨he,h₁⟩ := n.line hh hb hx (hi r) hp hz
  have h₂ := (n.line hh hb hx (hi (r-π/2)) hp hz).2
  rw [show 0+r-r = 0 by ring] at h₁
  rw [show 0+r-(r-π/2) = π/2 by ring] at h₂
  exact ⟨he,Prod.ext (by simpa [proj] using h₁) (by simpa [proj] using h₂)⟩


/-- A triangle on the opposite semicircle clears the whole lid
strictly, by the envelope of each endpoint. -/
theorem far_separation (hh : 0 < h) (hx : f.takes x)
    (hd : ∀ i ∈ f.s, d ≤ i ∧ i ≤ 2*π+d)
    (hr : ∀ i ∈ f.s, r ≤ i ∧ i ≤ 2*π+r)
    (hl : d+π/2 ≤ f.L) (hu : x ≤ d+3*π/2) (hc : 0 < cos d) (hv : 0 < v)
    (hb : proj d f.b < v*cos d) :
    StrictlyClears (f.triangleAt h x) (lid f.s f.ℓ id (d+r) v) := by
  have hs := Reflection.supports_zero f.cap hd
  have he (a : Point) (ha : Supports f.upper x a) :
      proj d f.b + proj d (place h f.upper f.L x a) < v*cos d := by
    have hm := (orig_support ha).1
    have hn := hs.2 _ hm
    rw [proj_plus,show proj d 0 = 0 by simp [proj]] at hn
    linarith only [hn,far hh f.compact ha hx.2.1.le hl hu,mul_pos hv hc]
  refine ⟨-d,by rwa [cos_neg],?_⟩
  intro a ha z hz
  rw [neg_neg]
  apply lt_of_lt_of_le _ (Reflection.bound f.cap hr hz)
  change a ∈ triangle (f.edgePoint h x)
    (f.edgePoint h x + frame (f.γ h x) 0 (f.ℓ x)) f.b at ha
  apply tri_lt ha _ _ hb
  · have hm := he _ (f.incoming hx.2.1 (f.within hx)).1
    change proj d f.b + proj d (f.first h x) < v*cos d at hm
    rw [← f.sum_first hh hx.2.1 (f.within hx),proj_sub] at hm
    linarith
  · have hm := he _ (f.outgoing hx.2.1.le (f.within hx)).1
    change proj d f.b + proj d (f.last h x) < v*cos d at hm
    rw [← f.sum_last hh hx,proj_sub] at hm
    linarith

theorem attached_origin (f : Fan) (h : ℝ) (hl : f.L = 0) :
    f.attached h = (f.u h,0) := by
  rw [attached_eq,hl,f.cap.start]
  simp [frame]

theorem first_actual_turn (f : Fan) (hh : 0 < h) (hl : f.L = 0) (hx : f.takes x)
    (hg : ∀ i ∈ f.s, x ≤ i) :
    Development.tilt h f.initial.1 f.initial.2 0 =
      angleAt h f.upper f.L x + Development.tilt h f.initial.1 f.initial.2 x := by
  have h₁ := f.initial_support.1
  rw [hl] at h₁
  have he : f.initial = f.a x := by
    have hh' (i : ℝ) (hi : i ∈ f.s) (h' : i < x) : i ≤ f.L := False.elim ((hg i hi).not_gt h')
    rw [initial,z,a,Polygon.after_eq_before hx.2.1 hh']
  have hn := (f.incoming hx.2.1 (f.within hx)).1
  rw [← he] at hn
  rw [hl]
  exact first_turn hh f.compact h₁ hn (by linarith [hx.2.1]) (by linarith [f.width,f.within hx])


end Prismatoid.FanChain.Fan
