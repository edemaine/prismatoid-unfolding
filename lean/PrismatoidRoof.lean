import PrismatoidNative
import PrismatoidPrescribed

/-!
The reference supporting line. Coordinates put the initial upper
vertex at zero. The scalar v is the offset at the root. The reflected
polygon uses parameter d+r. A reverse chart has both d and r negated.
-/

noncomputable section

namespace Prismatoid.Native

open Set Real Petals Sectors ArcTest FanMotion Coordinates Development Polygon

variable {B A : Set Point} {s : Finset ℝ} {ℓ : ℝ → ℝ}
variable {x y h d r v σ : ℝ} {p a b : Point}

def rootOffset (B A : Set Point) (h : ℝ) := offset h (score B A 0)

structure Roof (B : Set Point) (s : Finset ℝ) (ℓ : ℝ → ℝ) (h d r v : ℝ) : Prop where
  cap : Cycle s ℓ
  height : 0 < h
  value : v = rootOffset B (body s ℓ) h
  cosine : 0 < cos d
  original : Supports (body s ℓ) d 0
  lower : ∀ b ∈ B, proj d b < v*cos d
  upper : ∀ z ∈ lid s ℓ id (d+r) v, v*cos d ≤ proj d z

def SmallTip (B A : Set Point) (h d v x : ℝ) :=
  ∀ a, Supports A x a → proj d (top B A h x a) < v*cos d

theorem at_zero (c : Cycle s ℓ) : Supports (body s ℓ) 0 0 := by
  have he := (c.outgoing (show 0 ∈ Ico 0 (2*π) from ⟨le_rfl,by linarith [pi_pos]⟩)).1
  rwa [c.start] at he

theorem Roof.positive (w : Roof B s ℓ h d r v) : 0 < v := by
  rw [w.value]
  exact Development.offset_pos w.height _

theorem Roof.base (w : Roof B s ℓ h d r v) : StrictlyClears B (lid s ℓ id (d+r) v) :=
  ⟨-d,by rw [cos_neg]; exact w.cosine,fun p hp z hz => by rw [neg_neg]; exact (w.lower p hp).trans_le (w.upper z hz)⟩

theorem Roof.small (w : Roof B s ℓ h d r v) {x : ℝ}
    (ht : SmallTip B (body s ℓ) h d v x) :
    StrictlyClears (face B (body s ℓ) h x) (lid s ℓ id (d+r) v) := by
  refine ⟨-d,by rw [cos_neg]; exact w.cosine,?_⟩
  intro p hp z hz
  rw [neg_neg]
  apply lt_of_lt_of_le _ (w.upper z hz)
  obtain ⟨b,a,hb,ha,u,t,hu,ht',he,rfl⟩ := mem_face.mp hp
  rw [proj_linear]
  rcases hu.eq_or_lt with hu | hu
  · rw [← hu,show t = 1 by linarith,zero_mul,zero_add,one_mul]
    exact ht a ha
  linarith only [mul_lt_mul_of_pos_left (w.lower _ hb.1) hu,
    mul_le_mul_of_nonneg_left (ht a ha).le ht',congrArg (fun t => t*(v*cos d)) he]

theorem Roof.tip (w : Roof B s ℓ h d r v)
    (hx : offset h (score B (body s ℓ) x) * cos (x-d) < v*cos d) :
    SmallTip B (body s ℓ) h d v x := by
  intro a ha
  have ha' := w.original.2 _ ha.1
  rw [show proj d 0 = 0 by simp [proj]] at ha'
  rw [top,proj_plus,proj_frame]
  exact add_lt_of_nonpos_of_lt ha' hx

theorem Roof.tip_back (w : Roof B s ℓ h d r v) (hx : cos (x-d) ≤ 0) :
    SmallTip B (body s ℓ) h d v x :=
  w.tip (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
    (Development.offset_pos w.height _).le hx) (mul_pos w.positive w.cosine))

theorem Roof.tip_front (w : Roof B s ℓ h 0 r v) (hx : normal x ≠ normal 0)
    (hs : score B (body s ℓ) 0 ≤ score B (body s ℓ) x) :
    SmallTip B (body s ℓ) h 0 v x := by
  have hc : cos (x-0) < 1 := lt_of_le_of_ne (cos_le_one _)
    (fun he => hx (normal_cos he).symm)
  refine w.tip ?_
  rw [cos_zero,mul_one,w.value]
  have hv := Development.offset_pos w.height (score B (body s ℓ) x)
  exact lt_of_lt_of_le ((mul_lt_mul_of_pos_left hc hv).trans_eq (mul_one _))
    ((offset_anti w.height).antitone hs)

theorem Roof.below (w : Roof B s ℓ h d r v)
    {f : FanChain.Fan} (hs : f.s = s) (he : f.ℓ = ℓ) (hb : Supports B f.L f.b)
    (hL : f.L ≠ 0 → SmallTip B (body s ℓ) h d v f.L) :
    f.Below h d v := by
  subst s ℓ
  have hd : f.L = 0 ∧ proj d (f.attached h) = v*cos d ∨
      proj d (f.attached h) < v*cos d := by
    rw [← attached hb]
    by_cases hl : f.L = 0
    · left
      refine ⟨hl,?_⟩
      rw [hl,f.cap.start,top,zero_add,proj_frame,zero_sub,cos_neg,w.value]
      rfl
    · exact Or.inr (hL hl _ (f.cap.outgoing ⟨f.start,f.order.trans_le f.stop⟩).1)
  exact ⟨w.positive,w.lower _ hb.1,hd.elim (fun h => h.2.le) (fun h => h.le),
    fun e => hd.elim And.left fun h => (h.ne e).elim⟩

theorem Roof.root (w : Roof B s ℓ h d r v)
    (hf : ∀ a, Supports (body s ℓ) 0 a → proj d a = 0) :
    Clears (face B (body s ℓ) h 0) (lid s ℓ id (d+r) v) ∧
    ∀ p ∈ face B (body s ℓ) h 0, p ∈ lid s ℓ id (d+r) v →
      ∃ a, Supports (body s ℓ) 0 a ∧ p = a + (v,0) := by
  have aux (p) (hp : p ∈ face B (body s ℓ) h 0) :
      proj d p < v*cos d ∨
        (proj d p = v*cos d ∧ ∃ a, Supports (body s ℓ) 0 a ∧ p = a+(v,0)) := by
    obtain ⟨b,a,hb,ha,u,t,hu,ht,he,rfl⟩ := mem_face.mp hp
    have h₁ : top B (body s ℓ) h 0 a = a + (v,0) := by
      simp [top,frame,w.value,rootOffset]
    have h₂ : proj d (top B (body s ℓ) h 0 a) = v*cos d := by
      rw [top,proj_plus,hf a ha,zero_add,proj_frame,zero_sub,cos_neg,w.value]
      rfl
    rcases hu.eq_or_lt with hu | hu
    · rw [← hu,show t = 1 by linarith,zero_smul,zero_add,one_smul]
      exact Or.inr ⟨h₂,a,ha,h₁⟩
    · left
      rw [proj_linear,h₂]
      linarith only [mul_lt_mul_of_pos_left (w.lower _ hb.1) hu,congrArg (fun t => t*(v*cos d)) he]
  refine ⟨⟨-d,by rw [cos_neg]; exact w.cosine,?_⟩,?_⟩
  · intro p hp z hz
    rw [neg_neg]
    exact le_trans ((aux _ hp).elim (fun h => h.le) (fun h => h.1.le)) (w.upper _ hz)
  · intro p hp hz
    exact ((aux _ hp).resolve_left (not_lt.mpr (w.upper _ hz))).2

theorem flat_roof (hh : 0 < h) (c : Cycle s ℓ)
    (hw : ∀ i ∈ s, r ≤ i ∧ i ≤ 2*π+r)
    (hb : Supports B 0 b) :
    Roof B s ℓ h 0 r (rootOffset B (body s ℓ) h) := by
  refine ⟨c,hh,rfl,by simp,at_zero c,?_,fun _ => Reflection.bound c hw⟩
  intro a ha
  rw [cos_zero,mul_one,rootOffset,score_eq hb (at_zero c),difference,offset,
    show proj 0 0 = 0 by simp [proj]]
  linarith only [hb.2 a ha,H_pos hh (0-proj 0 b)]

variable {η G q : ℝ}

/-- Conditions on the common rib of an outward turn. The coordinates
of the root pivot b are (-G,-q). The upper vertex is zero. -/
structure Swing (B : Set Point) (s : Finset ℝ) (ℓ : ℝ → ℝ) (h d η : ℝ) (b : Point) : Prop where
  cap : Cycle s ℓ
  height : 0 < h
  start : 0 < η
  stop : η < π
  left : Supports B 0 b
  right : Supports B η b
  cone : ∀ i ∈ s, η ≤ i
  move : (-b).2 ≤ 0
  sign : 0 < (-b).1 + gap (-b).1 (-b).2 η
  actual : tilt h (-b).1 (-b).2 0 = d + tilt h (-b).1 (-b).2 η

theorem Swing.bounds (w : Swing B s ℓ h d η b) : 0 < d ∧ d < η ∧ d < π/2 :=
  Prescribed.positive_turn w.height w.start w.stop w.move w.sign w.actual

theorem Swing.apex (w : Swing B s ℓ h d η b) : Supports (body s ℓ) η 0 :=
  Reflection.supports_zero w.cap (fun i hi =>
    ⟨w.cone i hi,by linarith [show i ≤ 2*π from (w.cap.cap.angle _ hi).2,w.start]⟩)

theorem Swing.score (w : Swing B s ℓ h d η b) : score B (body s ℓ) 0 = (-b).1 := by
  rw [score_eq w.left (at_zero w.cap),difference]
  simp [proj]

theorem Swing.height_eq (w : Swing B s ℓ h d η b) :
    H h (gap (-b).1 (-b).2 η) =
      -proj d b + rootOffset B (body s ℓ) h * cos d := by
  rw [Prescribed.hinge_height w.height w.actual,← proj_gap,rootOffset,w.score]
  simp [proj]
  ring

theorem Swing.roof (w : Swing B s ℓ h d η b) :
    Roof B s ℓ h d η (rootOffset B (body s ℓ) h) := by
  obtain ⟨hd,h₁,h₂⟩ := w.bounds
  have hn : d ∈ Icc 0 η := ⟨hd.le,h₁.le⟩
  have hc : 0 < cos d := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],h₂⟩
  refine ⟨w.cap,w.height,rfl,hc,
    exposed_between (at_zero w.cap) w.apex w.start (by linarith [w.stop]) hn,?_,?_⟩
  · intro p hp
    have hb := exposed_between w.left w.right w.start (by linarith [w.stop]) hn
    linarith only [hb.2 p hp,w.height_eq,H_pos w.height (gap (-b).1 (-b).2 η)]
  · intro z hz
    rw [Reflection.lid_image] at hz
    obtain ⟨a,ha,rfl⟩ := hz
    rw [Reflection.reflected,add_sub_cancel_left]
    have ht := w.apex.2 _ ha
    rw [show proj η 0 = 0 by simp [proj]] at ht
    linarith

theorem Swing.tip (w : Swing B s ℓ h d η b)
    (hl : η < x) (hr : x < 2*π)
    (hs : Native.score B (body s ℓ) 0 ≤ Native.score B (body s ℓ) x)
    (hb : ∃ c, Supports B x c) :
    SmallTip B (body s ℓ) h d (rootOffset B (body s ℓ) h) x := by
  intro a ha
  obtain ⟨c,hc⟩ := hb
  have hp (y : ℝ) (hy : Supports (body s ℓ) y 0) :
      gap (a-b).1 (a-b).2 y ≤ gap (-b).1 (-b).2 y := by
    rw [← proj_gap,← proj_gap,proj_sub,← zero_sub b,proj_sub]
    linarith [hy.2 _ ha.1]
  have hs' : Native.score B (body s ℓ) x ≤ gap (a-b).1 (a-b).2 x := by
    rw [← proj_gap,proj_sub,score_eq hc ha,difference]
    exact sub_le_sub_left (hc.2 _ w.left.1) _
  rw [w.score] at hs
  have he := Prescribed.native_tip_strict w.height w.actual w.start w.stop w.move
    w.sign hl hr (hp d w.roof.original) (hp η w.apex) hs hs'
  rw [w.height_eq,← proj_gap,proj_sub] at he
  rw [top,proj_plus,proj_frame]
  linarith only [he]

end Prismatoid.Native

