import PrismatoidSplit

/-!
A fan together with its unique place in the cyclic list.
The local coordinates are those used in FanChain, and the world
coordinates are those of the chosen base. Each upper event that
is not already a trapezoid occurs in exactly one fan.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

structure Wing {c : Chart} (w : Plan c) where
  o : Opening c
  revSide : Bool
  proper : if revSide then w.cut o < o.R else o.L < w.cut o

namespace Wing

variable {c : Chart} {w : Plan c} (u : Wing w) {x y h : ℝ} {a b p : Point}

def angle (x : ℝ) := if u.revSide then back x else x
def atPoint (p : Point) := if u.revSide then c.swap p else p
def chart := if u.revSide then c.flip else c
def anchor := if u.revSide then u.o.R else u.o.L
def opposite := if u.revSide then u.o.L else u.o.R
def terminal : Bool :=
  if u.revSide then decide (u.o.L < w.cut u.o) && !w.toLeft u.o
  else decide (w.cut u.o < u.o.R) && w.toLeft u.o

theorem angle_twice (x : ℝ) : u.angle (u.angle x) = x := by
  unfold angle
  split
  · exact back_back _
  · rfl

theorem point_twice (p : Point) : u.atPoint (u.atPoint p) = p := by
  unfold atPoint
  split
  · exact c.swap_swap _
  · rfl

theorem chart_B : u.chart.B = u.atPoint '' c.B := by
  unfold chart atPoint
  cases u.revSide
  · exact (image_id _).symm
  · exact c.flip_B

theorem chart_A : u.chart.A = u.atPoint '' c.A := by
  unfold chart atPoint
  cases u.revSide
  · exact (image_id _).symm
  · exact c.flip_A

theorem seg_image (a b : Point) : u.atPoint '' segment ℝ a b =
    segment ℝ (u.atPoint a) (u.atPoint b) := by
  unfold atPoint
  cases u.revSide
  · exact image_id _
  · exact segment_image _ _ _

theorem anchor_mem : u.anchor ∈ c.t := by
  unfold anchor
  split
  · exact u.o.gap.right
  · exact u.o.gap.left

theorem travel : Gap u.chart.t (u.angle u.anchor) (u.angle u.opposite) := by
  unfold chart angle anchor opposite
  cases u.revSide
  · exact u.o.gap
  · exact u.o.gap.rev

theorem pivot : Events.Pivot u.chart.B (u.angle u.anchor) (u.angle u.opposite) (u.atPoint u.o.b) := by
  unfold chart angle anchor opposite atPoint
  cases u.revSide
  · exact u.o.pivot
  · exact u.o.pivot.rev _

theorem width :
    u.angle u.anchor < u.angle (w.cut u.o) ∧ u.angle (w.cut u.o) ≤ u.angle u.opposite := by
  have hs := u.proper
  unfold angle anchor opposite
  cases e : u.revSide <;> simp only [e,Bool.false_eq_true,ite_false,ite_true,back_lt,back_le] at hs ⊢
  · exact ⟨hs,(w.bounds u.o).2⟩
  · exact ⟨hs,(w.bounds u.o).1⟩

def fan : Fan where
  s := u.chart.s
  ℓ := u.chart.ℓ
  cap := u.chart.cap
  b := u.atPoint u.o.b
  L := u.angle u.anchor
  R := u.angle (w.cut u.o)
  takeLast := u.terminal
  start := (u.chart.base.list.range _ u.travel.left).1
  stop := u.width.2.trans (u.chart.base.list.range _ u.travel.right).2
  order := u.width.1
  width := lt_of_le_of_lt (sub_le_sub_right u.width.2 _) (u.chart.base.width u.travel)

theorem first : Outgoing u.chart.B u.fan.L u.fan.b := u.pivot.first

theorem end_support : Supports u.chart.B u.fan.R u.fan.b :=
  u.pivot.all _ ⟨u.width.1.le,u.width.2⟩

def assigns (x : ℝ) := u.fan.interval (u.angle x)

theorem assigns_iff (x : ℝ) :
    u.assigns x ↔ if u.revSide then w.rightSide u.o x else w.leftSide u.o x := by
  have hs := w.bounds u.o
  unfold assigns Fan.interval
  simp only [fan,terminal,angle,anchor]
  cases u.revSide
  · simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq,Plan.leftSide]
    constructor
    · rintro ⟨h,h' | ⟨rfl,hr,he⟩⟩
      · exact ⟨⟨h,h'.trans_le hs.2⟩,Or.inl h'⟩
      · exact ⟨⟨h,hr⟩,Or.inr ⟨rfl,he⟩⟩
    · rintro ⟨⟨h,hr⟩,h' | ⟨rfl,he⟩⟩
      · exact ⟨h,Or.inl h'⟩
      · exact ⟨h,Or.inr ⟨rfl,hr,he⟩⟩
  · have hnot : (!w.toLeft u.o) = true ↔ w.toLeft u.o = false := by cases w.toLeft u.o <;> decide
    have hback : back x = back (w.cut u.o) ↔ x = w.cut u.o := sub_right_inj
    simp only [ite_true,Bool.and_eq_true,decide_eq_true_eq,hnot,Plan.rightSide,back_lt,hback]
    constructor
    · rintro ⟨h,h' | ⟨rfl,hl,he⟩⟩
      · exact ⟨⟨hs.1.trans_lt h',h⟩,Or.inl h'⟩
      · exact ⟨⟨hl,h⟩,Or.inr ⟨rfl,he⟩⟩
    · rintro ⟨⟨hl,h⟩,h' | ⟨rfl,he⟩⟩
      · exact ⟨h,Or.inl h'⟩
      · exact ⟨h,Or.inr ⟨rfl,hl,he⟩⟩

theorem in_gap (hu : u.assigns x) : x ∈ Ioo u.o.L u.o.R := by
  have hm := (u.assigns_iff x).mp hu
  split at hm <;> exact hm.1

theorem inside (hu : u.assigns x) : x ∈ Ioo 0 (2*π) := u.o.mid (u.in_gap hu)

theorem not_base (hu : u.assigns x) : x ∉ c.t := u.o.gap.not_mem (u.in_gap hu)

theorem same (v : Wing w) (hu : u.assigns x) (hv : v.assigns x) : u = v := by
  have he := u.o.unique v.o (u.in_gap hu) (v.in_gap hv)
  have h₁ := (u.assigns_iff x).mp hu
  have h₂ := (v.assigns_iff x).mp hv
  rw [he] at h₁
  have hs : u.revSide = v.revSide := by
    cases hu' : u.revSide <;> cases hv' : v.revSide <;> rw [hu'] at h₁ <;> rw [hv'] at h₂
    · exact (w.exclusive v.o h₁ h₂).elim
    · exact (w.exclusive v.o h₂ h₁).elim
  cases u
  cases v
  congr

theorem input (hx : x ∈ Ioo 0 (2*π)) : u.angle x ∈ u.fan.s ↔ x ∈ c.s := by
  change u.angle x ∈ u.chart.s ↔ _
  unfold angle chart
  cases u.revSide
  · rfl
  · exact in_rev_mid c.cap hx

theorem takes (x : ℝ) : u.fan.takes (u.angle x) ↔ x ∈ c.s ∧ u.assigns x := by
  constructor
  · intro h
    exact ⟨(u.input (u.inside h.2)).mp h.1,h.2⟩
  · rintro ⟨h,h'⟩
    exact ⟨(u.input (u.inside h')).mpr h,h'⟩

theorem at_home (h : ℝ) :
    u.chart.home h u.fan.L = u.atPoint '' c.home h u.anchor := by
  change u.chart.home h (u.angle u.anchor) = _
  unfold chart angle atPoint
  cases u.revSide
  · exact (image_id _).symm
  · exact c.flip_home _ _

theorem covered (w : Plan c) (hx : x ∈ c.s) (hn : x ∉ c.t) :
    ∃! u : Wing w, u.fan.takes (u.angle x) := by
  obtain ⟨o,ho⟩ := Opening.containing hx hn
  suffices ∃ u : Wing w, u.assigns x by
    obtain ⟨u,hu⟩ := this
    exact ⟨u,(u.takes x).mpr ⟨hx,hu⟩,fun v hv => v.same u ((v.takes x).mp hv).2 hu⟩
  rcases w.sides o ho with hl | hr
  · let u : Wing w := ⟨o,false,ho.1.trans_le (w.leftSide_le o hl)⟩
    exact ⟨u,(u.assigns_iff x).mpr (by change w.leftSide o x; exact hl)⟩
  · let u : Wing w := ⟨o,true,(w.rightSide_le o hr).trans_lt ho.2⟩
    exact ⟨u,(u.assigns_iff x).mpr (by change w.rightSide o x; exact hr)⟩

theorem assigned_mem (hx : u.fan.takes x) : u.assigns (u.angle x) := by
  exact ((u.takes _).mp (by rwa [angle_twice])).2

theorem travel_at (hx : u.fan.takes x) : x ∈ Ioo u.fan.L (u.angle u.opposite) := by
  have hg := u.in_gap (u.assigned_mem hx)
  have hL : u.fan.L = u.angle u.anchor := rfl
  rw [hL]
  unfold angle at hg
  unfold angle anchor opposite
  cases e : u.revSide
  · simpa only [e,Bool.false_eq_true,ite_false] using hg
  · rw [e] at hg
    simp only [ite_true] at hg ⊢
    exact ⟨by simpa only [back,sub_sub_cancel] using back_lt.mpr hg.2,
      by simpa only [back,sub_sub_cancel] using back_lt.mpr hg.1⟩

theorem marked (hx : u.fan.takes x) :
    Marks.marked u.chart.t (closed u.chart.s) u.fan.L :=
  u.travel.left_mark (i := x) (by simp [closed,show x ∈ u.chart.s from hx.1]) (u.travel_at hx)

theorem world_mark (hx : u.fan.takes x) : Marks.marked c.t (closed c.s) u.anchor := by
  have hu := u.assigned_mem hx
  have hs : u.angle x ∈ c.s := ((u.takes _).mp (by rwa [angle_twice])).1
  have ht : u.angle x ∈ closed c.s := by simp [closed,hs]
  unfold anchor
  split
  · exact u.o.gap.right_mark ht (u.in_gap hu)
  · exact u.o.gap.left_mark ht (u.in_gap hu)

end Wing

end Prismatoid

