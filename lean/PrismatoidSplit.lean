import PrismatoidPlanRoof

/-!
All cuts are made before a height is specified. A bottom gap is
split into a forward and a reverse interval. Only a nonempty angular
interval needs a fan. If the split is an event, at most one of
these intervals contains it.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native

structure Opening (c : Chart) where
  L : ℝ
  R : ℝ
  gap : Gap c.t L R

namespace Opening

variable {c : Chart} (o : Opening c) {x y : ℝ}

def b : Point := Classical.choose (c.base.pivot _ _ o.gap)

theorem pivot : Events.Pivot c.B o.L o.R o.b := Classical.choose_spec (c.base.pivot _ _ o.gap)
theorem start : 0 ≤ o.L := (c.base.list.range _ o.gap.left).1
theorem stop : o.R ≤ 2*π := (c.base.list.range _ o.gap.right).2
theorem width : o.R-o.L < π := c.base.width o.gap
theorem order : o.L < o.R := o.gap.order

theorem mid (hx : x ∈ Ioo o.L o.R) : x ∈ Ioo 0 (2*π) :=
  ⟨o.start.trans_lt hx.1,hx.2.trans_le o.stop⟩

theorem unique (o' : Opening c) (h : x ∈ Ioo o.L o.R) (h' : x ∈ Ioo o'.L o'.R) :
    o = o' := by
  obtain ⟨hL,hR⟩ := o.gap.unique o'.gap h h'
  cases o
  cases o'
  congr

theorem containing (hx : x ∈ c.s) (hn : x ∉ c.t) :
    ∃ o : Opening c, x ∈ Ioo o.L o.R := by
  have ht : x < 2*π := (Reversal.full c.cap hx).2.lt_of_ne (by
    intro he; rw [he] at hn; exact hn c.base.list.stop)
  obtain ⟨L,R,g,h⟩ := c.base.list.pair ⟨(Reversal.full c.cap hx).1,ht⟩ hn
  exact ⟨⟨L,R,g⟩,h⟩

theorem hinge_pivot (w : Plan c) (hl : o.L = 0) : o.b = w.b :=
  same_outgoing (hl ▸ o.pivot.first) w.start

theorem after_eta (w : Plan c) : w.η < o.R := w.bottom o.gap.right (o.start.trans_lt o.order)

end Opening

namespace Plan

variable {c : Chart} (w : Plan c) (o : Opening c) {x : ℝ}

def initial := o.L = 0 ∧ 0 < w.η

open Classical in
def cut :=
  if w.initial o then
    if w.openTurn then min o.R (w.η+π/2)
    else min o.R (max w.η (π/2))
  else Marks.split o.L o.R

open Classical in
def toLeft : Bool := decide (w.initial o ∨ w.cut o ≤ π)

theorem ordinary_cut (hn : ¬w.initial o) : w.cut o = Marks.split o.L o.R := by
  simp [cut,hn]

theorem first_cut (hi : w.initial o) :
    w.η ≤ w.cut o ∧ w.cut o ≤ o.R ∧
    (w.openTurn → w.cut o = min o.R (w.η+π/2)) ∧
    (¬w.openTurn → w.cut o = min o.R (max w.η (π/2))) ∧
    w.toLeft o = true := by
  have he : w.toLeft o = true := by simp [toLeft,hi]
  rw [cut,ite_eq_left hi]
  by_cases ho : w.openTurn
  · rw [ite_eq_left ho]
    exact ⟨le_min (o.after_eta w).le (by linarith [pi_pos]),min_le_left _ _,
      fun _ => rfl,fun hn => (hn ho).elim,he⟩
  · rw [ite_eq_right ho]
    exact ⟨le_min (o.after_eta w).le (le_max_left _ _),min_le_left _ _,
      fun h => (ho h).elim,fun _ => rfl,he⟩

theorem bounds : o.L ≤ w.cut o ∧ w.cut o ≤ o.R := by
  by_cases hi : w.initial o
  · exact ⟨hi.1.le.trans (hi.2.le.trans (w.first_cut o hi).1),(w.first_cut o hi).2.1⟩
  · rw [w.ordinary_cut o hi]
    have hs := Marks.split_range o.order.le o.width
    exact ⟨hs.1,hs.2.1⟩

def leftSide (x : ℝ) := x ∈ Ioo o.L o.R ∧
    (x < w.cut o ∨ (x = w.cut o ∧ w.toLeft o = true))

def rightSide (x : ℝ) := x ∈ Ioo o.L o.R ∧
    (w.cut o < x ∨ (x = w.cut o ∧ w.toLeft o = false))

theorem sides (hx : x ∈ Ioo o.L o.R) : w.leftSide o x ∨ w.rightSide o x := by
  rcases lt_trichotomy x (w.cut o) with h | h | h
  · exact Or.inl ⟨hx,Or.inl h⟩
  · cases e : w.toLeft o
    · exact Or.inr ⟨hx,Or.inr ⟨h,e⟩⟩
    · exact Or.inl ⟨hx,Or.inr ⟨h,e⟩⟩
  · exact Or.inr ⟨hx,Or.inl h⟩

theorem exclusive (hl : w.leftSide o x) (hr : w.rightSide o x) : False := by
  rcases hl.2 with h | ⟨h,e⟩ <;> rcases hr.2 with h' | ⟨h',e'⟩
  · exact h.not_ge h'.le
  · exact h.ne h'
  · exact h'.ne h.symm
  · rw [e] at e'; contradiction

theorem hinge_first (hi : w.initial o) : w.leftSide o w.η := by
  have h := w.first_cut o hi
  exact ⟨⟨hi.1.le.trans_lt hi.2,o.after_eta w⟩,h.1.lt_or_eq.imp_right fun e => ⟨e,h.2.2.2.2⟩⟩

theorem leftSide_le (hx : w.leftSide o x) : x ≤ w.cut o :=
  hx.2.elim (fun h => h.le) (fun h => h.1.le)

theorem rightSide_le (hx : w.rightSide o x) : w.cut o ≤ x :=
  hx.2.elim (fun h => h.le) (fun h => h.1.ge)

theorem initial_rightSide (hi : w.initial o) (hx : w.rightSide o x)
    {h : ℝ} (hh : 0 < h) :
    o.R-x ≤ π/2 ∧ w.d h+π/2 ≤ x ∧ o.R ≤ w.d h+3*π/2 := by
  have hR : o.R < π := by linarith [o.width,hi.1]
  have hw := w.first_cut o hi
  have hd := (w.d_range hh).1
  have he := w.rightSide_le o hx
  have hb : w.d h+π/2 ≤ x := by
    by_cases hp : w.openTurn
    · rw [hw.2.2.1 hp] at he
      rcases min_le_iff.mp he with h | h
      · exact (hx.1.2.not_ge h).elim
      · linarith [(w.d_range hh).2.2]
    · rw [hw.2.2.2.1 hp] at he
      rw [w.flat hh hp]
      rcases min_le_iff.mp he with h | h
      · exact (hx.1.2.not_ge h).elim
      · linarith [(max_le_iff.mp h).2]
  exact ⟨by linarith,hb,by linarith [pi_pos]⟩

theorem initial_wide (hi : w.initial o) (hn : ¬w.openTurn) (he : π/2 < w.η) :
    w.cut o = w.η := by
  rw [(w.first_cut o hi).2.2.2.1 hn,max_eq_left he.le,min_eq_right (o.after_eta w).le]

end Plan

end Prismatoid

