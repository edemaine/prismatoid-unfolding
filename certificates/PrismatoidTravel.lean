import PrismatoidWing

/-!
Transport the local fan tests back to the original normal circle.
The anchor of a wing is a bottom event. Even at a shared root,
the two travel frames put the lid on exactly the same hinge.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} (u : Wing w) {x y h : ℝ} {p q : Point} {A B : Set Point}

def sign (x : ℝ) := if u.revSide then -x else x

def panel (h x : ℝ) := u.atPoint '' u.fan.triangleAt h x
def attach (h : ℝ) := u.atPoint (u.fan.attached h)
def leftEnd (h x : ℝ) := u.atPoint (u.fan.edgePoint h x)
def rightEnd (h x : ℝ) := u.atPoint (u.fan.edgePoint h x +
  frame (u.fan.γ h x) 0 (u.fan.ℓ x))

theorem member : u.atPoint p ∈ u.atPoint '' A ↔ p ∈ A := by
  unfold atPoint
  cases u.revSide
  · change p ∈ id '' A ↔ _
    rw [image_id]
  · exact Reversal.member

theorem image_twice (A : Set Point) : u.atPoint '' (u.atPoint '' A) = A := by
  rw [image_image]
  simp [u.point_twice]

theorem mem_iff : p ∈ u.atPoint '' A ↔ u.atPoint p ∈ A := by
  simpa only [point_twice] using (u.member (p := u.atPoint p) (A := A))

theorem in_panel : p ∈ u.panel h x ↔ u.atPoint p ∈ u.fan.triangleAt h x := u.mem_iff

theorem seg_iff (a b : Point) :
    p ∈ segment ℝ (u.atPoint a) (u.atPoint b) ↔ u.atPoint p ∈ segment ℝ a b := by
  rw [← u.seg_image,u.mem_iff]

theorem transfer (hw : Clears A B) : Clears (u.atPoint '' A) (u.atPoint '' B) := by
  unfold atPoint
  cases u.revSide
  · change Clears (id '' A) (id '' B)
    rwa [image_id,image_id]
  · exact Reversal.clear _ hw

theorem transfer_strict (hw : StrictlyClears A B) :
    StrictlyClears (u.atPoint '' A) (u.atPoint '' B) := by
  unfold atPoint
  cases u.revSide
  · change StrictlyClears (id '' A) (id '' B)
    rwa [image_id,image_id]
  · exact Reversal.strict _ hw

theorem tag (hw : located u.chart.B u.chart.A h x (u.atPoint p)) :
    located c.B c.A h (u.angle x) p := by
  rw [u.chart_A,u.chart_B] at hw
  unfold angle
  unfold atPoint at hw
  cases e : u.revSide
  · rw [e] at hw
    change located (id '' c.B) (id '' c.A) h x p at hw
    rwa [image_id,image_id] at hw
  · rw [e] at hw
    change located (mirror c.k '' c.B) (mirror c.k '' c.A) h x (mirror c.k p) at hw
    simpa only [Reversal.image_twice,twice,ite_true] using map_located c.k hw

theorem upper_triangle (hx : u.fan.takes x) : u.angle x ∈ c.s ∧ u.angle x ∉ c.t := by
  have hm := u.assigned_mem hx
  exact ⟨(u.input (u.inside hm)).mp (by rw [angle_twice]; exact hx.1),u.not_base hm⟩

theorem local_ceiling (hh : 0 < h) :
    Roof u.chart.B u.chart.s u.chart.ℓ h (u.sign (w.d h)) (u.sign (w.r h)) (u.chart.v h) := by
  unfold chart sign
  cases u.revSide
  · exact w.roof hh
  · exact w.roof_flip hh

theorem lid_image (h : ℝ) :
    lid u.fan.s u.fan.ℓ id (u.sign (w.d h)+u.sign (w.r h)) (u.chart.v h) =
      u.atPoint '' w.lidAt h := by
  change u.chart.capImage h (u.sign (w.d h)+u.sign (w.r h)) = _
  unfold chart sign atPoint
  cases u.revSide
  · exact (image_id _).symm
  · exact w.flip_lid h

theorem rim_image (h : ℝ) :
    Reflection.hinge u.fan.s u.fan.ℓ (u.sign (w.d h)+u.sign (w.r h)) (u.chart.v h)
      (Fan.lifted (u.sign w.η)) = u.atPoint '' w.hingeAt h := by
  change u.chart.rim h (u.sign (w.d h)+u.sign (w.r h)) (Fan.lifted (u.sign w.η)) = _
  unfold chart sign atPoint
  cases u.revSide
  · exact (image_id _).symm
  · exact w.flip_rim h

theorem cone (hh : 0 < h) (i : ℝ) (hi : i ∈ u.fan.s) :
    u.sign (w.d h) ≤ i ∧ u.sign w.η ≤ i ∧ i ≤ 2*π+u.sign w.η := by
  change i ∈ u.chart.s at hi
  unfold chart at hi
  unfold sign
  cases e : u.revSide
  · rw [e] at hi
    exact w.cone_forward hh _ hi
  · rw [e] at hi
    exact w.cone_reverse hh _ hi

theorem side (hh : 0 < h) :
    (0 < u.sign (w.r h) ∧ u.sign (w.r h) ≤ u.sign w.η) ∨
      (u.sign w.η ≤ u.sign (w.r h) ∧ u.sign (w.r h) ≤ 0) := by
  unfold sign
  cases u.revSide
  · exact w.side_forward hh
  · exact Or.inr (w.side_reverse hh)

theorem bounds (hh : 0 < h) (i : ℝ) (hi : i ∈ u.fan.s) :
    (u.sign (w.d h) ≤ i ∧ i ≤ 2*π+u.sign (w.d h)) ∧
    (u.sign (w.r h) ≤ i ∧ i ≤ 2*π+u.sign (w.r h)) := by
  obtain ⟨hd,he,ht⟩ := u.cone hh _ hi
  have hl := (Reversal.full u.fan.cap hi).1
  have hu := (Reversal.full u.fan.cap hi).2
  have h₀ : (0 ≤ u.sign (w.d h) ∧ u.sign (w.d h) ≤ u.sign w.η) ∨
      (u.sign w.η ≤ u.sign (w.d h) ∧ u.sign (w.d h) ≤ 0) := by
    obtain ⟨h1,_,h2⟩ := w.d_range hh
    unfold sign
    cases u.revSide
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨neg_le_neg h2,neg_nonpos.mpr h1⟩
  refine ⟨⟨hd,?_⟩,?_⟩
  · rcases h₀ with h | h <;> linarith [h.1]
  · rcases u.side hh with h | h <;> constructor <;> linarith [h.1,h.2]

theorem reference (hh : 0 < h) : u.sign (w.d h) < π/2 := by
  unfold sign
  cases u.revSide
  · exact (w.d_range hh).2.1
  · exact show -w.d h < π/2 by linarith [(w.d_range hh).1,pi_pos]

theorem below (hh : 0 < h) (hx : u.fan.takes x) :
    u.fan.Below h (u.sign (w.d h)) (u.chart.v h) := by
  apply (u.local_ceiling hh).below rfl rfl u.first.1
  intro hn
  have hr : u.fan.L ∈ Ioo 0 (2*π) :=
    ⟨u.fan.start.lt_of_ne (Ne.symm hn),u.fan.order.trans_le u.fan.stop⟩
  have hm := u.marked hx
  change SmallTip u.chart.B u.chart.A h (u.sign (w.d h)) (u.chart.v h) u.fan.L
  unfold chart at hm ⊢
  unfold sign
  cases e : u.revSide
  · rw [e] at hm
    exact w.marked_tip hh hm hr
  · rw [e] at hm
    exact w.opposite_tip hh hm hr

theorem at_anchor (hl : u.fan.L = 0) : normal u.anchor = normal 0 := by
  change u.angle u.anchor = 0 at hl
  unfold angle at hl
  split at hl
  · have he := congrArg back hl
    rw [back_back,back_zero] at he
    rw [he,normal_end]
  · rw [hl]

theorem root_side (hl : u.fan.L = 0) (hu : 0 < w.η) (hn : ¬(w.initial u.o ∧ u.revSide = false)) :
    u.revSide = true := by
  change u.angle u.anchor = 0 at hl
  cases e : u.revSide
  · simp [angle,anchor,e] at hl
    exact (hn ⟨⟨hl,hu⟩,e⟩).elim
  · rfl

end Prismatoid.Wing

