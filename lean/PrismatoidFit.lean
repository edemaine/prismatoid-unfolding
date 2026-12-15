import PrismatoidTravel

/-!
Join the height-independent split to the angular hypotheses of the
fan tests. The only excluded wing consists of a single hinge triangle
with original normal more than π/2 from the root and nonpositive turn.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} (u : Wing w) {x y h : ℝ} {p : Point}

def leads := w.initial u.o ∧ u.revSide = false
def wide := u.leads ∧ ¬w.openTurn ∧ π/2 < w.η

theorem same_frame (hf : u.revSide = false) : u.chart = c ∧ u.fan.L = u.o.L ∧
    u.fan.R = w.cut u.o ∧ u.fan.b = u.o.b := by
  simp [fan,angle,atPoint,chart,anchor,hf]

theorem left_taken (hf : u.revSide = false) (hx : u.fan.takes x) :
    w.leftSide u.o x := by
  have ha := u.assigned_mem hx
  have he := (u.assigns_iff _).mp ha
  simpa only [angle,hf,Bool.false_eq_true,ite_false] using he

theorem right_taken (hf : u.revSide = true) (hx : u.fan.takes x) :
    w.rightSide u.o (back x) := by
  have he := (u.assigns_iff _).mp (u.assigned_mem hx)
  simpa only [angle,hf,ite_true] using he

theorem leading (hl : u.leads) : u.fan.L = 0 ∧ u.fan.b = w.b ∧ u.fan.upper = relative c.A w.b := by
  obtain ⟨hc,he,_,hb⟩ := u.same_frame hl.2
  have hp := hb.trans (u.o.hinge_pivot w hl.1.1)
  refine ⟨he.trans hl.1.1,hp,?_⟩
  change relative u.chart.A u.fan.b = _
  rw [hc,hp]

theorem leads_takes (hl : u.leads) : u.fan.takes w.η := by
  have hx := (w.unshared hl.1.2).upper
  have ha : u.assigns w.η := (u.assigns_iff _).mpr (by
    rw [hl.2]; exact w.hinge_first _ hl.1)
  simpa only [angle,hl.2,Bool.false_eq_true,ite_false] using (u.takes _).mpr ⟨hx,ha⟩

theorem of_hinge (he : 0 < w.η) (hx : u.fan.takes x) (ha : u.angle x = w.η) : u.leads := by
  have hi := u.assigned_mem hx
  rw [ha] at hi
  have hl : u.o.L = 0 := u.o.start.eq_or_lt.elim Eq.symm
    (fun h => ((w.bottom u.o.gap.left h).not_ge (u.in_gap hi).1.le).elim)
  have hs : w.initial u.o := ⟨hl,he⟩
  refine ⟨hs,?_⟩
  have ht := (u.assigns_iff _).mp hi
  cases e : u.revSide
  · rfl
  · rw [e] at ht
    exact (w.exclusive _ (w.hinge_first _ hs) ht).elim

theorem wide_one (hw : u.wide) (hx : u.fan.takes x) : x = w.η := by
  have hr := u.left_taken hw.1.2 hx
  have he : x ∈ c.s := by
    simpa only [angle,hw.1.2,Bool.false_eq_true,ite_false] using (u.upper_triangle hx).1
  exact le_antisymm ((w.leftSide_le _ hr).trans_eq
    (w.initial_wide _ hw.1.1 hw.2.1 hw.2.2)) (w.first he)

theorem leading_turn (hh : 0 < h) (hl : u.leads) :
    angleAt h u.fan.upper u.fan.L w.η = w.β h := by
  rw [(u.leading hl).1,(u.leading hl).2.2,w.turn_at_pivot hh hl.1.2]

theorem standard_angle (hh : 0 < h) (hn : ¬u.leads) :
    u.sign (w.d h) + u.sign (w.r h) ≤ 2*u.fan.L := by
  have hd := w.d_range hh
  have hr := w.r_range hh
  unfold sign
  cases e : u.revSide
  · rw [(u.same_frame e).2.1]
    have he : w.η ≤ u.o.L := by
      rcases u.o.start.eq_or_lt with h | h
      · exact le_of_not_gt fun hp => hn ⟨⟨h.symm,by linarith⟩,e⟩
      · exact (w.bottom u.o.gap.left h).le
    change w.d h + w.r h ≤ _
    linarith [hd.2.2,hr.2.1]
  · change -w.d h + -w.r h ≤ _
    linarith [hd.1,hr.1,u.fan.start]

theorem regular (hh : 0 < h) (hn : ¬u.leads) (hx : u.fan.takes x) :
    x-u.fan.L ≤ π/2 ∧ (u.fan.L-u.sign (w.d h) < π/2 ∨
      (u.sign (w.d h)+π/2 ≤ u.fan.L ∧ x ≤ u.sign (w.d h)+3*π/2)) := by
  obtain ⟨hd,hu,hη⟩ := w.d_range hh
  unfold sign
  cases e : u.revSide
  · have hw : ¬w.initial u.o := fun hi => hn ⟨hi,e⟩
    have hs := u.left_taken e hx
    have he := w.leftSide_le _ hs
    rw [w.ordinary_cut _ hw] at he
    rw [(u.same_frame e).2.1]
    exact Prescribed.forward_split hd u.o.width u.o.stop hs.1.1 hs.1.2 he
  · have hs := u.right_taken e hx
    have he := w.rightSide_le _ hs
    have hL : u.fan.L = back u.o.R := by simp [fan,angle,anchor,e]
    rw [hL]
    change x-back u.o.R ≤ π/2 ∧ (back u.o.R - -w.d h < π/2 ∨
      (-w.d h+π/2 ≤ back u.o.R ∧ x ≤ -w.d h+3*π/2))
    have h' : u.o.R-back x ≤ π/2 ∧ (2*π-u.o.R+w.d h < π/2 ∨
        (w.d h+π/2 ≤ back x ∧ u.o.R ≤ w.d h+3*π/2)) := by
      by_cases hi : w.initial u.o
      · have ha := w.initial_rightSide u.o hi hs hh
        exact ⟨ha.1,Or.inr ha.2⟩
      · rw [w.ordinary_cut _ hi] at he
        have hη' : w.d h ≤ u.o.L := by
          rcases u.o.start.eq_or_lt with h | h
          · exact hη.trans (le_of_not_gt (fun hp => hi ⟨h.symm,by linarith⟩))
          · exact hη.trans (w.bottom u.o.gap.left h).le
        exact Prescribed.reverse_split hu hη' u.o.width hs.1.1 hs.1.2 he
    unfold back at h' ⊢
    refine ⟨by linarith [h'.1],?_⟩
    rcases h'.2 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith [h.2],by linarith [h.1]⟩

theorem lead_near (hh : 0 < h) (hl : u.leads) (hn : ¬u.wide) :
    u.fan.Near h (u.sign (w.d h)) (u.sign (w.r h)) (u.sign w.η) := by
  have he := (u.leading hl).1
  have ht := u.leading_turn hh hl
  refine ⟨u.reference hh,?_,u.cone hh,u.side hh,Or.inr ?_⟩
  · simp only [he,sign,hl.2,Bool.false_eq_true,ite_false]
    linarith [(w.d_range hh).1,pi_pos]
  simp only [sign,hl.2,Bool.false_eq_true,ite_false]
  refine ⟨he,u.leads_takes hl,?_,?_⟩
  · rw [ht,← w.sigma_eq]
    rfl
  have hc := w.first_cut _ hl.1
  by_cases ho : w.openTurn
  · right
    refine ⟨(w.d_range hh).1,(w.raised hh ho).1.trans ht.symm,?_⟩
    intro i hi
    have hh' := w.leftSide_le _ (u.left_taken hl.2 hi)
    rw [hc.2.2.1 ho] at hh'
    exact sub_le_iff_le_add'.mpr (hh'.trans (min_le_right _ _))
  · left
    intro i hi
    have hs := w.leftSide_le _ (u.left_taken hl.2 hi)
    have hw : w.η ≤ π/2 := le_of_not_gt (fun h' => hn ⟨hl,ho,h'⟩)
    rw [hc.2.2.2.1 ho,max_eq_right hw] at hs
    exact hs.trans (min_le_right _ _)

theorem alternative (hh : 0 < h) (hn : ¬u.wide) :
    u.fan.Near h (u.sign (w.d h)) (u.sign (w.r h)) (u.sign w.η) ∨
      (u.fan.fits h ∧ u.sign (w.d h)+π/2 ≤ u.fan.L ∧
         ∀ i, u.fan.takes i → i ≤ u.sign (w.d h)+3*π/2) := by
  by_cases hl : u.leads
  · exact Or.inl (u.lead_near hh hl hn)
  have hw (i) (hi : u.fan.takes i) := (u.regular hh hl hi).1
  rcases lt_or_ge (u.fan.L-u.sign (w.d h)) (π/2) with he | he
  · exact Or.inl ⟨u.reference hh,he,u.cone hh,u.side hh,Or.inl ⟨u.standard_angle hh hl,hw⟩⟩
  exact Or.inr ⟨u.fan.short hh hw,by linarith,
    fun _ hi => (((u.regular hh hl hi).2).resolve_left he.not_gt).2⟩

theorem fits (hh : 0 < h) (hn : ¬u.wide) : u.fan.fits h :=
  (u.alternative hh hn).elim (fun a => a.fits hh) And.left

theorem far (hh : 0 < h) (hx : u.fan.takes x)
    (hl : u.sign (w.d h)+π/2 ≤ u.fan.L) (hu : x ≤ u.sign (w.d h)+3*π/2) :
    StrictlyClears (u.panel h x) (w.lidAt h) := by
  have hb := u.below hh hx
  have hw := Fan.far_separation hh hx (fun i hi => (u.bounds hh i hi).1)
    (fun i hi => (u.bounds hh i hi).2) hl hu (u.local_ceiling hh).cosine hb.offset hb.pivot
  rw [u.lid_image] at hw
  have he := u.transfer_strict hw
  rw [u.image_twice] at he
  exact he

theorem clear (hh : 0 < h) (hn : ¬u.wide) (hx : u.fan.takes x) :
    Clears (u.panel h x) (w.lidAt h) := by
  rcases u.alternative hh hn with ha | ⟨_,hl,hu⟩
  · have hc := ha.separates hh (u.below hh hx) hx
    rw [u.lid_image] at hc
    have he := u.transfer hc
    rw [u.image_twice] at he
    exact he
  · exact (u.far hh hx hl (hu _ hx)).weak

theorem contact (hh : 0 < h) (hn : ¬u.wide) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) (hz : p ∈ w.lidAt h) :
    u.fan.L = 0 ∧ p ∈ w.hingeAt h ∧
      u.fan.Near h (u.sign (w.d h)) (u.sign (w.r h)) (u.sign w.η) := by
  rcases u.alternative hh hn with ha | ⟨_,hl,hu⟩
  · have hz' := mem_image_of_mem u.atPoint hz
    rw [← u.lid_image h] at hz'
    obtain ⟨he,hw⟩ := ha.contact hh (u.below hh hx) hx (u.in_panel.mp hp) hz'
    rw [u.rim_image,u.member] at hw
    exact ⟨he,hw,ha⟩
  · obtain ⟨_,_,he⟩ := u.far hh hx hl (hu _ hx)
    exact (he p hp p hz).false.elim

end Prismatoid.Wing

