import PrismatoidWalk

/-!
A height-independent choice of connection. For each height derive
the actual hinge turn and reference directions, including the zero
turn. The branch deciding the first split is a comparison on the
footprints alone.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native
open Development

structure Plan (c : Chart) where
  η : ℝ
  b : Point
  start : Outgoing c.B 0 b
  choice : (η = 0 ∧ (Full c.A → 2*π ∈ c.s)) ∨ c.Eligible η

theorem Chart.plan (c : Chart) (h : c.MarkedRoot) (hf : Full c.A) : Nonempty (Plan c) ∨ Nonempty (Plan c.flip) := by
  rcases Chart.choose h hf with hs | ⟨η,he⟩ | ⟨η,he⟩
  · obtain ⟨_,b,_,hb,_⟩ := (c.base.edge _ c.base.list.start).endpoints
    exact Or.inl ⟨0,b,hb,Or.inl ⟨rfl,fun _ => hs⟩⟩
  · obtain ⟨_,b,_,hb,_⟩ := (c.base.edge _ c.base.list.start).endpoints
    exact Or.inl ⟨η,b,hb,Or.inr he⟩
  · obtain ⟨_,b,_,hb,_⟩ := (c.flip.base.edge _ c.flip.base.list.start).endpoints
    exact Or.inr ⟨η,b,hb,Or.inr he⟩

namespace Plan

variable {c : Chart} (w : Plan c) {h x y : ℝ}

def openTurn := 0 < w.η ∧ 0 < c.G + c.g w.η
def β (h : ℝ) := tilt h (-w.b).1 (-w.b).2 0 - tilt h (-w.b).1 (-w.b).2 w.η
def d (h : ℝ) := max 0 (w.β h)
def r (h : ℝ) := w.η+w.β h-w.d h
def σ (h : ℝ) := w.d h+w.r h
def hingeAngle := FanChain.Fan.lifted w.η
def lidAt (h : ℝ) := c.capImage h (w.σ h)
def hingeAt (h : ℝ) := c.rim h (w.σ h) w.hingeAngle

theorem eta_range : 0 ≤ w.η ∧ w.η < π := by
  rcases w.choice with ⟨hz,_⟩ | he
  · rw [hz]
    exact ⟨le_rfl,pi_pos⟩
  · exact ⟨he.1.pos.le,he.1.short⟩

theorem shared (he : w.η = 0) (hf : Full c.A) : 2*π ∈ c.s :=
  (w.choice.resolve_right (fun h => h.1.pos.ne' he)).2 hf

theorem unshared (he : 0 < w.η) : c.Next w.η :=
  (w.choice.resolve_left (fun h => he.ne' h.1)).1

theorem hinge_range : w.hingeAngle ∈ Ioc 0 (2*π) := by
  unfold hingeAngle FanChain.Fan.lifted
  rcases w.eta_range.1.eq_or_lt with he | he
  · rw [← he,ite_eq_right (lt_irrefl _),add_zero]
    exact ⟨two_pi_pos,le_rfl⟩
  · rw [ite_eq_left he]
    exact Reversal.full c.cap (w.unshared he).upper

theorem hinge_mem (hf : Full c.A) : w.hingeAngle ∈ c.s := by
  unfold hingeAngle FanChain.Fan.lifted
  rcases w.eta_range.1.eq_or_lt with he | he
  · rw [← he,ite_eq_right (lt_irrefl _),add_zero]
    exact w.shared he.symm hf
  · rw [ite_eq_left he]
    exact (w.unshared he).upper

theorem first (hx : x ∈ c.s) : w.η ≤ x := by
  rcases w.eta_range.1.eq_or_lt with he | he
  · exact he.ge.trans (c.cap.strict _ hx).1.le
  · exact (w.unshared he).first _ hx

theorem bottom (hx : x ∈ c.t) (hp : 0 < x) : w.η < x := by
  rcases w.eta_range.1.eq_or_lt with he | he
  · exact he.ge.trans_lt hp
  · exact (w.unshared he).bottom _ hx hp

theorem actual (h : ℝ) :
    tilt h (-w.b).1 (-w.b).2 0 = w.β h + tilt h (-w.b).1 (-w.b).2 w.η :=
  (sub_add_cancel _ _).symm

theorem actual_turn (hh : 0 < h) : w.β h = turn h (gap (-w.b).1 (-w.b).2) 0 w.η := by
  have he := turn_fixed_pair hh (-w.b).1 (-w.b).2 0 w.η
  unfold bearing at he
  unfold β
  linarith

theorem turn_at_pivot (hh : 0 < h) (he : 0 < w.η) :
    w.β h = angleAt h (relative c.A w.b) 0 w.η := by
  have ha : Supports (relative c.A w.b) 0 (-w.b) := by simpa using rel_support w.b c.start_A
  have hb : Supports (relative c.A w.b) w.η (-w.b) := by
    simpa using rel_support w.b ((w.unshared he).apex ⟨he.le,le_rfl⟩)
  have e := first_turn hh (rel_compact (Polygon.compact _ _) _) ha hb he w.eta_range.2
  exact sub_eq_iff_eq_add.mpr e

theorem turn_bounds (hh : 0 < h) (he : 0 < w.η) :
    -w.η < w.β h ∧ w.β h < w.η := by
  rw [w.actual_turn hh]
  simpa only [sub_zero] using turn_contraction hh (gap_cont (-w.b).1 (-w.b).2) he

theorem beta_zero (he : w.η = 0) (h : ℝ) : w.β h = 0 := by simp [β,he]

theorem coordinates (he : 0 < w.η) :
    c.G+c.g w.η = (-w.b).1+gap (-w.b).1 (-w.b).2 w.η := by
  rw [c.root_score w.start.1,(w.unshared he).score_at w.start ⟨he.le,le_rfl⟩]

theorem beta_nonpos (hh : 0 < h) (hn : ¬w.openTurn) : w.β h ≤ 0 := by
  rcases w.eta_range.1.eq_or_lt with he | he
  · exact (w.beta_zero he.symm h).le
  rw [w.actual_turn hh]
  apply adjacent_turn hh _ _ he w.eta_range.2
  have ht : c.G+c.g w.η ≤ 0 := le_of_not_gt (fun ho => hn ⟨he,ho⟩)
  rw [show gap (-w.b).1 (-w.b).2 0 = (-w.b).1 by simp [gap],← w.coordinates he]
  exact ht

theorem swing (hh : 0 < h) (ho : w.openTurn) : Swing c.B c.s c.ℓ h (w.β h) w.η w.b := by
  have he := w.unshared ho.1
  have hx := w.choice.resolve_left (fun h => ho.1.ne' h.1)
  refine ⟨c.cap,hh,ho.1,w.eta_range.2,w.start.1,he.startB w.start ⟨ho.1.le,le_rfl⟩,
    he.first,(hx.2.resolve_left ho.2.not_ge) w.b w.start,?_,w.actual h⟩
  exact ho.2.trans_eq (w.coordinates ho.1)

theorem flat (hh : 0 < h) (hn : ¬w.openTurn) : w.d h = 0 :=
  max_eq_left (w.beta_nonpos hh hn)

theorem raised (hh : 0 < h) (ho : w.openTurn) : w.d h = w.β h ∧ w.r h = w.η := by
  have e : w.d h = w.β h := max_eq_right (w.swing hh ho).bounds.1.le
  exact ⟨e,by rw [r,e,add_sub_cancel_right]⟩

theorem d_range (hh : 0 < h) : 0 ≤ w.d h ∧ w.d h < π/2 ∧ w.d h ≤ w.η := by
  by_cases ho : w.openTurn
  · obtain ⟨h₁,h₂,h₃⟩ := (w.swing hh ho).bounds
    rw [(w.raised hh ho).1]
    exact ⟨h₁.le,h₃,h₂.le⟩
  · rw [w.flat hh ho]
    exact ⟨le_rfl,by linarith [pi_pos],w.eta_range.1⟩

theorem r_range (hh : 0 < h) : 0 ≤ w.r h ∧ w.r h ≤ w.η ∧ (0 < w.η → 0 < w.r h) := by
  by_cases ho : w.openTurn
  · rw [(w.raised hh ho).2]
    exact ⟨ho.1.le,le_rfl,id⟩
  rw [r,w.flat hh ho,sub_zero]
  rcases w.eta_range.1.eq_or_lt with he | he
  · rw [w.beta_zero he.symm h,add_zero]
    exact ⟨he.le,le_rfl,id⟩
  · exact ⟨by linarith [(w.turn_bounds hh he).1],by linarith [w.beta_nonpos hh ho],
      fun _ => by linarith [(w.turn_bounds hh he).1]⟩

theorem sigma_eq (h : ℝ) : w.σ h = w.η + w.β h := by unfold σ r; ring

theorem sigma_shared (h : ℝ) (he : w.η = 0) : w.σ h = 0 := by
  rw [sigma_eq,beta_zero w he h,he,add_zero]

theorem root_case (h : ℝ) : 2*π ∉ c.s ∨ w.σ h = 0 := by
  rcases w.eta_range.1.eq_or_lt with e | e
  · exact Or.inr (w.sigma_shared h e.symm)
  · exact Or.inl (w.unshared e).unshared

theorem k_zero (hh : 0 < h) : c.k * sin (w.d h) = 0 := by
  rcases w.eta_range.1.eq_or_lt with e | e
  · have hd := (w.d_range hh).1.antisymm (by linarith [(w.d_range hh).2.2])
    rw [← hd,sin_zero,mul_zero]
  · rw [c.zero_k (w.unshared e).unshared,zero_mul]

theorem cone_forward (hh : 0 < h) (i : ℝ) (hi : i ∈ c.s) :
    w.d h ≤ i ∧ w.η ≤ i ∧ i ≤ 2*π+w.η := by
  have he := w.first hi
  exact ⟨(w.d_range hh).2.2.trans he,he,by
    linarith [w.eta_range.1,(Reversal.full c.cap hi).2]⟩

theorem cone_reverse (hh : 0 < h) (i : ℝ) (hi : i ∈ c.flip.s) :
    -w.d h ≤ i ∧ -w.η ≤ i ∧ i ≤ 2*π-w.η := by
  obtain ⟨hp,hs⟩ := Reversal.full c.flip.cap hi
  refine ⟨by linarith [(w.d_range hh).1],by linarith [w.eta_range.1],?_⟩
  rcases w.eta_range.1.eq_or_lt with hη | hη
  · linarith
  have he : i < 2*π := hs.lt_of_ne (by
    intro e
    subst i
    exact (w.unshared hη).unshared ((in_rev_end c.cap).mp hi))
  have hm : back i ∈ c.s := (in_rev_mid c.cap
      (show back i ∈ Ioo 0 (2*π) from ⟨sub_pos.mpr he,sub_lt_self _ hp⟩)).mp
    (by rw [back_back]; exact hi)
  have hl := w.first hm
  unfold back at hl
  linarith

theorem side_forward (hh : 0 < h) :
    (0 < w.r h ∧ w.r h ≤ w.η) ∨ (w.η ≤ w.r h ∧ w.r h ≤ 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := w.r_range hh
  rcases w.eta_range.1.eq_or_lt with e | e
  · exact Or.inr ⟨by linarith,by linarith⟩
  · exact Or.inl ⟨h₃ e,h₂⟩

theorem side_reverse (hh : 0 < h) : -w.η ≤ -w.r h ∧ -w.r h ≤ 0 :=
  ⟨neg_le_neg (w.r_range hh).2.1,neg_nonpos.mpr (w.r_range hh).1⟩

end Plan

end Prismatoid

