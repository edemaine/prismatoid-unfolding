import PrismatoidBloomPhase

/-!
# Timing the opening of a hinge tree

A child labels the hinge to its parent. A partial schedule covers a set
of children D. A change of distance across a hinge between s and t must
straddle some part of its assigned interval. This formulation composes
even at a common endpoint of two intervals.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Solid

def Window (a : ℝ × ℝ) : Prop := 0 ≤ a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 1

def During (a : ℝ × ℝ) (d : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
    d s ≠ d t → a.1 < t ∧ s < a.2

structure Schedule (D : FaceId → Prop) where
  time : FaceId → ℝ × ℝ
  valid : ∀ i, D i → Window (time i)
  exclusive : ∀ i j, D i → D j → (time i).1 < (time j).2 → (time j).1 < (time i).2 → i = j

namespace Schedule

variable {D E H : FaceId → Prop}

def none : Schedule (fun _ => False) :=
  ⟨fun _ => (0,0),fun _ h => h.elim,fun _ _ h => h.elim⟩

def single (k : FaceId) : Schedule (· = k) :=
  ⟨fun _ => (0,1),fun _ _ => ⟨le_rfl,zero_lt_one,le_rfl⟩,
   fun _ _ hi hj _ _ => hi.trans hj.symm⟩

def Controls (W : Schedule D) (j : FaceId) (d : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
    d s ≠ d t → D j ∧ (W.time j).1 < t ∧ s < (W.time j).2

theorem constant (W : Schedule D) {j : FaceId} {d : ℝ → ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, d s = d t) : W.Controls j d :=
  fun s hs t ht _ ne => (ne (h s hs t ht)).elim

theorem moving (k : FaceId) {d : ℝ → ℝ} : (single k).Controls k d := by
  intro s hs t ht hst ne
  have lt := hst.lt_of_ne (fun e => ne (congrArg d e))
  exact ⟨rfl,hs.1.trans_lt lt,lt.trans_le ht.2⟩

theorem moving_of_eq {k j : FaceId} {d : ℝ → ℝ} (e : j = k) :
    (single k).Controls j d := by subst j; exact moving k

def combine (W : Schedule D) (V : Schedule E)
    (split : ∀ i, H i ↔ D i ∨ E i) (sep : ∀ i, D i → ¬E i) : Schedule H := by
  classical
  let time (i) := if D i then ((W.time i).1 / 2, (W.time i).2 / 2)
    else (((V.time i).1 + 1) / 2, ((V.time i).2 + 1) / 2)
  refine ⟨time,?_,?_⟩
  · intro i hi
    rcases (split i).mp hi with h|h
    · obtain ⟨a,b,c⟩ := W.valid i h
      simp only [time,ite_eq_left h,Window]
      constructor <;> [linarith; constructor <;> linarith]
    · obtain ⟨a,b,c⟩ := V.valid i h
      simp only [time,ite_eq_right (fun e => sep i e h),Window]
      constructor <;> [linarith; constructor <;> linarith]
  · intro i j hi hj
    rcases (split i).mp hi with h|h <;> rcases (split j).mp hj with k|k
    · simp only [time,ite_eq_left h,ite_eq_left k]
      intro a b
      exact W.exclusive i j h k (by linarith) (by linarith)
    · simp only [time,ite_eq_left h,ite_eq_right (fun e => sep j e k)]
      intro _ b
      linarith [(W.valid i h).2.2,(V.valid j k).1]
    · simp only [time,ite_eq_left k,ite_eq_right (fun e => sep i e h)]
      intro a
      exfalso
      linarith [(W.valid j k).2.2,(V.valid i h).1]
    · simp only [time,ite_eq_right (fun e => sep i e h),ite_eq_right (fun e => sep j e k)]
      intro a b
      exact V.exclusive i j h k (by linarith) (by linarith)

open MotionBetween in
theorem compose {W : Schedule D} {V : Schedule E}
    {j : FaceId} {f g : ℝ → ℝ} (hf : W.Controls j f) (hg : V.Controls j g)
    (split : ∀ i, H i ↔ D i ∨ E i) (sep : ∀ i, D i → ¬E i) (eq : f 1 = g 0) :
    (W.combine V split sep).Controls j
      (fun t => if t ≤ 1/2 then f (2*t) else g (2*t-1)) := by
  classical
  intro s hs t ht hst ne
  have left {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b)
      (sa : a = 2*s) (tb : b ≤ 2*t) (h : f a ≠ f b) :
      H j ∧ ((W.combine V split sep).time j).1 < t ∧ s < ((W.combine V split sep).time j).2 := by
    obtain ⟨d,x,y⟩ := hf a ha b hb hab h
    refine ⟨(split j).mpr (.inl d),?_⟩
    simp only [combine,ite_eq_left d]
    constructor <;> linarith
  have right {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b)
      (sa : 2*s-1 ≤ a) (tb : b = 2*t-1) (h : g a ≠ g b) :
      H j ∧ ((W.combine V split sep).time j).1 < t ∧ s < ((W.combine V split sep).time j).2 := by
    obtain ⟨d,x,y⟩ := hg a ha b hb hab h
    refine ⟨(split j).mpr (.inr d),?_⟩
    simp only [combine,ite_eq_right (fun e => sep j e d)]
    constructor <;> linarith
  by_cases h : t ≤ 1/2
  · have k := hst.trans h
    simp only [ite_eq_left h,ite_eq_left k] at ne
    exact left (leftTime hs k) (leftTime ht h) (by linarith) rfl le_rfl ne
  have ht' := rightTime ht (le_of_not_ge h)
  by_cases k : s ≤ 1/2
  · simp only [ite_eq_left k,ite_eq_right h] at ne
    by_cases e : f (2*s) = f 1
    · exact right (by simp : (0:ℝ) ∈ Icc 0 1) ht' ht'.1 (by linarith) rfl
        (fun bad => ne (e.trans (eq.trans bad)))
    exact left (leftTime hs k) (by simp) (leftTime hs k).2 rfl (by linarith) e
  simp only [ite_eq_right k,ite_eq_right h] at ne
  exact right (rightTime hs (le_of_not_ge k)) ht' (by linarith) le_rfl rfl ne

end Schedule

variable {valid : FaceId → Prop} {P : Subtype valid → Set Space}
  {adm : (Subtype valid → Space → Space) → Prop} {a b c : Subtype valid → Space → Space}
  {R : FaceId → FaceId → Prop} {D E H : FaceId → Prop}

def MotionBetween.Timed (m : MotionBetween P adm a b) (R : FaceId → FaceId → Prop)
    (W : Schedule D) : Prop :=
  ∀ i j, R i.val j.val → ∀ p ∈ P i, ∀ q ∈ P j,
    W.Controls j.val (fun t => square (m.position t i p - m.position t j q))

theorem MotionBetween.timed_join {f : MotionBetween P adm a b} {g : MotionBetween P adm b c}
    {W : Schedule D} {V : Schedule E} (hf : f.Timed R W) (hg : g.Timed R V)
    (closed : ∀ i, IsClosed (P i)) (split : ∀ i, H i ↔ D i ∨ E i) (sep : ∀ i, D i → ¬E i) :
    (f.concatenate g closed).Timed R (W.combine V split sep) := by
  intro i j hr p hp q hq
  have cert := Schedule.compose (hf i j hr p hp q hq) (hg i j hr p hp q hq) split sep
    (by rw [f.finish i p hp,f.finish j q hq,g.start i p hp,g.start j q hq])
  unfold Schedule.Controls at *
  intro s hs t ht hst ne
  apply cert s hs t ht hst
  by_cases a' : s ≤ 1/2 <;> by_cases b' : t ≤ 1/2 <;>
    simpa only [concatenate,concatenatePosition,a',b',ite_true,ite_false] using ne

end Prismatoid.Bloom

namespace Prismatoid.Wing

open Set Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w) {h : ℝ}

/-- At each fan direction the sweep finishes one hinge and starts the next. -/
def eventTime (x : ℝ) := (u.fan.R - x) / (u.fan.R - u.fan.L)

theorem event_le {x t : ℝ} : u.eventTime x ≤ t ↔ u.phaseAngle t ≤ x := by
  rw [eventTime,div_le_iff₀ (sub_pos.mpr u.fan.order),phaseAngle]
  constructor <;> intro e <;> linarith

theorem le_event {x t : ℝ} : t ≤ u.eventTime x ↔ x ≤ u.phaseAngle t := by
  rw [eventTime,le_div_iff₀ (sub_pos.mpr u.fan.order),phaseAngle]
  constructor <;> intro e <;> linarith

theorem event_anti : StrictAnti u.eventTime := by
  intro x y lt
  exact div_lt_div_of_pos_right (sub_lt_sub_left lt _) (sub_pos.mpr u.fan.order)

def previous (y x : ℝ) := (x = u.fan.L ∨ u.fan.takes x) ∧ x < y ∧
  ∀ i ∈ u.fan.s, i < y → i ≤ x

theorem previous_unique {y x z : ℝ} (hx : u.previous y x) (hz : u.previous y z) : x = z := by
  have le {a b : ℝ} (ha : u.previous y a) (hb : u.previous y b) : a ≤ b := by
    rcases ha.1 with e|h
    · rw [e]
      exact hb.1.elim (fun e => e.ge) (fun h => h.2.1.le)
    exact hb.2.2 _ h.1 ha.2.1
  exact (le hx hz).antisymm (le hz hx)

theorem sweep_times : ∃ W : Schedule u.owns, ∀ y x, u.fan.takes y → u.previous y x →
    W.time (.upper (u.angle y)) = (u.eventTime y,u.eventTime x) := by
  classical
  have ex (i) (hi : u.owns i) : ∃ y x, u.fan.takes y ∧ i = .upper (u.angle y) ∧ u.previous y x := by
    obtain ⟨y,hy,rfl⟩ := hi
    rcases u.earlier hy with f|⟨x,hf⟩
    · exact ⟨y,_,hy,rfl,.inl rfl,hy.2.1,f⟩
    exact ⟨y,x,hy,rfl,.inr hf.prev,hf.order,hf.gap⟩
  choose! y x hy he hx using ex
  let time (i) := (u.eventTime (y i),u.eventTime (x i))
  refine ⟨⟨time,?_,?_⟩,?_⟩
  · intro i hi
    refine ⟨u.le_event.mpr ?_,u.event_anti (hx i hi).2.1,u.event_le.mpr ?_⟩
    · rw [phaseAngle_zero]
      exact u.fan.within (hy i hi)
    rw [phaseAngle_one]
    exact (hx i hi).1.elim (fun e => e.ge) (fun h => h.2.1.le)
  · intro i j hi hj a b
    rcases lt_trichotomy (y i) (y j) with e|e|e
    · exact (a.not_ge (u.event_anti.antitone ((hx j hj).2.2 _ (hy i hi).1 e))).elim
    · exact (he i hi).trans ((congrArg (fun z => FaceId.upper (u.angle z)) e).trans (he j hj).symm)
    exact (b.not_ge (u.event_anti.antitone ((hx i hi).2.2 _ (hy j hj).1 e))).elim
  · intro z l hz hl
    have hi : u.owns (.upper (u.angle z)) := ⟨z,hz,rfl⟩
    have eq : y _ = z := u.owns_unique (he _ hi) rfl
    have e := hx _ hi
    rw [eq] at e
    simp only [time,eq,u.previous_unique e hl]

theorem sweep_control {W : Schedule u.owns}
    (hw : ∀ y x, u.fan.takes y → u.previous y x →
      W.time (.upper (u.angle y)) = (u.eventTime y,u.eventTime x))
    (hh : 0 < h) (hu : ¬u.leads) (still : FaceId → Space → Space)
    {i j : FaceId} {T : Patch} (edge : w.Retain j i T)
    {p q : Space} (hp : p ∈ c.source h i) (hq : q ∈ c.source h j) :
    W.Controls j (fun t => square (u.phasePlacement still h t i p -
      u.phasePlacement still h t j q)) := by
  have fixed {a b : FaceId} (ha : ¬u.owns a) (hb : ¬u.owns b) :
      W.Controls b (fun t => square (u.phasePlacement still h t a p -
        u.phasePlacement still h t b q)) := by
    apply Schedule.constant
    intro s _ t _
    rw [u.phasePlacement_still still ha,u.phasePlacement_still still hb,
      u.phasePlacement_still still ha,u.phasePlacement_still still hb]
  have bot (n : Point) : ¬u.owns (.bottom n) := by rintro ⟨_,_,e⟩; cases e
  cases edge with
  | bottom => exact fixed (by rintro ⟨_,_,e⟩; cases e) (bot _)
  | start v y hy hf =>
    by_cases e : u = v
    · subst v
      intro s hs t ht hst ne
      refine ⟨⟨y,hy,rfl⟩,?_⟩
      rw [hw y _ hy ⟨.inl rfl,hy.2.1,hf⟩]
      constructor
      · by_contra! bad
        have b := u.le_event.mp bad
        have a := b.trans (u.phaseAngle_decreasing hst)
        apply ne
        simp only [u.phasePlacement_still still (bot _),u.phasePlacement_move still hy rfl,
          inwardTrace,ite_eq_left a,ite_eq_left b]
      · exact (hst.lt_of_ne (fun e => ne (by rw [e]))).trans_le
          (ht.2.trans (u.le_event.mpr u.phaseAngle_one.ge))
    exact fixed (bot _) ((u.phase_owner_of_upper hy).not.mpr e)
  | next v x y hf =>
    by_cases e : u = v
    · subst v
      intro s hs t ht hst ne
      refine ⟨⟨y,hf.next,rfl⟩,?_⟩
      rw [hw y x hf.next ⟨.inr hf.prev,hf.order,hf.gap⟩]
      simp only [u.phasePlacement_move still hf.prev rfl,u.phasePlacement_move still hf.next rfl,
        u.inwardTrace_rollingPlane hh hf.prev hp,u.inwardTrace_rollingPlane hh hf.next hq] at ne
      constructor
      · by_contra! bad
        have b := u.le_event.mp bad
        have a := b.trans (u.phaseAngle_decreasing hst)
        exact ne (by simp only [min_eq_right a,min_eq_right b,
          min_eq_right (hf.order.le.trans a),min_eq_right (hf.order.le.trans b)])
      · by_contra! bad
        have a := u.event_le.mp bad
        have b := (u.phaseAngle_decreasing hst).trans a
        exact ne (by simp only [min_eq_left a,min_eq_left b,min_eq_left (a.trans hf.order.le),
          min_eq_left (b.trans hf.order.le),u.rollingPlane_rigid hh])
    exact fixed ((u.phase_owner_of_upper hf.prev).not.mpr e) ((u.phase_owner_of_upper hf.next).not.mpr e)
  | cap =>
    apply fixed _ (by rintro ⟨_,_,e⟩; cases e)
    rintro ⟨y,hy,hEq⟩
    unfold Plan.socket at hEq
    split at hEq
    · rename_i hpos
      exact hu (u.of_hinge hpos hy (FaceId.upper.inj hEq).symm)
    · cases hEq

end Prismatoid.Wing
