import PrismatoidBloomSpec
import Mathlib.Topology.Piecewise

/-!
Collision-free steps compose. The endpoints of each step carry
the same material point labels, so equality at a contact can be
tracked across a junction, including contacts on cut edges.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set

variable {I V : Type*} [PseudoMetricSpace V]

/-- A motion of a family of closed faces from placement `a` to
placement `b`, through placements satisfying the required rigidity
and hinge constraints `admissible`. -/
structure MotionBetween (P : I → Set V) (admissible : (I → V → V) → Prop)
    (a b : I → V → V) where
  position : ℝ → I → V → V
  continuous : ∀ i, ContinuousOn (fun z : ℝ × V => position z.1 i z.2)
    (Icc (0 : ℝ) 1 ×ˢ P i)
  allowed : ∀ t ∈ Icc (0 : ℝ) 1, admissible (position t)
  start : ∀ i, ∀ p ∈ P i, position 0 i p = a i p
  finish : ∀ i, ∀ p ∈ P i, position 1 i p = b i p
  contacts : Spec.ContactsDecrease (P := P) position

namespace MotionBetween

variable {P : I → Set V} {admissible : (I → V → V) → Prop}
variable {a b c : I → V → V}

/-- Distances between material points of hinged faces are nondecreasing. -/
def MonotoneHinges (m : MotionBetween P admissible a b) (R : I → I → Prop)
    (distance : V → V → ℝ) : Prop :=
  ∀ i j, R i j → ∀ p ∈ P i, ∀ q ∈ P j,
    MonotoneOn (fun t => distance (m.position t i p) (m.position t j q)) (Icc (0 : ℝ) 1)

def constant (h : admissible a) (ha : ∀ i, ContinuousOn (a i) (P i)) :
    MotionBetween P admissible a a where
  position _ := a
  continuous i := (ha i).comp continuous_snd.continuousOn (fun _ hz => hz.2)
  allowed _ _ := h
  start _ _ _ := rfl
  finish _ _ _ := rfl
  contacts := by intro s hs t ht hst i j p hp q hq hz; exact hz

def concatenatePosition (f : MotionBetween P admissible a b)
    (g : MotionBetween P admissible b c) (t : ℝ) : I → V → V :=
  if t ≤ 1/2 then f.position (2*t) else g.position (2*t-1)

theorem leftTime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (he : t ≤ 1/2) :
    2*t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith⟩

theorem rightTime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (he : 1/2 ≤ t) :
    2*t-1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩

theorem contact_concat (f : MotionBetween P admissible a b)
    (g : MotionBetween P admissible b c) :
    Spec.ContactsDecrease (P := P) (concatenatePosition f g) := by
  intro s hs t ht hst i j p hp q hq he
  by_cases hx : t ≤ 1/2
  · have hs' := hst.trans hx
    simp only [concatenatePosition,ite_eq_left hx,ite_eq_left hs'] at *
    exact f.contacts _ (leftTime hs hs') _ (leftTime ht hx) (by linarith) i j p hp q hq he
  · have hx' := (lt_of_not_ge hx).le
    have hct := rightTime ht hx'
    simp only [concatenatePosition,ite_eq_right hx] at he
    by_cases hy : s ≤ 1/2
    · have hb := g.contacts 0 (by simp) _ hct hct.1 i j p hp q hq he
      rw [g.start i p hp,g.start j q hq,← f.finish i p hp,← f.finish j q hq] at hb
      simp only [concatenatePosition,ite_eq_left hy]
      exact f.contacts _ (leftTime hs hy) 1 (by simp) (leftTime hs hy).2 i j p hp q hq hb
    · simp only [concatenatePosition,ite_eq_right hy]
      exact g.contacts _ (rightTime hs (lt_of_not_ge hy).le) _ hct (by linarith) i j p hp q hq he

theorem continuous_concat (f : MotionBetween P admissible a b)
    (g : MotionBetween P admissible b c) (hP : ∀ i, IsClosed (P i)) (i : I) :
    ContinuousOn (fun z : ℝ × V => concatenatePosition f g z.1 i z.2) (Icc (0 : ℝ) 1 ×ˢ P i) := by
  let L : Set (ℝ × V) := Icc (0 : ℝ) (1/2) ×ˢ P i
  let R : Set (ℝ × V) := Icc (1/2 : ℝ) 1 ×ˢ P i
  have hL : IsClosed L := isClosed_Icc.prod (hP i)
  have hR : IsClosed R := isClosed_Icc.prod (hP i)
  have hf : Continuous (fun z : ℝ × V => (2*z.1,z.2)) := by fun_prop
  have hg : Continuous (fun z : ℝ × V => (2*z.1-1,z.2)) := by fun_prop
  have hl : ContinuousOn (fun z : ℝ × V => f.position (2*z.1) i z.2) L :=
    (f.continuous i).comp hf.continuousOn (fun z hz => ⟨leftTime
      ⟨hz.1.1,hz.1.2.trans (by norm_num)⟩ hz.1.2,hz.2⟩)
  have hr : ContinuousOn (fun z : ℝ × V => g.position (2*z.1-1) i z.2) R :=
    (g.continuous i).comp hg.continuousOn (fun z hz => ⟨rightTime
      ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans hz.1.1,hz.1.2⟩ hz.1.1,hz.2⟩)
  have hl' := hl.congr (fun z (hz : z ∈ L) => show
      concatenatePosition f g z.1 i z.2 = f.position (2*z.1) i z.2 by
        rw [concatenatePosition,ite_eq_left hz.1.2])
  have hr' := hr.congr (fun z (hz : z ∈ R) => show
      concatenatePosition f g z.1 i z.2 = g.position (2*z.1-1) i z.2 by
    rcases hz.1.1.eq_or_lt with eq | h
    · rw [← eq,concatenatePosition,ite_eq_left le_rfl]
      norm_num
      rw [f.finish i z.2 hz.2,g.start i z.2 hz.2]
    · rw [concatenatePosition,ite_eq_right h.not_ge])
  apply (hl'.union_of_isClosed hr' hL hR).mono
  intro z hz
  rcases le_or_gt z.1 (1/2) with ht | ht
  · exact Or.inl ⟨⟨hz.1.1,ht⟩,hz.2⟩
  · exact Or.inr ⟨⟨ht.le,hz.1.2⟩,hz.2⟩

/-- Concatenate two motions by running each in half the unit
interval. No coincidence can be reintroduced at the join. -/
def concatenate (f : MotionBetween P admissible a b) (g : MotionBetween P admissible b c)
    (hP : ∀ i, IsClosed (P i)) : MotionBetween P admissible a c where
  position := concatenatePosition f g
  continuous := continuous_concat f g hP
  allowed t ht := by
    by_cases he : t ≤ 1/2
    · rw [concatenatePosition,ite_eq_left he]
      exact f.allowed _ (leftTime ht he)
    · rw [concatenatePosition,ite_eq_right he]
      exact g.allowed _ (rightTime ht (lt_of_not_ge he).le)
  start i p hp := by simpa [concatenatePosition] using f.start i p hp
  finish i p hp := by
    rw [concatenatePosition,ite_eq_right (by norm_num : ¬(1 : ℝ) ≤ 1/2)]
    norm_num
    exact g.finish i p hp
  contacts := contact_concat f g

theorem monotoneHinges_concatenate {R : I → I → Prop} {distance : V → V → ℝ}
    {f : MotionBetween P admissible a b} {g : MotionBetween P admissible b c}
    (hf : f.MonotoneHinges R distance) (hg : g.MonotoneHinges R distance)
    (closed : ∀ i, IsClosed (P i)) : (f.concatenate g closed).MonotoneHinges R distance := by
  intro i j adjacent p hp q hq s hs t ht hst
  change distance (concatenatePosition f g s i p) (concatenatePosition f g s j q) ≤
    distance (concatenatePosition f g t i p) (concatenatePosition f g t j q)
  by_cases ht' : t ≤ 1/2
  · have hs' := hst.trans ht'
    simpa only [concatenatePosition,ite_eq_left hs',ite_eq_left ht'] using
      hf i j adjacent p hp q hq (leftTime hs hs') (leftTime ht ht') (by linarith)
  · have ht'' := rightTime ht (lt_of_not_ge ht').le
    by_cases hs' : s ≤ 1/2
    · have left := hf i j adjacent p hp q hq (leftTime hs hs') (by simp : 1 ∈ Icc (0 : ℝ) 1)
        (leftTime hs hs').2
      have right := hg i j adjacent p hp q hq (by simp : 0 ∈ Icc (0 : ℝ) 1) ht'' ht''.1
      simp only [f.finish i p hp,f.finish j q hq] at left
      simp only [g.start i p hp,g.start j q hq] at right
      simpa only [concatenatePosition,ite_eq_left hs',ite_eq_right ht'] using left.trans right
    · simpa only [concatenatePosition,ite_eq_right hs',ite_eq_right ht'] using
        hg i j adjacent p hp q hq (rightTime hs (lt_of_not_ge hs').le) ht'' (by linarith)

/-- Only the restrictions of the endpoint maps to the material
faces affect a motion. -/
def retarget (m : MotionBetween P admissible a b) {a' b' : I → V → V}
    (ha : ∀ i, EqOn (a i) (a' i) (P i)) (hb : ∀ i, EqOn (b i) (b' i) (P i)) :
    MotionBetween P admissible a' b' where
  position := m.position
  continuous := m.continuous
  allowed := m.allowed
  start i p hp := (m.start i p hp).trans (ha i hp)
  finish i p hp := (m.finish i p hp).trans (hb i hp)
  contacts := m.contacts

end MotionBetween

end Prismatoid.Bloom
