import PrismatoidBloomSwing
import PrismatoidBloomTransport

/-!
In the first roll the entire table patch moves from the base
plane to the root plane, in coordinates attached to the solid.
The backward fan can already occupy the root plane. The axis
test uses the original body in the open step and the flat petal
contacts at landing.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native

variable {h g x : ℝ} {b p : Point}

/-- A swinging plane meets its original inclined plane along
the hinge until the return to that plane is complete. -/
theorem swing_contacts_inclined (hh : 0 < h) {t : ℝ} (ht : 0 < t)
    (he : proj x ((swing h g x t b p).1-b) = g*((swing h g x t b p).2/h)) :
    proj x (p-b) = 0 := by
  let d := (1-t)*h
  let v := (1-t)*g+t
  let r := proj x (p-b)
  have hN : H d v ≠ 0 := by
    by_cases ht' : t = 1
    · simp [d,v,ht',H]
    · exact (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht')) hh.ne')) (sq_nonneg _))).ne'
  change proj x (b + frame x (v/H d v*r) (tangent x (p-b))-b) = g*(d/H d v*r/h) at he
  simp only [add_sub_cancel_left,frame_proj,sub_self,cos_zero,sin_zero,mul_one,mul_zero,add_zero] at he
  have h₁ := congrArg (fun q => q * H d v * h) he
  field_simp at h₁
  have h₂ : t*r*h = 0 := by
    unfold d v at h₁
    linear_combination h₁
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hh.ne')).resolve_left ht.ne'

end Prismatoid.Bloom

namespace Prismatoid.Plan

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native Bloom

variable {c : Chart} (w : Plan c) {h x : ℝ} {b : Point}

def rootRollPlace (h x : ℝ) (b : Point) (ready : FaceId → Prop)
    (still : FaceId → Space → Space) (t : ℝ) (i : FaceId) (p : Space) : Space := by
  classical
  exact if ready i then Bloom.swing h (score c.B c.A x) x (1-t) b (w.placeMap h i p) else still i p

theorem root_roll_contacts (hh : 0 < h) {a : Point} (hb : Supports c.B x b) (ha : Supports c.A x a)
    {valid : FaceId → Prop} (ready : FaceId → Prop) (still : FaceId → Space → Space)
    (hs : ∀ i, valid i → ¬ready i → ∀ p ∈ c.source h i,
      still i p ∈ hull c.B c.A h ∨ proj x ((still i p).1-b) = score c.B c.A x*((still i p).2/h))
    (hland : ∀ i j, valid i → valid j → ready i → ¬ready j →
      ∀ p ∈ c.source h i, ∀ q ∈ c.source h j,
      onPlane h (score c.B c.A x) x b (w.placeMap h i p) = still j q →
      proj x (w.placeMap h i p-b) = 0) :
    Spec.ContactsDecrease (P := fun i : Subtype valid => c.source h i.val)
      (fun t i => w.rootRollPlace h x b ready still t i.val) := by
  classical
  intro s hs' t ht hst i j p hp q hq he
  rcases ht.1.eq_or_lt with e | hpos
  · have e' : s = t := hst.antisymm (by rw [← e]; exact hs'.1)
    rwa [e']
  have cross {i j : Subtype valid} {p q : Space} (hi : ready i.val) (hj : ¬ready j.val)
      (hp : p ∈ c.source h i.val) (hq : q ∈ c.source h j.val)
      (he : w.rootRollPlace h x b ready still t i.val p = w.rootRollPlace h x b ready still t j.val q) :
      w.rootRollPlace h x b ready still s i.val p = w.rootRollPlace h x b ready still s j.val q := by
    simp only [rootRollPlace,ite_eq_left hi,ite_eq_right hj] at he ⊢
    have hfix : proj x (w.placeMap h i.val p-b) = 0 := by
      rcases ht.2.eq_or_lt with e | e
      · rw [e,sub_self,swing_zero] at he
        exact hland _ _ i.property j.property hi hj _ hp _ hq he
      · rcases hs j.val j.property hj q hq with hK | hplane
        · exact swing_hull_contact hh ⟨sub_pos.mpr e,by linarith⟩ hb ha
            (by rw [score_eq hb ha,difference,proj_sub]) (he.symm ▸ hK)
        · exact swing_contacts_inclined hh (sub_pos.mpr e) (he.symm ▸ hplane)
    rw [swing_axis_constant hfix]
    rwa [swing_axis_constant hfix] at he
  by_cases hi : ready i.val
  · by_cases hj : ready j.val
    · simp only [rootRollPlace,ite_eq_left hi,ite_eq_left hj] at he ⊢
      have e := swing_rigid (x := x) (g := score c.B c.A x) (b := b) hh
        (t := 1-t) ⟨sub_nonneg.mpr ht.2,by linarith⟩ (w.placeMap h i.val p) (w.placeMap h j.val q)
      rw [he,sub_self,show square 0 = 0 by simp [square,FanMotion.sq]] at e
      rw [sub_eq_zero.mp (sq_zero.mp e.symm)]
    · exact cross hi hj hp hq he
  · by_cases hj : ready j.val
    · exact (cross hj hi hq hp he.symm).symm
    · simpa only [rootRollPlace,ite_eq_right hi,ite_eq_right hj] using he

def rootRoll {a : Point} (hh : 0 < h) (hb : Supports c.B x b) (ha : Supports c.A x a)
    {valid : FaceId → Prop} {R : FaceId → FaceId → Prop} (ready : FaceId → Prop)
    (still : FaceId → Space → Space)
    (hV : ∀ i, valid i → c.valid i)
    (hC : ∀ i, valid i → ¬ready i → ContinuousOn (still i) (c.source h i))
    (hs : ∀ i, valid i → ¬ready i → ∀ p ∈ c.source h i,
      still i p ∈ hull c.B c.A h ∨ proj x ((still i p).1-b) = score c.B c.A x*((still i p).2/h))
    (hland : ∀ i j, valid i → valid j → ready i → ¬ready j →
      ∀ p ∈ c.source h i, ∀ q ∈ c.source h j,
      onPlane h (score c.B c.A x) x b (w.placeMap h i p) = still j q →
      proj x (w.placeMap h i p-b) = 0)
    (hF : ∀ i j, R i j → EqOn (w.placeMap h i) (w.placeMap h j) (c.source h i ∩ c.source h j))
    (haxis : ∀ i j, R i j → ready i → ¬ready j → ∀ p ∈ c.source h i ∩ c.source h j,
      proj x (w.placeMap h i p-b) = 0)
    (haxis' : ∀ i j, R i j → ¬ready i → ready j → ∀ p ∈ c.source h i ∩ c.source h j,
      proj x (w.placeMap h j p-b) = 0)
    (h0 : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
      (fun i => w.rootRollPlace h x b ready still 0 i.val)) :
    MotionBetween (fun i : Subtype valid => c.source h i.val)
      (admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val))
      (fun i => w.rootRollPlace h x b ready still 0 i.val) (fun i => w.rootRollPlace h x b ready still 1 i.val) :=
  { position := fun t i => w.rootRollPlace h x b ready still t i.val
    continuous := by
      classical
      intro i
      by_cases hi : ready i.val
      · simp only [rootRollPlace,ite_eq_left hi]
        have ht : Continuous (fun z : ℝ × Space => 1-z.1) := by fun_prop
        have hf := (w.develops hh (hV _ i.property)).1.continuous_point
        exact ((swing_continuous hh).comp (ht.prodMk (hf.comp continuous_snd))).continuousOn
      · simp only [rootRollPlace,ite_eq_right hi]
        exact (hC _ i.property hi).comp continuous_snd.continuousOn (fun _ h => h.2)
    allowed := by
      classical
      intro t ht
      constructor
      · intro i p hp q hq
        by_cases hi : ready i.val
        · simp only [rootRollPlace,ite_eq_left hi]
          rw [swing_rigid hh (t := 1-t) ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩]
          exact (w.develops hh (hV _ i.property)).2.1 _ hp _ hq
        · simpa only [rootRollPlace,ite_eq_right hi] using h0.1 i p hp q hq
      · intro i j hr p hp
        have hI := h0.2 i j hr p hp
        by_cases hi : ready i.val
        · by_cases hj : ready j.val
          · simp only [rootRollPlace,ite_eq_left hi,ite_eq_left hj,hF _ _ hr hp]
          · simp only [rootRollPlace,ite_eq_left hi,ite_eq_right hj,
              swing_axis_constant (haxis _ _ hr hi hj p hp)] at hI ⊢
            exact hI
        · by_cases hj : ready j.val
          · simp only [rootRollPlace,ite_eq_right hi,ite_eq_left hj,
              swing_axis_constant (haxis' _ _ hr hi hj p hp)] at hI ⊢
            exact hI
          · simpa only [rootRollPlace,ite_eq_right hi,ite_eq_right hj] using hI
    start := fun _ _ _ => rfl
    finish := fun _ _ _ => rfl
    contacts := root_roll_contacts w hh hb ha ready still hs hland }

end Prismatoid.Plan
