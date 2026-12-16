import PrismatoidBloomTravelRoll

/-!
A full inward fan phase, including every event along its normal
interval. All other faces remain stationary. The collision tests
allow these stationary faces to be on the original solid, in
completed petals on the table, or in the opposite flat fan.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w) {h : ℝ}

def owns (i : FaceId) : Prop := ∃ x, u.fan.takes x ∧ i = .upper (u.angle x)

theorem owns_unique {i : FaceId} {x y : ℝ}
    (hx : i = .upper (u.angle x)) (hy : i = .upper (u.angle y)) : x = y := by
  have he := FaceId.upper.inj (hx.symm.trans hy)
  simpa only [u.angle_twice] using congrArg u.angle he

def phaseAngle (t : ℝ) := u.fan.R + t*(u.fan.L-u.fan.R)

theorem phaseAngle_zero : u.phaseAngle 0 = u.fan.R := by simp [phaseAngle]
theorem phaseAngle_one : u.phaseAngle 1 = u.fan.L := by unfold phaseAngle; ring

theorem phaseAngle_decreasing : Antitone u.phaseAngle := by
  intro a b hab
  unfold phaseAngle
  linarith only [mul_le_mul_of_nonpos_right hab (sub_nonpos.mpr u.fan.order.le)]

def phasePlacement (still : FaceId → Space → Space) (h t : ℝ) (i : FaceId) (p : Space) : Space := by
  classical
  exact if e : u.owns i then u.inwardTrace h (u.phaseAngle t) e.choose p else still i p

theorem phasePlacement_still (still : FaceId → Space → Space) {i : FaceId} (hi : ¬u.owns i)
    (t : ℝ) (p : Space) : u.phasePlacement still h t i p = still i p := by
  classical
  rw [phasePlacement,dite_eq_right hi]

theorem phasePlacement_move (still : FaceId → Space → Space) {i : FaceId} {y : ℝ}
    (hy : u.fan.takes y) (hi : i = .upper (u.angle y)) (t : ℝ) (p : Space) :
    u.phasePlacement still h t i p = u.inwardTrace h (u.phaseAngle t) y p := by
  classical
  have he : u.owns i := ⟨y,hy,hi⟩
  rw [phasePlacement,dite_eq_left he,u.owns_unique he.choose_spec.2 hi]

theorem phasePlacement_initial (still : FaceId → Space → Space) {i : FaceId}
    (hi : u.owns i) (p : Space) : u.phasePlacement still h 0 i p = p := by
  obtain ⟨y,hy,e⟩ := hi
  rw [u.phasePlacement_move still hy e,u.phaseAngle_zero,inwardTrace,ite_eq_left (u.fan.within hy)]

theorem phasePlacement_final (still : FaceId → Space → Space) {i : FaceId} {y : ℝ}
    (hy : u.fan.takes y) (hi : i = .upper (u.angle y)) (p : Space) :
    u.phasePlacement still h 1 i p =
      onPlane h (score c.B c.A u.anchor) u.anchor u.o.b (w.placeMap h i p) := by
  rw [u.phasePlacement_move still hy hi,u.phaseAngle_one,inwardTrace,ite_eq_right hy.2.1.not_ge,hi,
    u.swingInward_at_anchor hy]

def TablePoint (h : ℝ) (q : Point) : Prop :=
  q ∈ c.B ∨ (∃ z ∈ c.t, q ∈ c.home h z) ∨
    ∃ (v : Wing w) (z : ℝ), u ≠ v ∧ ¬v.wide ∧ v.fan.takes z ∧ q ∈ v.panel h z

/-- A stationary point allowed during an inward fan phase. -/
def StationaryPoint (h : ℝ) (q : Space) : Prop :=
  q ∈ hull c.B c.A h ∨ (∃ p, u.TablePoint h p ∧ q = lift 0 p) ∨
    ∃ (v : Wing w) (z : ℝ) (p : Space), ¬v.leads ∧ u.revSide ≠ v.revSide ∧
      normal u.anchor = normal v.anchor ∧ v.fan.takes z ∧
      p ∈ wall c.B c.A h (v.angle z) ∧ q = v.swingInward h v.fan.L z p

theorem inwardTrace_stationary_contacts (hh : 0 < h) (hu : ¬u.leads)
    {y x t : ℝ} {p q : Space} (hy : u.fan.takes y)
    (hx : u.fan.L ≤ x) (ht : x ≤ t) (hp : p ∈ wall c.B c.A h (u.angle y))
    (hq : u.StationaryPoint h q) (he : u.inwardTrace h x y p = q) :
    u.inwardTrace h t y p = q := by
  rcases hq with h | ⟨r,hr,rfl⟩ | ⟨v,z,r,hv,hs,hn,hz,hr,rfl⟩
  · exact u.inwardTrace_solid_contacts hh hy hx ht hp h he
  · exact u.inwardTrace_table_contacts hh hu hy hx ht hp hr he
  · exact u.inwardTrace_opposing_contacts hh hu hv hs hn hy hz hx ht hp hr he

theorem phase_owner_of_upper {v : Wing w} {z : ℝ} (hz : v.fan.takes z) :
    u.owns (.upper (v.angle z)) ↔ u = v := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact ((Plan.upper_labels hz hx (FaceId.upper.inj he)).1).symm
  · rintro rfl
    exact ⟨z,hz,rfl⟩

theorem phaseHinge (hh : 0 < h) (hu : ¬u.leads) (still : FaceId → Space → Space)
    (hanchor : ∀ p ∈ c.source h (.bottom (normal u.anchor)), still (.bottom (normal u.anchor)) p = p)
    {i j : FaceId} {T : Patch} (hij : w.Retain j i T) {p : Space}
    (hp : p ∈ c.source h i ∩ c.source h j) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hstart : u.phasePlacement still h 0 i p = u.phasePlacement still h 0 j p) :
    u.phasePlacement still h t i p = u.phasePlacement still h t j p := by
  have htime : u.fan.L ≤ u.phaseAngle t := by
    rw [← u.phaseAngle_one]
    exact u.phaseAngle_decreasing ht.2
  have hsame {i j : FaceId} (hi : ¬u.owns i) (hj : ¬u.owns j) (p : Space)
      (he : u.phasePlacement still h 0 i p = u.phasePlacement still h 0 j p) :
      u.phasePlacement still h t i p = u.phasePlacement still h t j p := by
    rw [u.phasePlacement_still still hi,u.phasePlacement_still still hj] at he ⊢
    exact he
  have hbase : ¬u.owns .base := by rintro ⟨_,_,h⟩; cases h
  have hbottom (n : Point) : ¬u.owns (.bottom n) := by rintro ⟨_,_,h⟩; cases h
  have hlid : ¬u.owns .lid := by rintro ⟨_,_,h⟩; cases h
  cases hij with
  | bottom x hx => exact hsame hbase (hbottom _) p hstart
  | start v y hy hf =>
    by_cases e : u = v
    · subst v
      rw [u.phasePlacement_still still (hbottom _),u.phasePlacement_move still hy rfl,
        hanchor p hp.1]
      have hP := hp
      rw [c.source_bottom h u.anchor_mem] at hP
      exact (u.inwardTrace_first_hinge hh hy hf htime hP).symm
    · exact hsame (hbottom _) ((u.phase_owner_of_upper hy).not.mpr e) p hstart
  | next v x y hf =>
    by_cases e : u = v
    · subst v
      rw [u.phasePlacement_move still hf.prev rfl,u.phasePlacement_move still hf.next rfl]
      exact u.inwardTrace_hinge hh hf hp
    · exact hsame ((u.phase_owner_of_upper hf.prev).not.mpr e)
        ((u.phase_owner_of_upper hf.next).not.mpr e) p hstart
  | cap =>
    have hs : ¬u.owns w.socket := by
      rintro ⟨y,hy,hEq⟩
      unfold Plan.socket at hEq
      split at hEq
      · rename_i hpos
        exact hu (u.of_hinge hpos hy (FaceId.upper.inj hEq).symm)
      · cases hEq
    exact hsame hs hlid p hstart

theorem phaseHinge_monotone (hh : 0 < h) (hu : ¬u.leads) (still : FaceId → Space → Space)
    (hanchor : ∀ p ∈ c.source h (.bottom (normal u.anchor)), still (.bottom (normal u.anchor)) p = p)
    {i j : FaceId} {T : Patch} (edge : w.Retain j i T)
    {p q : Space} (hp : p ∈ c.source h i) (hq : q ∈ c.source h j) :
    MonotoneOn (fun t => square (u.phasePlacement still h t i p-
      u.phasePlacement still h t j q)) (Icc 0 1) := by
  have stillPair {i j : FaceId} (hi : ¬u.owns i) (hj : ¬u.owns j) :
      MonotoneOn (fun t => square (u.phasePlacement still h t i p-
        u.phasePlacement still h t j q)) (Icc 0 1) := by
    intro s hs t ht hst
    simp only [u.phasePlacement_still still hi,u.phasePlacement_still still hj,le_rfl]
  have hbase : ¬u.owns .base := by rintro ⟨_,_,h⟩; cases h
  have hbottom (n : Point) : ¬u.owns (.bottom n) := by rintro ⟨_,_,h⟩; cases h
  have hlid : ¬u.owns .lid := by rintro ⟨_,_,h⟩; cases h
  have hleft {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : u.fan.L ≤ u.phaseAngle t := by
    rw [← u.phaseAngle_one]
    exact u.phaseAngle_decreasing ht.2
  cases edge with
  | bottom x hx => exact stillPair hbase (hbottom _)
  | start v y hy hf =>
    by_cases e : u = v
    · subst v
      have hP := u.rollingPlane_anchor_native hh hp
      have hQ := u.rollingPlane_native hh hy hq
      have pmem : p ∈ hull c.B c.A h := in_hull (c.source_bottom h u.anchor_mem ▸ hp)
      have qmem : q ∈ hull c.B c.A h := in_hull hq
      have mono := u.rollingPlane_inward_distances hh hy le_rfl hy.2.1 hf
        (hP.symm ▸ pmem) (hQ.symm ▸ qmem)
      intro s hs t ht hst
      simpa only [u.phasePlacement_still still (hbottom _),u.phasePlacement_move still hy rfl,
        hanchor p hp,u.inwardTrace_rollingPlane hh hy hq,min_eq_right (hleft hs),
        min_eq_right (hleft ht),hP] using mono (u.phaseAngle_decreasing hst)
    · exact stillPair (hbottom _) ((u.phase_owner_of_upper hy).not.mpr e)
  | next v x y hf =>
    by_cases e : u = v
    · subst v
      have hP := u.rollingPlane_native hh hf.prev hp
      have hQ := u.rollingPlane_native hh hf.next hq
      have mono := u.rollingPlane_inward_distances hh hf.next hf.prev.2.1.le hf.order hf.gap
        (hP.symm ▸ in_hull hp) (hQ.symm ▸ in_hull hq)
      intro s hs t ht hst
      simpa only [u.phasePlacement_move still hf.prev rfl,u.phasePlacement_move still hf.next rfl,
        u.inwardTrace_rollingPlane hh hf.prev hp,u.inwardTrace_rollingPlane hh hf.next hq] using
        mono (u.phaseAngle_decreasing hst)
    · exact stillPair ((u.phase_owner_of_upper hf.prev).not.mpr e) ((u.phase_owner_of_upper hf.next).not.mpr e)
  | cap =>
    have hs : ¬u.owns w.socket := by
      rintro ⟨y,hy,hEq⟩
      unfold Plan.socket at hEq
      split at hEq
      · rename_i hpos
        exact hu (u.of_hinge hpos hy (FaceId.upper.inj hEq).symm)
      · cases hEq
    exact stillPair hs hlid

/-- A complete one-fan phase with the specified stationary
assembly. The continuous path preserves all hinges and never
introduces a contact. The comparison angle decreases through the
sorted normals of the fan. -/
def fanPhase {valid : FaceId → Prop} {R : FaceId → FaceId → Prop} (still : FaceId → Space → Space)
    (hh : 0 < h) (hu : ¬u.leads)
    (hR : ∀ i j, R i j → w.parent i j)
    (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hstill : ∀ i, valid i → ¬u.owns i → ContinuousOn (still i) (c.source h i))
    (hs : ∀ i, valid i → ¬u.owns i → ∀ p ∈ c.source h i, u.StationaryPoint h (still i p))
    (hanchor : ∀ p ∈ c.source h (.bottom (normal u.anchor)), still (.bottom (normal u.anchor)) p = p)
    (h0 : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
      (fun i => u.phasePlacement still h 0 i.val)) :
    MotionBetween (fun i : Subtype valid => c.source h i.val) (admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val)) (fun i => u.phasePlacement still h 0 i.val)
      (fun i => u.phasePlacement still h 1 i.val) where
  position t i := u.phasePlacement still h t i.val
  continuous i := by
    by_cases hi : u.owns i.val
    · obtain ⟨y,hy,e⟩ := hi
      simp only [u.phasePlacement_move still hy e]
      have hf : Continuous (fun z : ℝ × Space => (u.phaseAngle z.1,z.2)) := by
        unfold phaseAngle
        fun_prop
      have hW : IsClosed (wall c.B c.A h (u.angle y)) := by
        have h := hclosed i.val i.property
        rwa [e] at h
      have hC := u.inwardTrace_continuous hh hy hW
      apply hC.comp hf.continuousOn
      intro t ht
      exact ⟨mem_univ _,show t.2 ∈ c.source h (.upper (u.angle y)) from e ▸ ht.2⟩
    · simp only [u.phasePlacement_still still hi]
      exact (hstill _ i.property hi).comp continuous_snd.continuousOn (fun _ h => h.2)
  allowed t ht := by
    constructor
    · intro i p hp q hq
      by_cases hi : u.owns i.val
      · obtain ⟨y,hy,e⟩ := hi
        simp only [u.phasePlacement_move still hy e]
        exact u.inwardTrace_rigid hh (show p ∈ c.source h (.upper (u.angle y)) from e ▸ hp)
          (show q ∈ c.source h (.upper (u.angle y)) from e ▸ hq)
      · simpa only [u.phasePlacement_still still hi] using h0.1 i p hp q hq
    · intro i j hr p hp
      obtain ⟨_,h⟩ := hR i.val j.val hr
      exact u.phaseHinge hh hu still hanchor h hp ht (h0.2 i j hr p hp)
  start _ _ _ := rfl
  finish _ _ _ := rfl
  contacts := by
    intro s hs' t ht hst i j p hp q hq he
    have hL : u.fan.L ≤ u.phaseAngle t := by
      rw [← u.phaseAngle_one]
      exact u.phaseAngle_decreasing ht.2
    have htime := u.phaseAngle_decreasing hst
    by_cases hi : u.owns i.val
    · obtain ⟨y,hy,e⟩ := hi
      simp only [u.phasePlacement_move still hy e] at he ⊢
      by_cases hj : u.owns j.val
      · obtain ⟨z,hz,f⟩ := hj
        simp only [u.phasePlacement_move still hz f] at he ⊢
        exact u.inwardTrace_pair_contacts hh hy hz (show p ∈ c.source h (.upper (u.angle y)) from e ▸ hp)
          (show q ∈ c.source h (.upper (u.angle z)) from f ▸ hq) hL htime he
      · simp only [u.phasePlacement_still still hj] at he ⊢
        exact u.inwardTrace_stationary_contacts hh hu hy hL htime
          (show p ∈ c.source h (.upper (u.angle y)) from e ▸ hp)
          (hs j.val j.property hj q hq) he
    · simp only [u.phasePlacement_still still hi] at he ⊢
      by_cases hj : u.owns j.val
      · obtain ⟨z,hz,f⟩ := hj
        simp only [u.phasePlacement_move still hz f] at he ⊢
        exact (u.inwardTrace_stationary_contacts hh hu hz hL htime
          (show q ∈ c.source h (.upper (u.angle z)) from f ▸ hq)
          (hs i.val i.property hi p hp) he.symm).symm
      · simp only [u.phasePlacement_still still hj] at he ⊢
        exact he

end Prismatoid.Wing
