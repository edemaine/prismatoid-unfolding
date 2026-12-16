import PrismatoidBloomPetalPhase

/-!
Ordering the ordinary petals. In each step the base and the remaining
solid stay at their original positions. The only stationary pieces
away from the solid are the completed petals on the table and, while
working on one petal, its already flattened fan.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events FanChain Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w)

theorem anchor_leading (h : u.leads) : u.anchor = 0 := by
  simp [anchor,h.2,h.1.1]

theorem same_side_same_anchor {v : Wing w} (hs : u.revSide = v.revSide)
    (hn : normal u.anchor = normal v.anchor) : u = v := by
  have hA : u.anchor = v.anchor := by
    rcases Plan.bottom_labels u.anchor_mem v.anchor_mem hn with eq | ⟨eq,eq'⟩ | ⟨eq,eq'⟩
    · exact eq
    · cases h : u.revSide
      · have hv : v.revSide = false := hs.symm.trans h
        have R := v.o.stop
        have L := v.o.gap.order
        simp only [anchor,hv,Bool.false_eq_true,ite_false] at eq'
        linarith
      · have hL := u.o.start
        have hR := u.o.gap.order
        simp only [anchor,h,ite_true] at eq
        linarith
    · cases h : u.revSide
      · have R := u.o.stop
        have L := u.o.gap.order
        simp only [anchor,h,Bool.false_eq_true,ite_false] at eq
        linarith
      · have hv : v.revSide = true := hs.symm.trans h
        have hL := v.o.start
        have hR := v.o.gap.order
        simp only [anchor,hv,ite_true] at eq'
        linarith
  have ho : u.o = v.o := by
    cases h : u.revSide
    · have hv : v.revSide = false := hs.symm.trans h
      have e : u.o.L = v.o.L := by
        simpa only [anchor,h,hv,Bool.false_eq_true,ite_false] using hA
      let t := (u.o.L+min u.o.R v.o.R)/2
      have ht : u.o.L < min u.o.R v.o.R := lt_min u.o.gap.order (e.symm ▸ v.o.gap.order)
      apply u.o.unique v.o (x := t)
      · exact ⟨by unfold t; linarith,by unfold t; linarith [min_le_left u.o.R v.o.R]⟩
      · exact ⟨by unfold t; linarith,by unfold t; linarith [min_le_right u.o.R v.o.R]⟩
    · have hv : v.revSide = true := hs.symm.trans h
      have e : u.o.R = v.o.R := by simpa only [anchor,h,hv,ite_true] using hA
      let t := (max u.o.L v.o.L+u.o.R)/2
      have ht : max u.o.L v.o.L < u.o.R := max_lt u.o.gap.order (e.symm ▸ v.o.gap.order)
      apply u.o.unique v.o (x := t)
      · exact ⟨by unfold t; linarith [le_max_left u.o.L v.o.L],by unfold t; linarith⟩
      · exact ⟨by unfold t; linarith [le_max_right u.o.L v.o.L],by unfold t; linarith⟩
  cases u
  cases v
  cases ho
  cases hs
  rfl

end Prismatoid.Wing

namespace Prismatoid.Plan

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native Bloom

variable {c : Chart} (w : Plan c) {h x : ℝ}

theorem finite_anchored (n : Point) : Set.Finite {u : Wing w | normal u.anchor = n} := by
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun u : {u : Wing w | normal u.anchor = n} => u.val.revSide)
  intro u v e
  exact Subtype.ext (u.val.same_side_same_anchor e (u.property.trans v.property.symm))

theorem member_unique {n m : Point} {i : FaceId} (hn : w.PetalMember n i)
    (hm : w.PetalMember m i) : n = m := by
  cases hn with
  | native => exact (w.member_bottom_iff.mp hm)
  | wing u y hy he => exact he.symm.trans (w.member_upper_iff u hy |>.mp hm)

theorem socket_not_other {n : Point} (hn : n ≠ normal 0) : ¬w.PetalMember n w.socket := by
  intro h
  unfold socket at h
  split at h
  · rename_i hpos
    generalize e : FaceId.upper w.η = i at h
    cases h with
    | native => cases e
    | wing u y hy he =>
      have hL := u.anchor_leading (u.of_hinge hpos hy (FaceId.upper.inj e).symm)
      rw [hL] at he
      exact hn he.symm
  · exact hn (w.member_bottom_iff.mp h).symm

def settled (h : ℝ) (S : Finset Point) (i : FaceId) (p : Space) : Space := by
  classical
  exact if ∃ n ∈ S, w.PetalMember n i then lift 0 (w.placeMap h i p) else p

def preparing (h x : ℝ) (b : Point) (S : Finset Point) (D : Finset (Wing w)) (i : FaceId)
    (p : Space) : Space := by
  classical
  exact if ∃ u ∈ D, u.owns i then
    onPlane h (score c.B c.A x) x b (w.placeMap h i p) else w.settled h S i p

abbrev FaceMotion (h : ℝ) (valid : FaceId → Prop) (R : FaceId → FaceId → Prop)
    (a b : FaceId → Space → Space) :=
  MotionBetween (fun i : Subtype valid => c.source h i.val) (admissible
    (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val))
    (fun i => a i.val) (fun i => b i.val)

abbrev FaceOpening (h : ℝ) (valid : FaceId → Prop) (R : FaceId → FaceId → Prop)
    (a b : FaceId → Space → Space) : Prop :=
  ∃ m : FaceMotion (c := c) h valid R a b,
    m.MonotoneHinges (fun i j => R i.val j.val) (fun p q => square (p-q))

theorem settled_base (S : Finset Point) (p : Space) : w.settled h S .base p = p := by
  classical
  unfold settled
  rw [ite_eq_right]
  exact fun ⟨n,_,h⟩ => (w.member_lateral h).1 rfl

theorem preparing_base (x : ℝ) (b : Point) (S : Finset Point) (D : Finset (Wing w)) (p : Space) :
    w.preparing h x b S D .base p = p := by
  classical
  unfold preparing
  rw [ite_eq_right,w.settled_base]
  rintro ⟨u,_,z,_,e⟩
  cases e

theorem preparing_anchor (x : ℝ) (b : Point) (S : Finset Point) (D : Finset (Wing w))
    (hn : normal x ∉ S) (p : Space) :
    w.preparing h x b S D (.bottom (normal x)) p = p := by
  classical
  unfold preparing settled
  have h₁ : ¬∃ u ∈ D, u.owns (.bottom (normal x)) := by
    rintro ⟨u,_,z,_,e⟩
    cases e
  have h₂ : ¬∃ n ∈ S, w.PetalMember n (.bottom (normal x)) := by
    rintro ⟨n,hn',h⟩
    exact hn ((w.member_bottom_iff.mp h).symm ▸ hn')
  rw [ite_eq_right h₁,ite_eq_right h₂]

theorem prepared_fan (u : Wing w) {i : FaceId} {y : ℝ} {b : Point}
    (hy : u.fan.takes y) (hi : i = .upper (u.angle y)) (he : normal u.anchor = normal x)
    (hb : Supports c.B x b) (p : Space) :
    u.swingInward h u.fan.L y p = onPlane h (score c.B c.A x) x b (w.placeMap h i p) := by
  rw [hi,u.swingInward_at_anchor hy,same_normal_score c.B c.A he,onPlane_same_normal h _ he]
  have hB := Wing.Supports.change_normal u.base_vertex he
  exact onPlane_change_pivot h _ _ _ _ _ ((hb.2 _ hB.1).antisymm (hB.2 _ hb.1))

theorem preparing_continuous (hh : 0 < h) {b : Point} (S : Finset Point) (D : Finset (Wing w))
    (hi : c.valid i) : Continuous (w.preparing h x b S D i) := by
  classical
  change Continuous (fun p => if ∃ u ∈ D, u.owns i then
    onPlane h (score c.B c.A x) x b (w.placeMap h i p) else w.settled h S i p)
  by_cases hd : ∃ u ∈ D, u.owns i
  · simp only [ite_eq_left hd]
    exact ((onPlane_affine _ _ _ _).comp (w.develops hh hi).1).continuous_space
  · by_cases hs : ∃ n ∈ S, w.PetalMember n i
    · simp only [settled,ite_eq_right hd,ite_eq_left hs]
      exact ((lift_aff 0).comp (w.develops hh hi).1).continuous_space
    · simp only [settled,ite_eq_right hd,ite_eq_right hs]
      exact continuous_id

theorem preparing_empty (h x : ℝ) (b : Point) (S : Finset Point) :
    w.preparing h x b S ∅ = w.settled h S := by
  classical
  funext i p
  simp [preparing]

theorem preparing_stationary {u : Wing w} {b : Point} (hh : 0 < h) (hb : Supports c.B x b)
    (S : Finset Point) (D : Finset (Wing w)) (hS : normal 0 ∉ S)
    (hNo : ∀ v ∈ D, ¬v.leads) (hD : ∀ v ∈ D, normal v.anchor = normal x)
    (hU : normal u.anchor = normal x) (hu : u ∉ D) (hi : ¬u.owns i) (hvalid : c.valid i)
    {p : Space} (hp : p ∈ c.source h i) (hK : p ∈ hull c.B c.A h) :
    u.StationaryPoint h (w.preparing h x b S D i p) := by
  classical
  by_cases hd : ∃ v ∈ D, v.owns i
  · obtain ⟨v,hv,⟨y,hy,e⟩⟩ := hd
    have hneq : u ≠ v := fun e => hu (e.symm ▸ hv)
    have hnear : normal u.anchor = normal v.anchor := hU.trans (hD v hv).symm
    have hs : u.revSide ≠ v.revSide := fun e => hneq (u.same_side_same_anchor e hnear)
    have hnv : ¬v.leads := hNo v hv
    have e' := w.prepared_fan v hy e (hD v hv) hb (h := h) p
    rw [preparing,ite_eq_left ⟨v,hv,y,hy,e⟩,← e']
    exact Or.inr (Or.inr ⟨v,y,p,hnv,hs,hnear,hy,show p ∈ c.source h (.upper (v.angle y)) from e ▸ hp,rfl⟩)
  · rw [preparing,ite_eq_right hd]
    by_cases e : ∃ n ∈ S, w.PetalMember n i
    · rw [settled,ite_eq_left e]
      apply Or.inr
      apply Or.inl
      refine ⟨_,?_,rfl⟩
      obtain ⟨n,hn,hmem⟩ := e
      cases hmem with
      | native =>
        obtain ⟨y,hy,he⟩ := hvalid
        have hF := (Tile.side (w := w) (.bottom (normal y)) _ (Side.home y hy)).develop hh
        exact Or.inr (Or.inl ⟨y,hy,by
          rw [← hF.2.2,he]
          exact mem_image_of_mem _ hp⟩)
      | wing v y hy he =>
        have hnv : ¬v.leads := fun h => hS (he.symm.trans (congrArg normal (v.anchor_leading h)) ▸ hn)
        have hneq : u ≠ v := fun e => hi ((u.phase_owner_of_upper hy).mpr e)
        refine Or.inr (Or.inr ⟨v,y,hneq,fun h => hnv h.1,hy,?_⟩)
        rw [← v.world_image hh hy,← w.place_upper h v hy]
        exact mem_image_of_mem _ hp
    · rw [settled,ite_eq_right e]
      exact Or.inl hK

theorem preparing_one_fan {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    [DecidableEq (Wing w)]
    {u : Wing w} {b : Point} (hh : 0 < h) (hb : Supports c.B x b)
    (S : Finset Point) (D : Finset (Wing w)) (hS : normal 0 ∉ S) (hNotDone : normal x ∉ S)
    (hNo : ∀ v ∈ D, ¬v.leads) (hD : ∀ v ∈ D, normal v.anchor = normal x)
    (hU : normal u.anchor = normal x) (hu : u ∉ D) (hnl : ¬u.leads)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hReady : admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val) (fun i => w.preparing h x b S D i.val)) :
    FaceOpening (c := c) h valid R (w.preparing h x b S D) (w.preparing h x b S (insert u D)) := by
  classical
  let old := w.preparing h x b S D
  have hInit (i : FaceId) (p : Space) : u.phasePlacement old h 0 i p = old i p := by
    by_cases hi : u.owns i
    · obtain ⟨y,hy,rfl⟩ := hi
      have hD' : ¬∃ v ∈ D, v.owns (.upper (u.angle y)) := by
        rintro ⟨v,hv,hOwn⟩
        exact hu ((v.phase_owner_of_upper hy).mp hOwn ▸ hv)
      have hS' : ¬∃ n ∈ S, w.PetalMember n (.upper (u.angle y)) := by
        rintro ⟨n,hn,h⟩
        exact hNotDone (w.member_unique h (.wing u y hy hU) ▸ hn)
      rw [u.phasePlacement_initial old ⟨y,hy,rfl⟩]
      simp only [old,preparing,settled,ite_eq_right hD',ite_eq_right hS']
    · exact u.phasePlacement_still old hi 0 p
  have hEnd (i : FaceId) (p : Space) :
      u.phasePlacement old h 1 i p = w.preparing h x b S (insert u D) i p := by
    by_cases hi : u.owns i
    · obtain ⟨y,hy,e⟩ := hi
      rw [u.phasePlacement_final old hy e,preparing,ite_eq_left ⟨u,Finset.mem_insert_self _ _,y,hy,e⟩]
      rw [e,← u.swingInward_at_anchor (p := p) hy,← e]
      exact w.prepared_fan u hy e hU hb p
    · have hstep : (∃ v ∈ insert u D, v.owns i) ↔ ∃ v ∈ D, v.owns i := by
        constructor
        · rintro ⟨v,hv,h⟩
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact (hi h).elim
          · exact ⟨v,hv,h⟩
        · rintro ⟨v,hv,h⟩
          exact ⟨v,Finset.mem_insert_of_mem hv,h⟩
      rw [u.phasePlacement_still old hi]
      unfold old preparing
      simp only [hstep]
  have h0 : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
      (fun i => u.phasePlacement old h 0 i.val) :=
    admissible_congr hReady (fun i _ _ => (hInit i.val _).symm)
  have hAnchor : ∀ p ∈ c.source h (.bottom (normal u.anchor)), old (.bottom (normal u.anchor)) p = p :=
    fun p _ => by rw [hU]; exact w.preparing_anchor x b S D hNotDone p
  let m := u.fanPhase old hh hnl hR hclosed
    (fun i hi _ => (w.preparing_continuous hh S D (hV i hi)).continuousOn)
    (fun i hi h' p hp => w.preparing_stationary hh hb S D hS hNo hD hU hu h' (hV i hi) hp (hin i hi hp))
    hAnchor h0
  refine ⟨m.retarget (fun i p _ => hInit i.val p) (fun i p _ => hEnd i.val p),?_⟩
  intro i j hr p hp q hq
  obtain ⟨_,edge⟩ := hR _ _ hr
  exact u.phaseHinge_monotone hh hnl old hAnchor edge hp hq

theorem preparing_all_fans {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    {b : Point} (hh : 0 < h) (hb : Supports c.B x b) (S : Finset Point) (D : Finset (Wing w))
    (hS : normal 0 ∉ S) (hn : normal x ∉ S) (hNo : ∀ v ∈ D, ¬v.leads)
    (hD : ∀ v ∈ D, normal v.anchor = normal x) (hV : ∀ i, valid i → c.valid i)
    (hR : ∀ i j, R i j → w.parent i j) (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hReady : admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val) (fun i => w.settled h S i.val)) :
    FaceOpening (c := c) h valid R (w.settled h S) (w.preparing h x b S D) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have cont (i : Subtype valid) : ContinuousOn (w.settled h S i.val) (c.source h i.val) := by
      rw [← w.preparing_empty h x b S]
      exact (w.preparing_continuous hh (b := b) (x := x) S ∅ (hV _ i.property)).continuousOn
    let m := MotionBetween.constant hReady cont
    exact ⟨m.retarget (fun _ _ _ => rfl) (fun _ _ _ => by simp [preparing]),
      fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  | insert u D hu ih =>
    have hD' (v) (hv : v ∈ D) : normal v.anchor = normal x := hD v (Finset.mem_insert_of_mem hv)
    have hNo' (v) (hv : v ∈ D) : ¬v.leads := hNo v (Finset.mem_insert_of_mem hv)
    obtain ⟨m,mono⟩ := ih hNo' hD'
    obtain ⟨m',mono'⟩ := w.preparing_one_fan hh hb S D hS hn hNo' hD' (hD u (Finset.mem_insert_self _ _))
      hu (hNo u (Finset.mem_insert_self _ _)) hV hR hclosed hin m.finish_admissible
    exact ⟨_,MotionBetween.monotoneHinges_concatenate mono mono' (fun i => hclosed _ i.property)⟩

theorem settling_petal {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    {b : Point} (hh : 0 < h) (hb : Supports c.B x b) (hx : x ∈ c.t) (S : Finset Point)
    (hS : normal 0 ∉ S) (hn : normal x ∉ S) (hN : normal x ≠ normal 0)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hReady : admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val) (fun i => w.settled h S i.val)) :
    FaceOpening (c := c) h valid R (w.settled h S) (w.settled h (insert (normal x) S)) := by
  classical
  let D := (w.finite_anchored (normal x)).toFinset
  have hD (u : Wing w) : u ∈ D ↔ normal u.anchor = normal x :=
    (w.finite_anchored (normal x)).mem_toFinset
  have hNo (u) (hu : u ∈ D) : ¬u.leads :=
    fun e => hN (((hD u).mp hu).symm.trans (congrArg normal (u.anchor_leading e)))
  obtain ⟨m,mono⟩ := w.preparing_all_fans hh hb S D hS hn hNo (fun u e => (hD u).mp e) hV hR hclosed hin hReady
  have hInit (i : FaceId) (p : Space) (hp : p ∈ c.source h i) :
      w.placePetalPhase h x b (w.settled h S) 0 i p = w.preparing h x b S D i p := by
    by_cases hi : w.PetalMember (normal x) i
    · simp only [placePetalPhase,ite_eq_left hi,swing_zero]
      cases hi with
      | native =>
        have hD' : ¬∃ u ∈ D, u.owns (.bottom (normal x)) := by
          rintro ⟨u,_,y,_,e⟩
          cases e
        simp only [preparing,ite_eq_right hD']
        have he : w.settled h S (.bottom (normal x)) p = p := by
          rw [← w.preparing_empty h x b S]
          exact w.preparing_anchor x b S ∅ hn p
        rw [he]
        rw [w.place_bottom h hx]
        exact native_inverse hh hb (c.source_bottom h hx ▸ hp)
      | wing u y hy he =>
        have hw : ∃ v ∈ D, v.owns (.upper (u.angle y)) :=
          ⟨u,(hD u).mpr he,y,hy,rfl⟩
        simp only [preparing,ite_eq_left hw]
    · have hD' : ¬∃ u ∈ D, u.owns i := by
        rintro ⟨u,hu,y,hy,rfl⟩
        exact hi (.wing u y hy ((hD u).mp hu))
      simp only [placePetalPhase,preparing,ite_eq_right hi,ite_eq_right hD']
  have hEnd (i : FaceId) (p : Space) :
      w.placePetalPhase h x b (w.settled h S) 1 i p = w.settled h (insert (normal x) S) i p := by
    by_cases hi : w.PetalMember (normal x) i
    · have he : ∃ n ∈ insert (normal x) S, w.PetalMember n i :=
        ⟨_,Finset.mem_insert_self _ _,hi⟩
      simp only [placePetalPhase,settled,ite_eq_left hi,swing_one,ite_eq_left he]
    · have hE : (∃ n ∈ insert (normal x) S, w.PetalMember n i) ↔ ∃ n ∈ S, w.PetalMember n i := by
        constructor
        · rintro ⟨n,hn,h⟩
          rcases Finset.mem_insert.mp hn with e | e
          · exact (hi (e ▸ h)).elim
          · exact ⟨n,e,h⟩
        · rintro ⟨n,hn,h⟩
          exact ⟨n,Finset.mem_insert_of_mem hn,h⟩
      simp only [placePetalPhase,settled,ite_eq_right hi,hE]
  have had := admissible_congr m.finish_admissible (fun i p hp => (hInit i.val p hp).symm)
  let m' := w.petalPhase hh hb (w.settled h S) hV hR (w.socket_not_other hN)
    (fun p _ => w.settled_base S p)
    (fun i hv _ => by
      rw [← w.preparing_empty h x b S]
      exact (w.preparing_continuous hh (x := x) (b := b) S ∅ (hV i hv)).continuousOn)
    (fun i hv hi p hp => by
      unfold settled
      split
      · rename_i e
        obtain ⟨n,_,h⟩ := e
        exact Or.inr ⟨n,p,h,hp,rfl⟩
      · exact Or.inl (hin i hv hp)) had
  let m'' := m'.retarget (fun i p hp => hInit i.val p hp) (fun i p _ => hEnd i.val p)
  have mono' : m''.MonotoneHinges (fun i j => R i.val j.val) (fun p q => square (p-q)) := by
    intro i j hr p hp q hq
    obtain ⟨_,edge⟩ := hR _ _ hr
    exact w.petalPhase_distance_monotone hh hx hb (w.settled h S) edge (w.socket_not_other hN)
      (fun p _ => w.settled_base S p) hp hq
  exact ⟨_,MotionBetween.monotoneHinges_concatenate mono mono' (fun i => hclosed _ i.property)⟩

theorem settling_petals {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hh : 0 < h) (S : Finset Point) (hS : normal 0 ∉ S)
    (hNormal : ∀ n ∈ S, ∃ x ∈ c.t, normal x = n)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h) :
    FaceOpening (c := c) h valid R (fun _ => id) (w.settled h S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let m : FaceMotion (c := c) h valid R (fun _ => id) (fun _ => id) :=
      MotionBetween.constant ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
        (fun _ => continuous_id.continuousOn)
    exact ⟨m.retarget (fun _ _ _ => rfl) (fun _ _ _ => by simp [settled]),
      fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  | insert n S hn ih =>
    have hS' : normal 0 ∉ S := fun e => hS (Finset.mem_insert_of_mem e)
    obtain ⟨m,mono⟩ := ih hS' (fun n e => hNormal n (Finset.mem_insert_of_mem e))
    obtain ⟨x,hx,rfl⟩ := hNormal n (Finset.mem_insert_self _ _)
    obtain ⟨b,hb⟩ := c.base_pt x
    have hN : normal x ≠ normal 0 := fun e => hS (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨m',mono'⟩ := w.settling_petal hh hb hx S hS' hn hN hV hR hclosed hin m.finish_admissible
    exact ⟨_,MotionBetween.monotoneHinges_concatenate mono mono' (fun i => hclosed _ i.property)⟩

end Prismatoid.Plan
