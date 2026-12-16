import PrismatoidBloomOuter
import PrismatoidBloomRootRoll

/-!
Attach the completed outer petals to the rolling table and bring
the root face down. The only retained edge between the two
blocks at this stage is the base edge of the root.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native Bloom

variable {c : Chart} (w : Plan c) {h : ℝ}

def otherNormals (c : Chart) : Finset Point := by
  classical
  exact (c.t.image normal).erase (normal 0)

theorem mem_otherNormals {n : Point} :
    n ∈ otherNormals c ↔ n ≠ normal 0 ∧ ∃ x ∈ c.t, normal x = n := by
  classical
  simp only [otherNormals,Finset.mem_erase,Finset.mem_image]

def tableReady (i : FaceId) : Prop := i = .base ∨ ∃ n ∈ (otherNormals c), w.PetalMember n i

def rootReady (D : Finset (Wing w)) (i : FaceId) : Prop :=
  w.tableReady i ∨ i = .bottom (normal 0) ∨ ∃ v ∈ D, v.owns i

theorem tableReady_bottom (x : ℝ) (hx : x ∈ c.t) :
    w.tableReady (.bottom (normal x)) ↔ normal x ≠ normal 0 := by
  constructor
  · rintro (e | ⟨n,hn,h⟩)
    · cases e
    · exact (w.member_bottom_iff.mp h).trans_ne (mem_otherNormals.mp hn).1
  · intro h
    exact Or.inr ⟨_,mem_otherNormals.mpr ⟨h,x,hx,rfl⟩,.native⟩

theorem tableReady_upper (u : Wing w) {y : ℝ} (hy : u.fan.takes y) :
    w.tableReady (.upper (u.angle y)) ↔ normal u.anchor ≠ normal 0 := by
  constructor
  · rintro (e | ⟨n,hn,h⟩)
    · cases e
    · exact ((w.member_upper_iff u hy).mp h).trans_ne (mem_otherNormals.mp hn).1
  · intro h
    exact Or.inr ⟨_,mem_otherNormals.mpr ⟨h,u.anchor,u.anchor_mem,rfl⟩,.wing u y hy rfl⟩

theorem socket_mem_root : w.PetalMember (normal 0) w.socket := by
  unfold socket
  split
  · rename_i h
    obtain ⟨u,hu⟩ := w.leading_wing h
    have hA : normal u.anchor = normal 0 := congrArg normal (u.anchor_leading hu)
    have he : u.angle w.η = w.η := by simp [Wing.angle,hu.2]
    rw [← he]
    exact .wing u _ (u.leads_takes hu) hA
  · exact .native

theorem tableReady_socket : ¬w.tableReady w.socket := by
  intro h
  rcases h with e | ⟨n,hn,h⟩
  · exact (w.member_lateral w.socket_mem_root).1 e
  · exact (mem_otherNormals.mp hn).1 (w.member_unique h w.socket_mem_root)

theorem tableReady_lid : ¬w.tableReady .lid := by
  rintro (e | ⟨n,hn,h⟩)
  · cases e
  · exact (w.member_lateral h).2 rfl

theorem tableReady_cross {i j : FaceId} (hr : w.parent i j)
    (h : ¬(w.tableReady i ↔ w.tableReady j)) : i = .base ∧ j = .bottom (normal 0) := by
  obtain ⟨_,e⟩ := hr
  cases e with
  | bottom x hx =>
    refine ⟨rfl,?_⟩
    by_contra! hn
    have hj := (w.tableReady_bottom x hx).mpr (fun he => hn (congrArg FaceId.bottom he))
    exact h (iff_of_true (Or.inl rfl) hj)
  | start u y hy _ =>
    exact (h ((w.tableReady_bottom u.anchor u.anchor_mem).trans (w.tableReady_upper u hy).symm)).elim
  | next u x y hf =>
    exact (h ((w.tableReady_upper u hf.prev).trans (w.tableReady_upper u hf.next).symm)).elim
  | cap => exact (h (iff_of_false w.tableReady_socket w.tableReady_lid)).elim

theorem root_axis_base {a b : Point} (hh : 0 < h) (hb : Supports c.B 0 b)
    (_ha : Supports c.A 0 a) {p : Space}
    (hp : p ∈ c.source h .base ∩ c.source h (.bottom (normal 0))) :
    proj 0 (w.placeMap h .base p-b) = 0 := by
  have hz : p.2 = 0 := (layer_mem.mp hp.1).2
  have hs : p ∈ wall c.B c.A h 0 := c.source_bottom h c.base.list.start ▸ hp.2
  have he := wall_base hh hs hz
  rw [w.place_base,proj_sub,(hb.2 _ he.1).antisymm (he.2 _ hb.1),sub_self]

theorem root_ready_contact_axis {b : Point} (hh : 0 < h) (hb : Supports c.B 0 b)
    {i j : FaceId} (hi : w.tableReady i) (hj : w.PetalMember (normal 0) j)
    (hvi : c.valid i) (hvj : c.valid j) {p q : Space}
    (hp : p ∈ c.source h i) (hq : q ∈ c.source h j)
    (he : w.placeMap h i p = w.placeMap h j q) :
    proj 0 (w.placeMap h i p-b) = 0 := by
  have hB : w.placeMap h i p ∈ c.B := by
    rcases hi with rfl | ⟨n,hn,hm⟩
    · exact (layer_mem.mp hp).1
    · by_contra hn'
      obtain ⟨S,hS⟩ := w.valid_side hvi (w.member_lateral hm).1 (w.member_lateral hm).2
      obtain ⟨T,hT⟩ := w.valid_side hvj (w.member_lateral hj).1 (w.member_lateral hj).2
      have hP : w.placeMap h i p ∈ S h := by
        rw [← ((Tile.side i S hS).develop hh).2.2]
        exact mem_image_of_mem _ hp
      have hQ : w.placeMap h i p ∈ T h := by
        rw [he,← ((Tile.side j T hT).develop hh).2.2]
        exact mem_image_of_mem _ hq
      exact (mem_otherNormals.mp hn).1 (w.members_contact_same hh hm hj hS hT hP hQ hn')
  rw [he]
  exact w.member_over_base hh hb hvj hj hq (he ▸ hB)

def rootPlacement (h : ℝ) (b : Point) (D : Finset (Wing w)) (i : FaceId) (p : Space) : Space := by
  classical
  exact if w.rootReady D i then onPlane h (score c.B c.A 0) 0 b (w.placeMap h i p) else p

theorem root_roll_into_place {valid : FaceId → Prop} {R : FaceId → FaceId → Prop} {b a : Point}
    (hh : 0 < h) (hb : Supports c.B 0 b) (ha : Supports c.A 0 a) (D : Finset (Wing w))
    (hD : ∀ v ∈ D, normal v.anchor = normal 0)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hReady : admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val) (fun i => w.preparing h 0 b (otherNormals c) D i.val)) :
    FaceOpening (c := c) (Schedule.single (.bottom (normal 0))) h valid R
      (w.preparing h 0 b (otherNormals c) D) (w.rootPlacement h b D) := by
  classical
  let still := w.preparing h 0 b (otherNormals c) D
  have hInit (i : FaceId) (p : Space) (hp : p ∈ c.source h i) :
      w.rootRollPlace h 0 b w.tableReady still 0 i p = still i p := by
    by_cases hi : w.tableReady i
    · simp only [rootRollPlace,ite_eq_left hi,sub_zero,swing_one]
      have hn : ¬∃ v ∈ D, v.owns i := by
        rintro ⟨v,hv,y,hy,rfl⟩
        exact ((w.tableReady_upper v hy).mp hi) (hD v hv)
      simp only [still,preparing,ite_eq_right hn]
      rcases hi with rfl | ⟨n,hn,hm⟩
      · rw [w.settled_base,w.place_base]
        exact Prod.ext rfl (layer_mem.mp hp).2.symm
      · have he : ∃ n ∈ otherNormals c, w.PetalMember n i := ⟨n,hn,hm⟩
        simp only [settled,ite_eq_left he]
    · simp only [rootRollPlace,ite_eq_right hi]
  have hEnd (i : FaceId) (p : Space) (hp : p ∈ c.source h i) :
      w.rootRollPlace h 0 b w.tableReady still 1 i p = w.rootPlacement h b D i p := by
    by_cases hi : w.tableReady i
    · have hr : w.rootReady D i := Or.inl hi
      simp only [rootRollPlace,rootPlacement,ite_eq_left hi,ite_eq_left hr,
        sub_self,swing_zero]
    · have hs : ¬∃ n ∈ (otherNormals c), w.PetalMember n i := fun e => hi (Or.inr e)
      simp only [rootRollPlace,ite_eq_right hi]
      by_cases e : i = .bottom (normal 0)
      · subst i
        have hs' := w.preparing_anchor 0 b (otherNormals c) D
          (fun e => (mem_otherNormals.mp e).1 rfl) p (h := h)
        rw [show still _ p = p from hs']
        have hr : w.rootReady D (.bottom (normal 0)) := Or.inr (Or.inl rfl)
        simp only [rootPlacement,ite_eq_left hr]
        rw [w.place_bottom h c.base.list.start,native_inverse hh hb (c.source_bottom h c.base.list.start ▸ hp)]
      · by_cases hd : ∃ v ∈ D, v.owns i
        · have hr : w.rootReady D i := Or.inr (Or.inr hd)
          simp only [rootPlacement,ite_eq_left hr,still,preparing,ite_eq_left hd]
        · have he : ¬w.rootReady D i := fun h => h.elim hi (fun h => h.elim e hd)
          simp only [rootPlacement,ite_eq_right he,still,preparing,ite_eq_right hd,settled,ite_eq_right hs]
  have h0 := admissible_congr hReady (fun i p hp => (hInit i.val p hp).symm)
  have hStillStruct (i : FaceId) (hi : ¬w.tableReady i) (p : Space) :
      still i p = p ∨ ∃ v ∈ D, v.owns i ∧
        still i p = onPlane h (score c.B c.A 0) 0 b (w.placeMap h i p) := by
    by_cases he : ∃ v ∈ D, v.owns i
    · obtain ⟨v,hv,h⟩ := he
      have he : ∃ v ∈ D, v.owns i := ⟨v,hv,h⟩
      exact Or.inr ⟨v,hv,h,by simp only [still,preparing,ite_eq_left he]⟩
    · exact Or.inl (by simp only [still,preparing,ite_eq_right he,settled,
        ite_eq_right (fun e : ∃ n ∈ (otherNormals c), w.PetalMember n i => hi (Or.inr e))])
  have hFix i j (hr : R i j) (hi : w.tableReady i) (hj : ¬w.tableReady j) p
      (hp : p ∈ c.source h i ∩ c.source h j) : proj 0 (w.placeMap h i p-b) = 0 := by
    obtain ⟨rfl,rfl⟩ := w.tableReady_cross (hR _ _ hr) (fun e => hj (e.mp hi))
    exact w.root_axis_base hh hb ha hp
  let motion := w.rootRoll hh hb ha w.tableReady still hV
    (fun i hv _ => (w.preparing_continuous hh (otherNormals c) D (hV _ hv)).continuousOn)
    (fun i hv hi p hp => by
      rcases hStillStruct i hi p with e | ⟨v,hv',hd,e⟩
      · exact Or.inl (e.symm ▸ hin i hv hp)
      · rw [e]
        exact Or.inr (onPlane_equation hh))
    (fun i j hv hw hi hj p hp q hq he => by
      rcases hStillStruct j hj q with e | ⟨v,hv',hd,e⟩
      · rw [e] at he
        have hK := hin j hw hq
        have hp' : q ∈ c.source h (.bottom (normal 0)) := by
          rw [c.source_bottom h c.base.list.start]
          apply (support_wall_characterization hh ha hb hK).mp
          rw [← he]
          simpa only [score_eq hb ha,difference,proj_sub] using
            (onPlane_equation (g := score c.B c.A 0) hh (b := b) (p := w.placeMap h i p))
        have ha' := native_inverse hh hb (c.source_bottom h c.base.list.start ▸ hp')
        rw [← w.place_bottom h c.base.list.start] at ha'
        apply w.root_ready_contact_axis hh hb hi PetalMember.native (hV i hv) ⟨_,c.base.list.start,rfl⟩ hp hp'
        exact onPlane_injective hh _ _ _ (he.trans ha'.symm)
      · rw [e] at he
        have hM : w.PetalMember (normal 0) j := by
          obtain ⟨y,hy,rfl⟩ := hd
          exact .wing v y hy (hD v hv')
        exact w.root_ready_contact_axis hh hb hi hM (hV i hv) (hV j hw) hp hq
          (onPlane_injective hh _ _ _ he))
    (fun i j hr p hp => by
      obtain ⟨_,e⟩ := hR _ _ hr
      exact ((e.incidence hh).2.1 ⟨hp.2,hp.1⟩).symm)
    hFix
    (fun i j hr hi hj _ _ =>
      (hi (Or.inl (w.tableReady_cross (hR i j hr) (fun e => hi (e.mpr hj))).1)).elim)
    h0
  refine ⟨motion.retarget (fun i p hp => hInit i.val p hp) (fun i p hp => hEnd i.val p hp), ?_, ?_⟩
  case refine_2 =>
    intro i j hr p hp q hq
    by_cases e : j.val = .bottom (normal 0)
    · exact Schedule.moving_of_eq e
    have same : w.tableReady i.val ↔ w.tableReady j.val :=
      Classical.byContradiction fun ne => e (w.tableReady_cross (hR _ _ hr) ne).2
    apply Schedule.constant
    intro s hs t ht
    change square (w.rootRollPlace h 0 b w.tableReady still s i.val p -
      w.rootRollPlace h 0 b w.tableReady still s j.val q) =
      square (w.rootRollPlace h 0 b w.tableReady still t i.val p -
      w.rootRollPlace h 0 b w.tableReady still t j.val q)
    by_cases hi : w.tableReady i.val
    · simp only [rootRollPlace,ite_eq_left hi,ite_eq_left (same.mp hi)]
      rw [swing_rigid hh (t := 1-s) ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩,
        swing_rigid hh (t := 1-t) ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩]
    simp only [rootRollPlace,ite_eq_right hi,ite_eq_right (same.not.mp hi)]
  intro i j hr p hp q hq
  change MonotoneOn (fun t => square (w.rootRollPlace h 0 b w.tableReady still t i.val p -
    w.rootRollPlace h 0 b w.tableReady still t j.val q)) (Icc 0 1)
  by_cases hi : w.tableReady i.val
  · by_cases hj : w.tableReady j.val
    · intro s hs t ht _
      simp only [rootRollPlace,ite_eq_left hi,ite_eq_left hj]
      rw [swing_rigid hh (t := 1-s) ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩,
        swing_rigid hh (t := 1-t) ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩]
    · obtain ⟨hBase,hRoot⟩ := w.tableReady_cross (hR _ _ hr) (fun e => hj (e.mp hi))
      have wallPoint : q ∈ wall c.B c.A h 0 := by
        change q ∈ c.source h j.val at hq
        rw [hRoot,c.source_bottom h c.base.list.start] at hq
        exact hq
      have basePoint : p.1 ∈ c.B := by
        change p ∈ c.source h i.val at hp
        rw [hBase] at hp
        exact (layer_mem.mp hp).1
      have hStill : still j.val q = q := by
        rw [hRoot]
        exact w.preparing_anchor 0 b (otherNormals c) D
          (fun e => (mem_otherNormals.mp e).1 rfl) q
      simp only [rootRollPlace,ite_eq_left hi,ite_eq_right hj,hStill]
      rw [hBase,w.place_base,← native_inverse hh hb wallPoint]
      apply swing_inclined_distance_monotone hh
      apply mul_nonpos_of_nonpos_of_nonneg
      · rw [proj_sub]
        exact sub_nonpos.mpr (hb.2 _ basePoint)
      · rw [native_relative_projection hh hb wallPoint]
        exact mul_nonneg (div_nonneg (hull_nonnegative hh (in_hull wallPoint)) hh.le) (H_pos hh _).le
  · by_cases hj : w.tableReady j.val
    · exact (hi (Or.inl (w.tableReady_cross (hR _ _ hr) (fun e => hi (e.mpr hj))).1)).elim
    · intro s hs t ht _
      simp only [rootRollPlace,ite_eq_right hi,ite_eq_right hj,le_rfl]

def rootWings : Finset (Wing w) := by
  classical
  exact (w.finite_anchored (normal 0)).toFinset.filter (fun u => ¬u.leads)

theorem mem_rootWings (u : Wing w) :
    u ∈ w.rootWings ↔ normal u.anchor = normal 0 ∧ ¬u.leads := by
  classical
  rw [rootWings,Finset.mem_filter,Set.Finite.mem_toFinset]
  rfl

/-- Settle all outer petals and the backward fan, then roll onto
the root. The lid and the leading fan remain in their original
relative positions throughout this prefix of the opening. -/
theorem opening_to_root {valid : FaceId → Prop} {R : FaceId → FaceId → Prop} {b a : Point}
    (hb : Supports c.B 0 b) (ha : Supports c.A 0 a)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j) :
    ∃ W : Schedule (fun j => w.rootReady w.rootWings j ∧ j ≠ .base),
      ∀ {h : ℝ}, 0 < h → (∀ i, valid i → IsClosed (c.source h i)) →
      (∀ i, valid i → c.source h i ⊆ hull c.B c.A h) →
      FaceOpening (c := c) W h valid R (fun _ => id) (w.rootPlacement h b w.rootWings) := by
  classical
  have hS : normal 0 ∉ otherNormals c := fun e => (mem_otherNormals.mp e).1 rfl
  obtain ⟨W,outer⟩ := w.settling_petals (otherNormals c) hS (fun _ e => (mem_otherNormals.mp e).2)
    hV hR
  have hD (u) (hu : u ∈ w.rootWings) := (w.mem_rootWings u).mp hu
  obtain ⟨V,fans⟩ := w.preparing_all_fans hb (otherNormals c) w.rootWings hS hS
    (fun u hu => (hD u hu).2) (fun u hu => (hD u hu).1) hV hR
  let ready j := (∃ n ∈ otherNormals c, w.PetalMember n j) ∨ ∃ u ∈ w.rootWings, u.owns j
  have sep (j) : (∃ n ∈ otherNormals c, w.PetalMember n j) → ¬∃ u ∈ w.rootWings, u.owns j := by
    rintro ⟨n,hn,hj⟩ ⟨u,hu,y,hy,rfl⟩
    exact (mem_otherNormals.mp hn).1 (((w.member_upper_iff u hy).mp hj).symm.trans (hD u hu).1)
  have split (j) : w.rootReady w.rootWings j ∧ j ≠ .base ↔ ready j ∨ j = .bottom (normal 0) := by
    have nonbase : ready j → j ≠ .base := by
      rintro (⟨n,_,hj⟩|⟨u,_,y,_,rfl⟩)
      · exact (w.member_lateral hj).1
      simp
    unfold rootReady tableReady
    unfold ready at *
    grind
  have no (j) : ready j → j ≠ .bottom (normal 0) := by
    rintro (⟨n,hn,hj⟩|⟨u,_,y,_,rfl⟩) e
    · subst j
      exact (mem_otherNormals.mp hn).1 (w.member_bottom_iff.mp hj).symm
    cases e
  have union (j) : ready j ↔ (∃ n ∈ otherNormals c, w.PetalMember n j) ∨
    ∃ u ∈ w.rootWings, u.owns j := Iff.rfl
  refine ⟨(W.combine V union sep).combine (Schedule.single _) split no,?_⟩
  intro h hh hclosed hin
  obtain ⟨m,mono,time⟩ := outer hh hclosed hin
  obtain ⟨prep,monoPrep,tPrep⟩ := fans hh hclosed hin m.finish_admissible
  obtain ⟨roll,monoRoll,tRoll⟩ := w.root_roll_into_place hh hb ha w.rootWings (fun u hu => (hD u hu).1)
    hV hR hin prep.finish_admissible
  have closed (i : Subtype valid) : IsClosed (c.source h i.val) := hclosed _ i.property
  exact ⟨_,MotionBetween.monotoneHinges_concatenate
    (MotionBetween.monotoneHinges_concatenate mono monoPrep closed) monoRoll closed,
    MotionBetween.timed_join (MotionBetween.timed_join time tPrep closed union sep) tRoll closed split no⟩

end Prismatoid.Plan
