import PrismatoidBloomRoot
import PrismatoidBloomLid

/-!
The rolling table travels along the leading fan. The completed
block changes at each triangle, with the lid added at the first
one. Every crossing hinge is the incoming rib of the next triangle.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w) {h l y : ℝ}

def forwardReady (x : ℝ) (Lid : Prop) (i : FaceId) : Prop :=
  (i = .lid → Lid) ∧ ¬∃ z, u.fan.takes z ∧ x < z ∧ i = .upper (u.angle z)

theorem forwardReady_upper (x : ℝ) (Lid : Prop) {v : Wing w} {z : ℝ} (hz : v.fan.takes z) :
    u.forwardReady x Lid (.upper (v.angle z)) ↔ (u = v → z ≤ x) := by
  constructor
  · intro h e
    subst v
    exact le_of_not_gt (fun he => h.2 ⟨z,hz,he,rfl⟩)
  · refine fun he => ⟨by simp,?_⟩
    rintro ⟨q,hq,hlt,hEq⟩
    obtain ⟨e,rfl⟩ := w.upper_labels hq hz (FaceId.upper.inj hEq).symm
    exact hlt.not_ge (he e)

theorem forwardReady_socket (hu : u.leads) (x : ℝ) (Lid : Prop) :
    u.forwardReady x Lid w.socket ↔ w.η ≤ x := by
  rw [Plan.socket,ite_eq_left hu.1.2,← show u.angle w.η = w.η from congrFun (u.leading_frame hu).2 w.η,
    u.forwardReady_upper x Lid (u.leads_takes hu)]
  simp [(u.leading_frame hu).2]

def forwardPlace (h x : ℝ) (Lid : Prop) (i : FaceId) (p : Space) : Space := by
  classical
  exact if u.forwardReady x Lid i then u.rollingPlane h x (w.placeMap h i p) else p

theorem forward_cut (hh : 0 < h) (hu : u.leads) (hy : u.fan.takes y)
    (hl : u.fan.L ≤ l) (hly : l < y)
    (hgap : ∀ i ∈ u.fan.s, i < y → i ≤ l) (Lid : Prop)
    (hLid : Lid ↔ w.η ≤ l) {i j : FaceId} (hij : w.parent i j)
    (hcut : ¬(u.forwardReady l Lid i ↔ u.forwardReady l Lid j)) :
    j = .upper (u.angle y) ∧ (c.source h i ∩ c.source h j ⊆ u.incomingRib h y) ∧
      ∃ z, u.fan.L ≤ z ∧ z ≤ l ∧ (∀ k ∈ u.fan.s, k < y → k ≤ z) ∧
        ∀ p ∈ c.source h i, u.rollingPlane h z (w.placeMap h i p) = p := by
  have hbottom (n : Point) : u.forwardReady l Lid (.bottom n) := by
    simp [forwardReady]
  obtain ⟨_,he⟩ := hij
  cases he with
  | bottom x hx =>
    exact (hcut (iff_of_true (by simp [forwardReady]) (hbottom _))).elim
  | start v z hz hf =>
    have hm := u.forwardReady_upper l Lid hz
    have hn : ¬u.forwardReady l Lid (.upper (v.angle z)) := fun e => hcut
      (iff_of_true (hbottom _) e)
    have huv : u = v := by
      by_contra h
      exact hn (hm.mpr fun e => (h e).elim)
    subst v
    have hzl : l < z := lt_of_not_ge (fun hz' => hn (hm.mpr fun _ => hz'))
    have ez : z = y := (le_of_not_gt fun e => hly.not_ge ((hf _ hy.1 e).trans hl)).antisymm
      (le_of_not_gt fun e => hzl.not_ge (hgap _ hz.1 e))
    subst z
    refine ⟨rfl,?_,u.fan.L,le_rfl,hl,hf,fun p hp => u.rollingPlane_anchor_native hh hp⟩
    rw [c.source_bottom h u.anchor_mem,← u.at_left,inter_comm]
    change wall c.B c.A h (u.angle y) ∩ wall c.B c.A h (u.angle u.fan.L) ⊆ _
    rw [u.common_wall hh hz le_rfl hz.2.1 hf]
    exact Subset.rfl
  | next v z t hf =>
    have hz := u.forwardReady_upper l Lid hf.prev
    have ht := u.forwardReady_upper l Lid hf.next
    have huv : u = v := by
      by_contra h
      exact hcut (hz.trans (iff_of_true (fun e => (h e).elim) (fun e => (h e).elim)) |>.trans ht.symm)
    subst v
    have hzt : z ≤ l ∧ l < t := by
      by_contra hn
      apply hcut
      rw [hz,ht]
      have h' : z ≤ l ↔ t ≤ l := ⟨fun e => le_of_not_gt (fun f => hn ⟨e,f⟩),
        fun e => hf.order.le.trans e⟩
      exact ⟨fun e _ => h'.mp (e rfl),fun e _ => h'.mpr (e rfl)⟩
    have et : t = y := (le_of_not_gt fun e => hly.not_ge ((hf.gap _ hy.1 e).trans hzt.1)).antisymm
      (le_of_not_gt fun e => hzt.2.not_ge (hgap _ hf.next.1 e))
    subst t
    refine ⟨rfl,?_,z,hf.prev.2.1.le,hzt.1,hf.gap,fun p hp => u.rollingPlane_native hh hf.prev hp⟩
    rw [inter_comm]
    change wall c.B c.A h (u.angle y) ∩ wall c.B c.A h (u.angle z) ⊆ _
    rw [u.common_wall hh hy hf.prev.2.1.le hf.order hf.gap]
    exact Subset.rfl
  | cap =>
    exact (hcut ((u.forwardReady_socket hu l Lid).trans
      (hLid.symm.trans (by simp [forwardReady])))).elim

theorem forward_step {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hh : 0 < h) (hu : u.leads) (hy : u.fan.takes y) (hl : u.fan.L ≤ l) (hly : l < y)
    (hgap : ∀ i ∈ u.fan.s, i < y → i ≤ l) (Lid : Prop) (hLid : Lid ↔ w.η ≤ l)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h) :
    Plan.FaceOpening (c := c) (Schedule.single (.upper (u.angle y))) h valid R
      (u.forwardPlace h l Lid) (u.forwardPlace h y Lid) := by
  classical
  have hn := fun e => hly.not_ge ((u.forwardReady_upper l Lid hy).mp e rfl)
  let motion := u.travelRoll (u.forwardReady l Lid) hh hy hl hly hgap hV hR hin hn
    (fun _ _ e x => by
      obtain ⟨h,hr,_⟩ := u.forward_cut hh hu hy hl hly hgap Lid hLid e x
      exact ⟨Or.inr h,hr⟩)
  refine ⟨motion.retarget ?_ ?_,?_,?_⟩
  · intro i p _
    simp [rollPlacement,rollAngle,forwardPlace]
  · intro i p hp
    simp only [rollPlacement,rollAngle,one_mul,add_sub_cancel,forwardPlace]
    by_cases hi : u.forwardReady l Lid i.val
    · have he : u.forwardReady y Lid i.val :=
        ⟨hi.1,fun ⟨q,hq,hlt,e⟩ => hi.2 ⟨q,hq,hly.trans hlt,e⟩⟩
      simp only [ite_eq_left hi,ite_eq_left he]
    · by_cases hj : u.forwardReady y Lid i.val
      · have he : ∃ q, u.fan.takes q ∧ l < q ∧ i.val = .upper (u.angle q) := by
          by_contra he
          exact hi ⟨hj.1,he⟩
        obtain ⟨q,hq,hql,he⟩ := he
        have eq : q = y := (le_of_not_gt (fun e => hj.2 ⟨q,hq,e,he⟩)).antisymm
          (le_of_not_gt fun e => hql.not_ge (hgap _ hq.1 e))
        subst q
        simp only [ite_eq_right hi,ite_eq_left hj]
        rw [he]
        have hp' : p ∈ c.source h (.upper (u.angle y)) := he ▸ (show p ∈ c.source h i.val from hp)
        exact (u.rollingPlane_native hh hy hp').symm
      · simp only [ite_eq_right hi,ite_eq_right hj]
  · intro i j hr p hp q hq
    change MonotoneOn (fun t => square (u.rollPlacement h l y t (u.forwardReady l Lid) i.val p-
      u.rollPlacement h l y t (u.forwardReady l Lid) j.val q)) (Icc 0 1)
    have same (s t : ℝ) (hst : s ≤ t) : rollAngle l y s ≤ rollAngle l y t := by
      unfold rollAngle
      linarith only [mul_le_mul_of_nonneg_right hst (sub_nonneg.mpr hly.le)]
    by_cases hi : u.forwardReady l Lid i.val
    · by_cases hj : u.forwardReady l Lid j.val
      · intro s hs t ht hst
        simp only [rollPlacement,ite_eq_left hi,ite_eq_left hj,u.rollingPlane_rigid hh,le_rfl]
      · obtain ⟨rfl',_,z,hz,hzl,hgap',fixed⟩ :=
          u.forward_cut hh hu hy hl hly hgap Lid hLid (hR _ _ hr) (fun e => hj (e.mp hi))
        have hp' : u.rollingPlane h z (w.placeMap h i.val p) ∈ hull c.B c.A h := by
          rw [fixed p hp]
          exact hin _ i.property hp
        have hq' : u.rollingPlane h y (w.placeMap h j.val q) = q := by
          rw [rfl']
          apply u.rollingPlane_native hh hy
          change q ∈ c.source h (.upper (u.angle y))
          rwa [← rfl']
        have mono := (u.rollingPlane_hinge_distances hh hy hz (hzl.trans_lt hly) hgap'
          hp' (hq'.symm ▸ hin _ j.property hq)).1
        intro s hs t ht hst
        have ms := rollAngle_mem hly hs
        have mt := rollAngle_mem hly ht
        simpa only [rollPlacement,ite_eq_left hi,ite_eq_right hj,hq'] using
          mono ⟨hzl.trans ms.1,ms.2⟩ ⟨hzl.trans mt.1,mt.2⟩ (same s t hst)
    · by_cases hj : u.forwardReady l Lid j.val
      · obtain ⟨he,_,_⟩ :=
          u.forward_cut hh hu hy hl hly hgap Lid hLid (hR _ _ hr) (fun e => hi (e.mpr hj))
        exact (hn (he ▸ hj)).elim
      · intro s hs t ht hst
        simp only [rollPlacement,ite_eq_right hi,ite_eq_right hj,le_rfl]

  · intro i j hr p hp q hq
    by_cases e : j.val = .upper (u.angle y)
    · exact Schedule.moving_of_eq e
    have same : u.forwardReady l Lid i.val ↔ u.forwardReady l Lid j.val :=
      Classical.byContradiction fun ne =>
        e (u.forward_cut hh hu hy hl hly hgap Lid hLid (hR _ _ hr) ne).1
    apply Schedule.constant
    intro s _ t _
    change square (u.rollPlacement h l y s (u.forwardReady l Lid) i.val p -
      u.rollPlacement h l y s (u.forwardReady l Lid) j.val q) =
      square (u.rollPlacement h l y t (u.forwardReady l Lid) i.val p -
      u.rollPlacement h l y t (u.forwardReady l Lid) j.val q)
    by_cases hi : u.forwardReady l Lid i.val
    · simp only [rollPlacement,ite_eq_left hi,ite_eq_left (same.mp hi),u.rollingPlane_rigid hh]
    simp only [rollPlacement,ite_eq_right hi,ite_eq_right (same.not.mp hi)]

def tailFaces (y : ℝ) (j : FaceId) :=
  ∃ z, u.fan.takes z ∧ w.η < z ∧ z ≤ y ∧ j = .upper (u.angle z)

theorem forward_tail {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hu : u.leads) (hy : u.fan.takes y)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j) :
    ∃ W : Schedule (u.tailFaces y), ∀ {h : ℝ}, 0 < h →
      (∀ i, valid i → c.source h i ⊆ hull c.B c.A h) →
      (∀ i, valid i → IsClosed (c.source h i)) →
      admissible (fun i : Subtype valid => c.source h i.val)
        (fun i j => R i.val j.val) (fun i => u.forwardPlace h w.η True i.val) →
      Plan.FaceOpening (c := c) W h valid R (u.forwardPlace h w.η True) (u.forwardPlace h y True) := by
  have hmin {x : ℝ} (hx : u.fan.takes x) : w.η ≤ x :=
    le_of_not_gt fun e => hx.2.1.not_ge (u.first_hinge hu _ hx.1 e)
  apply u.along_path _ ?_ ?_ hy
  · intro x hx hf
    have e : x = w.η := (le_of_not_gt fun e =>
      (u.leads_takes hu).2.1.not_ge (hf _ (u.leads_takes hu).1 e)).antisymm (hmin hx)
    subst x
    rw [show u.tailFaces w.η = (fun _ => False) by
      funext j; apply propext; exact iff_false_intro (by rintro ⟨z,_,lt,le,_⟩; exact lt.not_ge le)]
    refine ⟨Schedule.none,?_⟩
    intro h hh hin hclosed hStart
    refine ⟨MotionBetween.constant hStart ?_,fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl,
      fun _ _ _ _ _ _ _ => Schedule.constant _ (fun _ _ _ _ => rfl)⟩
    classical
    intro i
    change ContinuousOn (fun p => u.forwardPlace h w.η True i.val p) (c.source h i.val)
    by_cases hi : u.forwardReady w.η True i.val
    · simp only [forwardPlace,ite_eq_left hi]
      exact ((u.rollingPlane_continuous hh).comp
        (continuous_const.prodMk (w.develops hh (hV _ i.property)).1.continuous_point)).continuousOn
    · simp only [forwardPlace,ite_eq_right hi]
      exact continuous_id.continuousOn
  · intro z x hf ⟨W,prior⟩
    have split (j) : u.tailFaces z j ↔ u.tailFaces x j ∨ j = .upper (u.angle z) := by
      constructor
      · rintro ⟨v,hv,lt,le,rfl⟩
        rcases le.eq_or_lt with rfl|a
        · exact .inr rfl
        exact .inl ⟨v,hv,lt,hf.gap _ hv.1 a,rfl⟩
      rintro (⟨v,hv,lt,le,rfl⟩|rfl)
      · exact ⟨v,hv,lt,le.trans hf.order.le,rfl⟩
      exact ⟨z,hf.next,(hmin hf.prev).trans_lt hf.order,le_rfl,rfl⟩
    have sep (j) : u.tailFaces x j → j ≠ .upper (u.angle z) := by
      rintro ⟨v,_,_,le,e⟩ e'
      exact hf.order.not_ge (u.owns_unique e e' ▸ le)
    refine ⟨W.combine (Schedule.single _) split sep,?_⟩
    intro h hh hin hclosed hStart
    obtain ⟨m,mono,time⟩ := prior hh hin hclosed hStart
    obtain ⟨step,monoStep,tStep⟩ := u.forward_step hh hu hf.next hf.prev.2.1.le hf.order hf.gap True
      (iff_of_true trivial (hmin hf.prev)) hV hR hin
    exact ⟨_,MotionBetween.monotoneHinges_concatenate mono monoStep (fun i => hclosed i.val i.property),
      MotionBetween.timed_join time tStep (fun i => hclosed i.val i.property) split sep⟩

end Prismatoid.Wing

namespace Prismatoid.Plan

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events Native Bloom

variable {c : Chart} (w : Plan c) {h : ℝ} {a b : Point}

theorem socket_support_point (hh : 0 < h) (ha : Supports c.A w.hingeAngle a) :
    lift h a ∈ c.source h .lid ∩ c.source h w.socket := by
  rw [w.socket_edge hh]
  exact ⟨a,ha,rfl⟩

theorem leading_lid_plane (hh : 0 < h) {u : Wing w} (hu : u.leads)
    (ha : Supports c.A w.η a) (q : Point) :
    proj w.hingeAngle ((u.rollingPlane h w.η q).1-a) =
      FanMotion.support u.fan.upper w.η * (((u.rollingPlane h w.η q).2-h)/h) := by
  have hx : w.hingeAngle = w.η := ite_eq_left hu.1.2
  have hp := (u.leading_frame hu).1
  have hg : FanMotion.support u.fan.upper w.η = proj w.η (a-u.fan.b) := by
    rw [(u.leading hu).2.2,(u.leading hu).2.1]
    exact FanMotion.support_eq (rel_support w.b ha)
  simp only [hx,Wing.rollingPlane,Wing.over,hp,id_eq]
  exact onPlane_top_equation hh hg.symm

theorem leading_lid_end (hh : 0 < h) {u : Wing w} (hu : u.leads)
    (ha : Supports c.A w.η a) (p : Space) :
    lidSwing h (FanMotion.support u.fan.upper w.η) w.hingeAngle a 1 p.1 =
      u.rollingPlane h w.η (w.placeMap h .lid p) := by
  have hx : w.hingeAngle = w.η := ite_eq_left hu.1.2
  have hp := (u.leading_frame hu).1
  have hs : w.socket = .upper (u.angle w.η) := by
    rw [socket,ite_eq_left hu.1.2,(u.leading_frame hu).2,id_eq]
  have ha' : Supports c.A w.hingeAngle a := hx.symm ▸ ha
  have hmem := w.socket_support_point hh ha'
  have hw : lift h a ∈ c.source h (.upper (u.angle w.η)) := hs ▸ hmem.2
  have hFix := u.rollingPlane_native hh (u.leads_takes hu) hw
  rw [← hs,← w.socket_agree hh (by rw [← w.socket_edge hh]; exact hmem),
    w.place_lid] at hFix
  simp only [Wing.rollingPlane,Wing.over,hp,id_eq,u.leading_turn hh hu] at hFix
  rw [hx,lidSwing_final,w.place_lid]
  simp only [Wing.rollingPlane,Wing.over,hp,id_eq,u.leading_turn hh hu]
  exact (lid_in_carrier hh (w.sigma_eq h) hFix p.1).symm

theorem shared_lid_end (hh : 0 < h) (he : w.η = 0) (hb : Supports c.B 0 b)
    (ha : Supports c.A 0 a) (p : Space) :
    lidSwing h (score c.B c.A 0) w.hingeAngle a 1 p.1 =
      onPlane h (score c.B c.A 0) 0 b (w.placeMap h .lid p) := by
  have hx : w.hingeAngle = 2*π := by simp [hingeAngle,FanChain.Fan.lifted,he]
  have hs : w.socket = .bottom (normal 0) := by simp [socket,he]
  have ha' : Supports c.A w.hingeAngle a := hx.symm ▸ supports_end.mpr ha
  have hmem := w.socket_support_point hh ha'
  have hp : lift h a ∈ wall c.B c.A h 0 := by
    rw [← c.source_bottom h c.base.list.start,← hs]
    exact hmem.2
  have hFix := native_inverse hh hb hp
  rw [← w.place_bottom h c.base.list.start,← hs,
    ← w.socket_agree hh (by rw [← w.socket_edge hh]; exact hmem),w.place_lid] at hFix
  have htwist (p : Point) : twist b 0 0 p = p := by
    rw [twist,point_frame,add_sub_cancel]
  have hEq : w.σ h = (0 : ℝ)+0 := by rw [w.sigma_shared h he,zero_add]
  have hFix' : onPlane h (score c.B c.A 0) 0 b (twist b 0 0 (reflect (w.σ h) (c.v h) a)) =
      lift h a := by rw [htwist]; exact hFix
  have h := lid_in_carrier hh hEq hFix' p.1
  rw [htwist] at h
  rw [hx,lidSwing_end,lidSwing_final,w.place_lid]
  exact h.symm

theorem rootReady_bottom (x : ℝ) (hx : x ∈ c.t) :
    w.rootReady w.rootWings (.bottom (normal x)) := by
  by_cases e : normal x = normal 0
  · exact Or.inr (Or.inl (congrArg FaceId.bottom e))
  · exact Or.inl ((w.tableReady_bottom x hx).mpr e)

theorem rootReady_upper {v : Wing w} {z : ℝ} (hz : v.fan.takes z) :
    w.rootReady w.rootWings (.upper (v.angle z)) ↔ ¬v.leads := by
  constructor
  · rintro (e | e | ⟨u,hu,hz'⟩)
    · exact fun h => (w.tableReady_upper v hz |>.mp e) (congrArg normal (v.anchor_leading h))
    · cases e
    · rw [(u.phase_owner_of_upper hz).mp hz'] at hu
      exact ((w.mem_rootWings v).mp hu).2
  · intro h
    by_cases he : normal v.anchor = normal 0
    · exact Or.inr (Or.inr ⟨v,(w.mem_rootWings v).mpr ⟨he,h⟩,z,hz,rfl⟩)
    · exact Or.inl ((w.tableReady_upper v hz).mpr he)

theorem rootReady_lid : ¬w.rootReady w.rootWings .lid := by
  rintro (e | e | ⟨u,_,z,hz,he⟩)
  · exact w.tableReady_lid e
  · cases e
  · cases he

theorem rootReady_forward {u : Wing w} (hu : u.leads) {i : FaceId} (hi : c.valid i) :
    w.rootReady w.rootWings i ↔ u.forwardReady 0 False i := by
  cases i with
  | base => exact iff_of_true (Or.inl (Or.inl rfl)) (by simp [Wing.forwardReady])
  | bottom n =>
    obtain ⟨x,hx,rfl⟩ := hi
    exact iff_of_true (w.rootReady_bottom _ hx) (by simp [Wing.forwardReady])
  | lid =>
    exact iff_of_false w.rootReady_lid (fun e => e.1 rfl)
  | upper x =>
    obtain ⟨v,hz,_⟩ := Wing.covered w hi.1 hi.2
    rw [← v.angle_twice x,w.rootReady_upper hz,u.forwardReady_upper 0 False hz]
    have eq (hv : v.leads) : u = v := by
      have e := (congrFun (u.leading_frame hu).2 w.η).trans
        (congrFun (v.leading_frame hv).2 w.η).symm
      exact (w.upper_labels (u.leads_takes hu) (v.leads_takes hv) e).1
    exact ⟨fun hn h => (hn (h ▸ hu)).elim,
      fun ht hv => (v.fan.start.trans_lt hz.2.1).not_ge (ht (eq hv))⟩

theorem rootReady_shared (he : w.η = 0) {i : FaceId} (hi : c.valid i) :
    w.rootReady w.rootWings i ↔ i ≠ .lid := by
  cases i with
  | base => exact iff_of_true (Or.inl (Or.inl rfl)) (by simp)
  | bottom n =>
    obtain ⟨x,hx,rfl⟩ := hi
    exact iff_of_true (w.rootReady_bottom _ hx) (by simp)
  | lid => exact iff_of_false w.rootReady_lid (fun h => h rfl)
  | upper x =>
    obtain ⟨u,hz,_⟩ := Wing.covered w hi.1 hi.2
    rw [← u.angle_twice x,w.rootReady_upper hz]
    exact iff_of_true (fun hu => hu.1.2.ne' he) (by simp)

theorem root_to_leading {u : Wing w} (hu : u.leads) (hb : Supports c.B 0 b)
    {i : FaceId} (hi : c.valid i) (p : Space) :
    w.rootPlacement h b w.rootWings i p = u.forwardPlace h 0 False i p := by
  classical
  have hL := (u.leading hu).1
  have ha := u.anchor_leading hu
  have e (q : Point) : u.rollingPlane h 0 q = onPlane h (score c.B c.A 0) 0 b q := by
    have hb' : Supports c.B 0 u.o.b := ha ▸ u.base_vertex
    rw [← hL,u.rollingPlane_at_anchor,ha]
    rw [hL]
    exact onPlane_change_pivot _ _ _ _ _ _ ((hb.2 _ hb'.1).antisymm (hb'.2 _ hb.1))
  simp only [rootPlacement,Wing.forwardPlace,w.rootReady_forward hu hi,e]

theorem forward_lid_ready {u : Wing w} (x : ℝ) (i : FaceId) :
    (i = .lid ∨ u.forwardReady x False i) ↔ u.forwardReady x True i := by
  by_cases he : i = .lid
  · subst i
    simp [Wing.forwardReady]
  · simp [Wing.forwardReady,he]

set_option maxHeartbeats 800000 in
theorem chart_opening {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j) :
    ∃ D, ∃ W : Schedule D, (∀ i, valid i → i ≠ .base → D i) ∧
      ∀ {h : ℝ}, 0 < h → (∀ i, valid i → IsClosed (c.source h i)) →
        (∀ i, valid i → c.source h i ⊆ hull c.B c.A h) →
        ∃ E : Point → Space, (∀ p q, square (E p-E q) = FanMotion.sq (p-q)) ∧
          FaceOpening (c := c) W h valid R (fun _ => id) (fun i p => E (w.placeMap h i p)) := by
  classical
  obtain ⟨b,hb⟩ := c.base_pt 0
  obtain ⟨a,ha⟩ := c.upper_pt 0
  obtain ⟨W,opening⟩ := w.opening_to_root hb ha hV hR
  let A j := w.rootReady w.rootWings j ∧ j ≠ .base
  rcases w.eta_range.1.eq_or_lt with he | he
  · have sep (j) : A j → j ≠ .lid := fun hj e => w.rootReady_lid (e ▸ hj.1)
    let T j := A j ∨ j = .lid
    have split (j) : T j ↔ A j ∨ j = .lid := Iff.rfl
    refine ⟨T,W.combine (Schedule.single .lid) split sep,?_,?_⟩
    · intro i hi ne
      by_cases e : i = .lid
      · exact .inr e
      exact .inl ⟨(w.rootReady_shared he.symm (hV _ hi)).mpr e,ne⟩
    intro h hh hclosed hin
    obtain ⟨root,monoRoot,tRoot⟩ := opening hh hclosed hin
    have closed (i : Subtype valid) : IsClosed (c.source h i.val) := hclosed _ i.property
    let E := onPlane h (score c.B c.A 0) 0 b
    have hx : w.hingeAngle = 2*π := by simp [hingeAngle,FanChain.Fan.lifted,← he]
    have hg : proj 0 (a-b) = score c.B c.A 0 := by rw [score_eq hb ha,difference,proj_sub]
    have had : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
        (fun i => w.blockPlacement h E (w.rootReady w.rootWings) i.val) :=
      root.finish_admissible
    have hE : Continuous E := by
      unfold E onPlane tangent proj frame
      fun_prop
    have ha' : Supports c.A w.hingeAngle a := hx.symm ▸ supports_end.mpr ha
    have socketNative (p : Space) (hp : p ∈ c.source h w.socket) : E (w.placeMap h w.socket p) = p := by
      have e : w.socket = .bottom (normal 0) := by simp [socket,← he]
      rw [e,c.source_bottom h c.base.list.start] at hp
      change onPlane h (score c.B c.A 0) 0 b (w.placeMap h w.socket p) = p
      rw [e,w.place_bottom h c.base.list.start,native_inverse hh hb hp]
    obtain ⟨lid,monoLid,tLid⟩ := w.open_lid hh ha' E
      (onPlane_injective hh _ _ _) hE (w.rootReady w.rootWings) w.rootReady_lid
      hV hR hin (fun q => by rw [hx,proj_end]; exact onPlane_top_equation hh hg)
      socketNative (fun p _ => w.shared_lid_end hh he.symm hb ha p) had
    have finish (i : Subtype valid) (p : Space) :
        w.blockPlacement h E (fun j => j = .lid ∨ w.rootReady w.rootWings j) i.val p =
          E (w.placeMap h i.val p) := by
      have e : i.val = .lid ∨ w.rootReady w.rootWings i.val := by
        rw [w.rootReady_shared he.symm (hV _ i.property)]
        exact em _
      rw [blockPlacement,ite_eq_left e]
    let lid' : FaceMotion (c := c) h valid R (w.rootPlacement h b w.rootWings)
        (fun i p => E (w.placeMap h i p)) :=
      lid.retarget (fun _ _ _ => rfl) (fun i p _ => finish i p)
    have monoLid' : lid'.MonotoneHinges (fun i j => R i.val j.val) (fun p q => square (p-q)) := monoLid
    have tLid' : lid'.Timed R (Schedule.single .lid) := tLid
    exact ⟨E,fun _ _ => onPlane_isometry hh,_,MotionBetween.monotoneHinges_concatenate monoRoot monoLid' closed,
      MotionBetween.timed_join tRoot tLid' closed split sep⟩
  · obtain ⟨u,hu⟩ := w.leading_wing he
    have hL := (u.leading hu).1
    let steps := u.fan.s.filter (fun x => u.fan.takes x)
    obtain ⟨y,hy,hmax⟩ := steps.exists_max_image id ⟨w.η,Finset.mem_filter.mpr
      ⟨(u.leads_takes hu).1,u.leads_takes hu⟩⟩
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨V,tailRun⟩ := u.forward_tail hu hy' hV hR
    let k := FaceId.upper (u.angle w.η)
    let B j := A j ∨ j = k
    let C j := B j ∨ j = .lid
    let D j := C j ∨ u.tailFaces y j
    have sp (j) : B j ↔ A j ∨ j = k := Iff.rfl
    have sq (j) : C j ↔ B j ∨ j = .lid := Iff.rfl
    have sr (j) : D j ↔ C j ∨ u.tailFaces y j := Iff.rfl
    have notRoot {z} (hz : u.fan.takes z) : ¬A (.upper (u.angle z)) :=
      fun e => (w.rootReady_upper hz).mp e.1 hu
    have p (j) : A j → j ≠ k := by rintro a rfl; exact notRoot (u.leads_takes hu) a
    have q (j) : B j → j ≠ .lid := by
      rintro (a|rfl) e
      · exact w.rootReady_lid (e ▸ a.1)
      · simp [k] at e
    have r (j) : C j → ¬u.tailFaces y j := by
      rintro ((a|e)|e) ⟨z,hz,lt,_,rfl⟩
      · exact notRoot hz a
      · exact lt.ne (u.owns_unique e rfl)
      · cases e
    let T := ((W.combine (Schedule.single k) sp p).combine (Schedule.single .lid) sq q).combine V sr r
    refine ⟨D,T,?_,?_⟩
    · intro i hi ne
      by_cases h : i = .lid
      · exact .inl (.inr h)
      by_cases e : w.rootReady w.rootWings i
      · exact .inl (.inl (.inl ⟨e,ne⟩))
      have ex : ∃ z, u.fan.takes z ∧ 0 < z ∧ i = .upper (u.angle z) := by
        by_contra bad
        exact e ((w.rootReady_forward hu (hV _ hi)).mpr ⟨fun eq => (h eq).elim,bad⟩)
      obtain ⟨z,hz,_,rfl⟩ := ex
      rcases lt_trichotomy z w.η with lt|eq|gt
      · exact (hz.2.1.not_ge (u.first_hinge hu _ hz.1 lt)).elim
      · exact .inl (.inl (.inr (by rw [eq])))
      exact .inr ⟨z,hz,gt,hmax z (Finset.mem_filter.mpr ⟨hz.1,hz⟩),rfl⟩
    intro h hh hclosed hin
    obtain ⟨root,monoRoot,tRoot⟩ := opening hh hclosed hin
    have closed (i : Subtype valid) : IsClosed (c.source h i.val) := hclosed _ i.property
    let root' : FaceMotion (c := c) h valid R (fun _ => id) (u.forwardPlace h 0 False) :=
      root.retarget (fun _ _ _ => rfl) (fun i p _ => w.root_to_leading hu hb (hV _ i.property) p)
    have monoRoot' : root'.MonotoneHinges (fun i j => R i.val j.val) (fun p q => square (p-q)) := monoRoot
    obtain ⟨first,monoFirst,tFirst⟩ := u.forward_step hh hu (u.leads_takes hu) hL.le he
      (fun x hx ht => (u.first_hinge hu x hx ht).trans_eq hL) False (by simp [he.not_ge]) hV hR hin
    obtain ⟨a',ha'⟩ := c.upper_pt w.η
    have hx : w.hingeAngle = w.η := ite_eq_left he
    let E := u.rollingPlane h w.η
    have hE : Continuous E := by
      have hc : Continuous (fun p : Point => (w.η,p)) := continuous_const.prodMk continuous_id
      change Continuous ((fun z : ℝ × Point => u.rollingPlane h z.1 z.2) ∘
        (fun p : Point => (w.η,p)))
      exact (u.rollingPlane_continuous hh).comp hc
    have socketNative (p : Space) (hp : p ∈ c.source h w.socket) : E (w.placeMap h w.socket p) = p := by
      have hs : w.socket = .upper (u.angle w.η) := by
        rw [socket,ite_eq_left hu.1.2,(u.leading_frame hu).2,id_eq]
      rw [hs] at hp ⊢
      exact u.rollingPlane_native hh (u.leads_takes hu) hp
    obtain ⟨lid,monoLid,tLid⟩ := w.open_lid hh (hx.symm ▸ ha') E (u.rollingPlane_injective hh)
      hE
      (u.forwardReady w.η False) (fun e => e.1 rfl)
      hV hR hin (w.leading_lid_plane hh hu ha') socketNative (fun p _ => w.leading_lid_end hh hu ha' p)
      first.finish_admissible
    let lid' : FaceMotion (c := c) h valid R (u.forwardPlace h w.η False) (u.forwardPlace h w.η True) :=
      lid.retarget (fun _ _ _ => rfl) (fun i p _ => by
        change w.blockPlacement h E (fun j => j = .lid ∨ u.forwardReady w.η False j) i.val p =
          u.forwardPlace h w.η True i.val p
        simp only [blockPlacement,Wing.forwardPlace,w.forward_lid_ready _ _,E])
    have monoLid' : lid'.MonotoneHinges (fun i j => R i.val j.val) (fun p q => square (p-q)) := monoLid
    obtain ⟨tail,monoTail,tTail⟩ := tailRun hh hin hclosed lid'.finish_admissible
    let m := ((root'.concatenate first closed).concatenate lid' closed).concatenate tail closed
    have mono := MotionBetween.monotoneHinges_concatenate (MotionBetween.monotoneHinges_concatenate
      (MotionBetween.monotoneHinges_concatenate monoRoot' monoFirst closed) monoLid' closed) monoTail closed
    have tRoot' : root'.Timed R W := tRoot
    have tLid' : lid'.Timed R (Schedule.single .lid) := tLid
    have time : m.Timed R T := MotionBetween.timed_join (MotionBetween.timed_join
      (MotionBetween.timed_join tRoot' tFirst closed sp p) tLid' closed sq q) tTail closed sr r
    refine ⟨u.rollingPlane h y,u.rollingPlane_rigid hh,m.retarget (fun _ _ _ => rfl) ?_,mono,time⟩
    intro i p _
    have he : u.forwardReady y True i.val := by
      refine ⟨fun _ => trivial,?_⟩
      rintro ⟨x,hx,hlt,_⟩
      exact hlt.not_ge (hmax x (Finset.mem_filter.mpr ⟨hx.1,hx⟩))
    rw [Wing.forwardPlace,ite_eq_left he]

end Prismatoid.Plan
