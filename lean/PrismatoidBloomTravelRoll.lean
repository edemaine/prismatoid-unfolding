import PrismatoidBloomFanMotion
import PrismatoidBloomTransport
import PrismatoidBloomRib

/-!
Roll the completed planar part in the coordinates attached to the
remaining solid. The same moving support planes used for the inward
fan phase give inverse developments of that entire planar part.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events FanChain Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w) {h x y : ℝ}

/-- Place any point of the final plane into the current support
plane of the roll along a fan. -/
def rollingPlane (h x : ℝ) (q : Point) : Space :=
  u.over (onPlane h (FanMotion.support u.fan.upper x) x u.fan.b
    (twist u.fan.b (FanMotion.angleAt h u.fan.upper u.fan.L x) x (u.atPoint q)))

theorem rollingPlane_rigid (hh : 0 < h) (p q : Point) :
    square (u.rollingPlane h x p-u.rollingPlane h x q) = FanMotion.sq (p-q) := by
  rw [rollingPlane,rollingPlane,u.over_sq,onPlane_isometry hh,twist_sq,u.at_sq]

theorem rollingPlane_injective (hh : 0 < h) : Function.Injective (u.rollingPlane h x) := by
  intro p q h
  have e := u.rollingPlane_rigid (x := x) hh p q
  rw [h,sub_self,show square 0 = 0 by simp [square,FanMotion.sq]] at e
  exact sub_eq_zero.mp (sq_zero.mp e.symm)

theorem rollingPlane_continuous (hh : 0 < h) :
    Continuous (fun z : ℝ × Point => u.rollingPlane h z.1 z.2) := by
  have hc : Continuous u.over := Solid.Aff.continuous_space u.over_aff
  have ha : Continuous u.atPoint := by
    unfold atPoint
    cases u.revSide <;> simp only [Bool.false_eq_true,ite_false,ite_true,Chart.swap,mirror] <;> fun_prop
  have hθ : Continuous (fun z : ℝ × Point => FanMotion.angleAt h u.fan.upper u.fan.L z.1) := by
    have ht : Continuous (fun x => turn h (FanMotion.support u.fan.upper) u.fan.L x) :=
      intervalIntegral.continuous_primitive
        (fun r s => ((rate_cont hh).comp (FanMotion.support_continuous u.fan.compact)).intervalIntegrable _ _) _
    exact (continuous_const.add ht).comp continuous_fst
  have hm : Continuous (fun z : ℝ × Point => u.atPoint z.2) := ha.comp continuous_snd
  have ht : Continuous (fun z : ℝ × Point =>
      twist u.fan.b (FanMotion.angleAt h u.fan.upper u.fan.L z.1) z.1 (u.atPoint z.2)) := by
    unfold twist frame tangent proj
    fun_prop
  change Continuous (u.over ∘
    (fun z : ℝ × Point => onPlane h (FanMotion.support u.fan.upper z.1) z.1 u.fan.b z.2) ∘
    fun z : ℝ × Point => (z.1, twist u.fan.b (FanMotion.angleAt h u.fan.upper u.fan.L z.1) z.1 (u.atPoint z.2)))
  exact hc.comp ((onPlane_continuous hh (FanMotion.support_continuous u.fan.compact) _).comp
    (continuous_fst.prodMk ht))

theorem rollingPlane_material (hh : 0 < h) (hy : u.fan.takes y) (p : Space) :
    u.rollingPlane h x (w.placeMap h (.upper (u.angle y)) p) = u.swingInward h x y p := by
  rw [rollingPlane,swingInward,traveling,← u.base_development hy,u.point_twice,
    planeDevelopment_rebase u.fan (x := x) (y := y) u.chart.B hh (u.over p)]

theorem rollingPlane_native (hh : 0 < h) (hy : u.fan.takes y) {p : Space}
    (hp : p ∈ wall c.B c.A h (u.angle y)) :
    u.rollingPlane h y (w.placeMap h (.upper (u.angle y)) p) = p := by
  rw [u.rollingPlane_material hh hy,u.swingInward_native hh hy hp]

theorem rollingPlane_at_anchor (p : Point) :
    u.rollingPlane h u.fan.L p =
      onPlane h (score c.B c.A u.anchor) u.anchor u.o.b p := by
  have eg : FanMotion.support u.fan.upper u.fan.L = score c.B c.A u.anchor :=
    (support_relative u.fan u.first.1).trans u.local_score_anchor
  rw [rollingPlane,FanMotion.start_angle,twist,point_frame,add_sub_cancel,eg,
    show u.fan.b = u.atPoint u.o.b from rfl,← u.over_plane_embedding]
  exact u.over_twice _

theorem rollingPlane_anchor_native (hh : 0 < h) {p : Space}
    (hp : p ∈ c.source h (.bottom (normal u.anchor))) :
    u.rollingPlane h u.fan.L (w.placeMap h (.bottom (normal u.anchor)) p) = p := by
  rw [u.rollingPlane_at_anchor,w.place_bottom h u.anchor_mem]
  exact native_inverse hh u.base_vertex (c.source_bottom h u.anchor_mem ▸ hp)

theorem rollingPlane_wall (hh : 0 < h) (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxy : x ≤ y)
    {p : Point} (hp : u.rollingPlane h x p ∈ hull c.B c.A h) :
    u.rollingPlane h x p ∈ wall c.B c.A h (u.angle x) := by
  have hb := u.support_travel hy hx hxy
  obtain ⟨a,ha⟩ := u.chart.upper_pt x
  have hg : FanMotion.support u.fan.upper x = proj x (a-u.fan.b) :=
    FanMotion.support_eq (rel_support _ ha)
  have hC : u.over '' hull c.B c.A h = hull u.chart.B u.chart.A h := by
    rw [hull,u.over_aff.join,u.chart_B,u.chart_A,hull]
    congr 1 <;> simp only [layer,image_image,u.over_lift]
  have he := mem_image_of_mem u.over hp
  rw [rollingPlane,u.over_twice,hC,hg] at he
  apply u.local_wall.mpr
  rw [rollingPlane,u.over_twice,hg]
  apply (support_wall_characterization hh ha hb he).mp
  exact onPlane_equation hh

theorem rollingPlane_rib_fixed (hh : 0 < h) (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxy : x ≤ y)
    {a : Point} (ha : Supports u.chart.A x a) (ha' : Supports u.chart.A y a)
    {p : Space} (hp : p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint a))) :
    u.rollingPlane h x (w.placeMap h (.upper (u.angle y)) p) = p := by
  rw [u.rollingPlane_material hh hy]
  exact u.swingInward_fixes_hinge hh hy hx hxy ha ha' hp

theorem rollingPlane_fixed_between (hh : 0 < h) (hy : u.fan.takes y)
    {l r : ℝ} (hl : u.fan.L ≤ l) (hlr : l < r) (hry : r ≤ y) (hx : x ∈ Icc l r)
    (hg : ∀ i ∈ u.fan.s, i < y → i ≤ l)
    {p : Space} (hp : p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint (u.startVertex y)))) :
    u.rollingPlane h x (w.placeMap h (.upper (u.angle y)) p) = p := by
  have hL := u.support_before_sweep hy hl (hlr.trans_le hry) hg
  have hY := u.support_at_start hy
  have hX := FanMotion.exposed_between hL hY (hlr.trans_le hry)
    (by linarith [u.fan.width,u.fan.within hy]) ⟨hx.1,hx.2.trans hry⟩
  exact u.rollingPlane_rib_fixed hh hy (hl.trans hx.1) (hx.2.trans hry) hX hY hp

/-- In a gap between fan events, rolling the predecessor toward the next
face or sweeping that face back toward the predecessor opens the same rib. -/
theorem rollingPlane_hinge_distances (hh : 0 < h) (hy : u.fan.takes y)
    {l : ℝ} (hl : u.fan.L ≤ l) (hly : l < y) (hg : ∀ i ∈ u.fan.s, i < y → i ≤ l)
    {p q : Point} (hp : u.rollingPlane h l p ∈ hull c.B c.A h)
    (hq : u.rollingPlane h y q ∈ hull c.B c.A h) :
    MonotoneOn (fun x => square (u.rollingPlane h x p-u.rollingPlane h y q)) (Icc l y) ∧
    AntitoneOn (fun x => square (u.rollingPlane h l p-u.rollingPlane h x q)) (Icc l y) := by
  let a := u.startVertex y
  let b := u.fan.b
  let θ x := FanMotion.angleAt h u.fan.upper u.fan.L x
  have gap : y-l < π := by linarith [u.fan.width,u.fan.within hy]
  have ha := u.support_before_sweep hy hl hly hg
  have ha' := u.support_at_start hy
  have point (x : ℝ) (hx : x ∈ Icc l y) (p : Point) :
      u.over (u.rollingPlane h x p) = ribChart h b (a-b) (θ x) x (u.atPoint p) := by
    have hX := FanMotion.exposed_between ha ha' hly gap hx
    have e : FanMotion.support u.fan.upper x = proj x (a-b) :=
      FanMotion.support_eq (rel_support _ hX)
    rw [rollingPlane,u.over_twice,e]
    rfl
  have pointL (p : Point) := point l ⟨le_rfl,hly.le⟩ p
  have pointY (p : Point) := point y ⟨hly.le,le_rfl⟩ p
  have hHull : u.over '' hull c.B c.A h = hull u.chart.B u.chart.A h := by
    rw [hull,u.over_aff.join,u.chart_B,u.chart_A,hull]
    congr 1 <;> simp only [layer,image_image,u.over_lift]
  have hp' := mem_image_of_mem u.over hp
  have hq' := mem_image_of_mem u.over hq
  rw [hHull,pointL] at hp'
  rw [hHull,pointY] at hq'
  have hb := u.support_travel hy hl hly.le
  have hb' := u.support_travel hy (hl.trans hly.le) le_rfl
  let r := w.placeMap h (.upper (u.angle y)) (lift h (u.atPoint a))
  have hf (x : ℝ) (hx : x ∈ Icc l y) :
      ribChart h b (a-b) (θ x) x (u.atPoint r) = lift h (b+(a-b)) := by
    have fixed := u.rollingPlane_fixed_between hh hy hl hly le_rfl hx hg
      (right_mem_segment ℝ (lift 0 u.o.b) (lift h (u.atPoint a)))
    rw [← point x hx,show u.rollingPlane h x r = _ from fixed,u.over_lift,u.point_twice]
    congr 1
    abel
  obtain ⟨m,n⟩ := ribChart_distances hh hly gap θ hf
    (ribNormal_support hh hb' ha' hp') (ribNormal_support hh hb ha hq')
  have distances (s t : ℝ) (hs : s ∈ Icc l y) (ht : t ∈ Icc l y) :
      square (u.rollingPlane h s p-u.rollingPlane h t q) =
        square (ribChart h b (a-b) (θ s) s (u.atPoint p)-
          ribChart h b (a-b) (θ t) t (u.atPoint q)) := by
    rw [← point s hs,← point t ht,u.over_sq]
  constructor
  · intro s hs t ht hst
    change square (u.rollingPlane h s p-u.rollingPlane h y q) ≤
      square (u.rollingPlane h t p-u.rollingPlane h y q)
    rw [distances s y hs ⟨hly.le,le_rfl⟩,distances t y ht ⟨hly.le,le_rfl⟩]
    exact m hs ht hst
  · intro s hs t ht hst
    change square (u.rollingPlane h l p-u.rollingPlane h t q) ≤
      square (u.rollingPlane h l p-u.rollingPlane h s q)
    rw [distances l t ⟨le_rfl,hly.le⟩ ht,distances l s ⟨le_rfl,hly.le⟩ hs]
    exact n hs ht hst

/-- In the inward phase both points are fixed until the sweep reaches the
hinge. After the hinge flattens, both points move in the same plane. -/
theorem rollingPlane_inward_distances (hh : 0 < h) (hy : u.fan.takes y)
    {l : ℝ} (hl : u.fan.L ≤ l) (hly : l < y) (hg : ∀ i ∈ u.fan.s, i < y → i ≤ l)
    {p q : Point} (hp : u.rollingPlane h l p ∈ hull c.B c.A h)
    (hq : u.rollingPlane h y q ∈ hull c.B c.A h) :
    Antitone (fun x => square (u.rollingPlane h (min x l) p-u.rollingPlane h (min x y) q)) := by
  let clamp x := max l (min x y)
  have inside (x : ℝ) : clamp x ∈ Icc l y :=
    ⟨le_max_left _ _,max_le hly.le (min_le_right _ _)⟩
  have eq (x : ℝ) :
      square (u.rollingPlane h (min x l) p-u.rollingPlane h (min x y) q) =
        square (u.rollingPlane h l p-u.rollingPlane h (clamp x) q) := by
    by_cases hx : x ≤ l
    · have hy' := hx.trans hly.le
      simp only [clamp,min_eq_left hx,min_eq_left hy',max_eq_left hx]
      rw [u.rollingPlane_rigid hh,u.rollingPlane_rigid hh]
    · simp only [clamp,min_eq_right (le_of_not_ge hx),
        max_eq_right (le_min (le_of_not_ge hx) hly.le)]
  intro s t hst
  change square (u.rollingPlane h (min t l) p-u.rollingPlane h (min t y) q) ≤
    square (u.rollingPlane h (min s l) p-u.rollingPlane h (min s y) q)
  rw [eq t,eq s]
  exact (u.rollingPlane_hinge_distances hh hy hl hly hg hp hq).2
    (inside s) (inside t) (max_le_max_left l (min_le_min_right y hst))

theorem inwardTrace_rollingPlane (hh : 0 < h) (hy : u.fan.takes y) {p : Space}
    (hp : p ∈ wall c.B c.A h (u.angle y)) :
    u.inwardTrace h x y p = u.rollingPlane h (min x y) (w.placeMap h (.upper (u.angle y)) p) := by
  by_cases he : y ≤ x
  · rw [inwardTrace,ite_eq_left he,min_eq_right he,u.rollingPlane_native hh hy hp]
  · rw [inwardTrace,ite_eq_right he,min_eq_left (le_of_not_ge he),u.rollingPlane_material hh hy]

def incomingRib (h y : ℝ) := segment ℝ (lift 0 u.o.b) (lift h (u.atPoint (u.startVertex y)))

theorem rollingPlane_gap_contact (hh : 0 < h) {l : ℝ} {p : Point}
    (hy : u.fan.takes y) (hl : u.fan.L ≤ l) (hx : x ∈ Ioo l y)
    (hg : ∀ i ∈ u.fan.s, i < y → i ≤ l)
    (hp : u.rollingPlane h x p ∈ hull c.B c.A h) :
    u.rollingPlane h x p ∈ u.incomingRib h y := by
  let q := u.rollingPlane h x p
  have hw := u.rollingPlane_wall hh hy (hl.trans hx.1.le) hx.2.le hp
  have hB : exposed u.chart.B x = {u.fan.b} :=
    Set.ext (u.pivot.inside _ ⟨hl.trans_lt hx.1,hx.2.trans (u.travel_at hy).2⟩)
  have hA : exposed u.chart.A x = {u.startVertex y} := by
    change exposed (Polygon.body u.fan.s u.fan.ℓ) x = _
    have Hx : x ∈ Ioc 0 (2*π) :=
      ⟨((u.fan.start.trans hl).trans_lt hx.1),hx.2.le.trans ((u.fan.within hy).trans u.fan.stop)⟩
    have he : exposed (Polygon.body u.fan.s u.fan.ℓ) x =
        segment ℝ (Polygon.before u.fan.s u.fan.ℓ x) (Assembly.afterVertex u.fan.s u.fan.ℓ x) :=
      Set.ext fun _ => u.fan.cap.face Hx
    have hn : x ∉ u.fan.s := fun h => hx.1.not_ge (hg x h hx.2)
    rw [he,← Polygon.no_step hn,segment_same,startVertex,
      ← Polygon.after_eq_before hx.2 (fun i hi hz => (hg i hi hz).trans hx.1.le)]
  have hP : u.over q ∈ segment ℝ (lift 0 u.fan.b) (lift h (u.startVertex y)) := by
    have h := u.local_wall.mp hw
    rwa [wall,hull,hB,hA,layer,layer,image_singleton,image_singleton,convexJoin_singletons] at h
  have he := mem_image_of_mem u.over hP
  rw [u.over_aff.segment,u.over_lift,u.over_lift,show u.fan.b = u.atPoint u.o.b from rfl,
    u.point_twice,u.over_twice] at he
  exact he

theorem linked_cut {P : FaceId → Prop} {i j : FaceId} {p : Space}
    (hcut : ∀ a b, w.parent a b → ¬(P a ↔ P b) → p ∈ c.source h a ∩ c.source h b →
      p ∈ u.incomingRib h y)
    (hi : P i) (hj : ¬P j) (hl : Linked (c.source h) w.parent p i j) :
    p ∈ u.incomingRib h y := by
  by_contra hn
  have preserves : ∀ ⦃a b⦄, Linked (c.source h) w.parent p a b → (P a ↔ P b) := by
    intro a b he
    induction he with
    | rel a b h =>
      by_contra e
      exact hn (hcut b a h.1 (fun h => e h.symm) ⟨h.2.2,h.2.1⟩)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hu hv => exact hu.trans hv
  exact hj ((preserves hl).mp hi)

def rollAngle (l y t : ℝ) := l + t*(y-l)

theorem rollAngle_mem {l y t : ℝ} (hly : l < y) (ht : t ∈ Icc (0 : ℝ) 1) :
    rollAngle l y t ∈ Icc l y := by
  unfold rollAngle
  constructor
  · linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hly.le)]
  · linarith only [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hly.le)]

def rollPlacement (h l y t : ℝ) (ready : FaceId → Prop) (i : FaceId) (p : Space) : Space := by
  classical
  exact if ready i then u.rollingPlane h (rollAngle l y t) (w.placeMap h i p) else p

theorem roll_has_fixed_cross_contact (hh : 0 < h) {l : ℝ} {ready : FaceId → Prop} {i j : FaceId}
    (hy : u.fan.takes y) (hl : u.fan.L ≤ l) (hly : l < y)
    (hgap : ∀ i ∈ u.fan.s, i < y → i ≤ l)
    (hcut : ∀ a b, w.parent a b → ¬(ready a ↔ ready b) →
      c.source h a ∩ c.source h b ⊆ u.incomingRib h y)
    (hY : ¬ready (.upper (u.angle y))) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hi : ready i) (hj : ¬ready j) (hvi : c.valid i)
    {p q : Space} (hp : p ∈ c.source h i) (hq : q ∈ hull c.B c.A h)
    (he : u.rollPlacement h l y t ready i p = u.rollPlacement h l y t ready j q) :
    ∀ s ∈ Icc (0 : ℝ) 1, u.rollPlacement h l y s ready i p = u.rollPlacement h l y s ready j q := by
  classical
  simp only [rollPlacement,ite_eq_left hi,ite_eq_right hj] at he ⊢
  have ha := rollAngle_mem hly ⟨ht.1.le,ht.2⟩
  have hRib : q ∈ u.incomingRib h y := by
    rcases ht.2.eq_or_lt with e | e
    · have e' : rollAngle l y t = y := by unfold rollAngle; rw [e]; ring
      rw [e'] at he
      have hQ : q ∈ c.source h (.upper (u.angle y)) := by
        rw [← he]
        exact u.rollingPlane_wall hh hy (hl.trans hly.le) le_rfl (he.symm ▸ hq)
      have eq := (u.rollingPlane_injective hh).eq_iff.mp
        (he.trans (u.rollingPlane_native hh hy hQ).symm)
      have hL := (w.exact_identification hh hvi (show c.valid (.upper (u.angle y)) from u.upper_triangle hy)
        hp hQ eq).2
      have ep := (w.exact_identification hh hvi (show c.valid (.upper (u.angle y)) from u.upper_triangle hy)
        hp hQ eq).1
      rw [← ep]
      exact u.linked_cut (fun a b h e hp => hcut a b h e hp) hi hY hL
    · have he' : rollAngle l y t ∈ Ioo l y := by
        unfold rollAngle
        constructor
        · linarith [mul_pos ht.1 (sub_pos.mpr hly)]
        · linarith [mul_lt_mul_of_pos_right e (sub_pos.mpr hly)]
      rw [← he]
      exact u.rollingPlane_gap_contact hh hy hl he' hgap (he.symm ▸ hq)
  have eq := u.rollingPlane_fixed_between hh hy hl hly le_rfl ha hgap hRib
  have eF := u.rollingPlane_injective hh (he.trans eq.symm)
  intro s hs
  rw [eF]
  exact u.rollingPlane_fixed_between hh hy hl hly le_rfl (rollAngle_mem hly hs) hgap hRib

/-- One roll along the forward fan. The cut condition says that
the settled and unsettled faces are joined only by the hinge
entering the arriving face. -/
def travelRoll {valid : FaceId → Prop} {R : FaceId → FaceId → Prop} (ready : FaceId → Prop)
    (hh : 0 < h) {l : ℝ} (hy : u.fan.takes y) (hl : u.fan.L ≤ l) (hly : l < y)
    (hgap : ∀ i ∈ u.fan.s, i < y → i ≤ l)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hY : ¬ready (.upper (u.angle y)))
    (hcut : ∀ a b, w.parent a b → ¬(ready a ↔ ready b) →
      (a = .upper (u.angle y) ∨ b = .upper (u.angle y)) ∧
        c.source h a ∩ c.source h b ⊆ u.incomingRib h y) :
    MotionBetween (fun i : Subtype valid => c.source h i.val)
      (admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val))
      (fun i => u.rollPlacement h l y 0 ready i.val)
      (fun i => u.rollPlacement h l y 1 ready i.val) :=
  { position := fun t i => u.rollPlacement h l y t ready i.val
    continuous := by
      classical
      intro i
      by_cases hi : ready i.val
      · simp only [rollPlacement,ite_eq_left hi]
        have hAngle : Continuous (fun x : ℝ × Space => rollAngle l y x.1) := by
          unfold rollAngle
          fun_prop
        have hF := (w.develops hh (hV i.val i.property)).1.continuous_point
        exact ((u.rollingPlane_continuous hh).comp
          (hAngle.prodMk (hF.comp continuous_snd))).continuousOn
      · simp only [rollPlacement,ite_eq_right hi]
        exact continuous_snd.continuousOn
    allowed := by
      classical
      intro t ht
      constructor
      · intro i p hp q hq
        by_cases hi : ready i.val
        · simp only [rollPlacement,ite_eq_left hi]
          rw [u.rollingPlane_rigid hh]
          exact (w.develops hh (hV i.val i.property)).2.1 _ hp _ hq
        · simp only [rollPlacement,ite_eq_right hi]
      · intro i j he p hp
        obtain ⟨_,hedge⟩ := hR i.val j.val he
        have hF := (hedge.incidence hh).2.1 ⟨hp.2,hp.1⟩
        by_cases hi : ready i.val
        · by_cases hj : ready j.val
          · simp only [rollPlacement,ite_eq_left hi,ite_eq_left hj,hF]
          · have hC := hcut i.val j.val ⟨_,hedge⟩ (fun e => hj (e.mp hi))
            have he := hC.1.resolve_left (fun e => hY (e ▸ hi))
            have hP := hC.2 hp
            simp only [rollPlacement,ite_eq_left hi,← hF,he,ite_eq_right hY]
            exact u.rollingPlane_fixed_between hh hy hl hly le_rfl (rollAngle_mem hly ht) hgap hP
        · by_cases hj : ready j.val
          · have hC := hcut i.val j.val ⟨_,hedge⟩ (fun e => hi (e.mpr hj))
            have he := hC.1.resolve_right (fun e => hY (e ▸ hj))
            have hP := hC.2 hp
            simp only [rollPlacement,ite_eq_left hj,hF,he,ite_eq_right hY]
            exact (u.rollingPlane_fixed_between hh hy hl hly le_rfl (rollAngle_mem hly ht) hgap hP).symm
          · simp only [rollPlacement,ite_eq_right hi,ite_eq_right hj]
    start := fun _ _ _ => rfl
    finish := fun _ _ _ => rfl
    contacts := by
      classical
      intro s hs t ht hst i j p hp q hq he
      rcases ht.1.eq_or_lt with eq | hpos
      · have eq' : s = t := hst.antisymm (by rw [← eq]; exact hs.1)
        rwa [eq']
      have hC a b he hn := (hcut a b he hn).2
      by_cases hi : ready i.val
      · by_cases hj : ready j.val
        · simp only [rollPlacement,ite_eq_left hi,ite_eq_left hj] at he ⊢
          rw [u.rollingPlane_injective hh he]
        · exact u.roll_has_fixed_cross_contact hh hy hl hly hgap hC hY ⟨hpos,ht.2⟩ hi hj
            (hV _ i.property) hp (hin _ j.property hq) he s hs
      · by_cases hj : ready j.val
        · exact (u.roll_has_fixed_cross_contact hh hy hl hly hgap hC hY ⟨hpos,ht.2⟩ hj hi
            (hV _ j.property) hq (hin _ i.property hp) he.symm s hs).symm
        · simpa only [rollPlacement,ite_eq_right hi,ite_eq_right hj] using he }

end Prismatoid.Wing
