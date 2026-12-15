import PrismatoidBloomFan
import PrismatoidFlatten

/-!
The flat tail of a fan can be developed from an intermediate
support direction without changing any lengths or its contact
pairs. The coordinates agree with the original facet at the
instant when its plane joins the flat tail.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors Coordinates Development ArcTest
open FanChain FanMotion Native

variable {B : Set Point} (f : Fan) {h x y : ℝ}

/-- Restrict a fan to the segment of normals from the moving plane
to the triangle under consideration, including that last triangle. -/
def restart (x y : ℝ) (hl : f.L ≤ x) (he : x < y) (hr : y ≤ f.R) : Fan :=
  { f with
    L := x
    R := y
    takeLast := true
    start := f.start.trans hl
    stop := hr.trans f.stop
    order := he
    width := by linarith [f.width] }

theorem restart_takes (hl : f.L ≤ x) (he : x < y) (hr : y ≤ f.R) (hy : y ∈ f.s) :
    (restart f x y hl he hr).takes y :=
  ⟨hy,he,Or.inr ⟨rfl,rfl⟩⟩

/-- Develop triangle `y` in the horizontal frame based at `x`.
All these developments use the same planar rigid motion on the
already flat part. -/
def planeDevelopment (B : Set Point) (h x y : ℝ) (p : Space) : Point :=
  twist f.b y (angleAt h f.upper x y) (nativeMap B (Polygon.body f.s f.ℓ) h y p)

/-- Place that development in the current physical support plane. -/
def traveling (B : Set Point) (h x y : ℝ) (p : Space) : Space :=
  onPlane h (support f.upper x) x f.b (planeDevelopment f B h x y p)

theorem traveling_rigid (hh : 0 < h) (p q : Space)
    (hp : p ∈ wall B (Polygon.body f.s f.ℓ) h y)
    (hq : q ∈ wall B (Polygon.body f.s f.ℓ) h y) :
    square (traveling f B h x y p - traveling f B h x y q) = square (p-q) := by
  rw [traveling,traveling,onPlane_isometry hh,planeDevelopment,planeDevelopment,twist_sq]
  exact native_rigid _ _ hh _ p hp q hq

theorem angleAt_continuous_start (hh : 0 < h) (A : Set Point) (hc : IsCompact A) (y : ℝ) :
    Continuous (fun x => angleAt h A x y) := by
  have hg := support_continuous hc
  have hr := (rate_cont hh).comp hg
  have integrable (a b : ℝ) : IntervalIntegrable (fun x => rate h (support A x))
      MeasureTheory.volume a b := hr.intervalIntegrable _ _
  have hc' : Continuous (fun x => turn h (support A) 0 x) :=
    intervalIntegral.continuous_primitive integrable _
  have he (x : ℝ) : angleAt h A x y =
      x + (turn h (support A) 0 y - turn h (support A) 0 x) := by
    unfold angleAt
    linarith [turn_add hh hg 0 x y]
  simp only [he]
  exact continuous_id.add (continuous_const.sub hc')

theorem traveling_continuous (B : Set Point) (hh : 0 < h) (y : ℝ) :
    Continuous (fun z : ℝ × Space => traveling f B h z.1 y z.2) := by
  have hn : Continuous (nativeMap B (Polygon.body f.s f.ℓ) h y) := by
    unfold nativeMap frame
    fun_prop
  have ha : Continuous (fun z : ℝ × Space => angleAt h f.upper z.1 y) :=
    (angleAt_continuous_start hh _ f.compact y).comp continuous_fst
  have hp : Continuous (fun z : ℝ × Space => planeDevelopment f B h z.1 y z.2) := by
    unfold planeDevelopment twist frame tangent proj
    fun_prop
  let placeInSupport := fun z : ℝ × Point => onPlane h (support f.upper z.1) z.1 f.b z.2
  have hf : Continuous placeInSupport := onPlane_continuous hh (support_continuous f.compact) f.b
  let loc := fun z : ℝ × Space => (z.1,planeDevelopment f B h z.1 y z.2)
  have hc : Continuous loc := continuous_fst.prodMk hp
  change Continuous (placeInSupport ∘ loc)
  exact hf.comp hc

theorem native_inverse {A B : Set Point} {b : Point} {p : Space}
    (hh : 0 < h) (hb : Supports B x b) (hp : p ∈ wall B A h x) :
    onPlane h (score B A x) x b (nativeMap B A h x p) = p := by
  let g := score B A x
  let k := p.2/h
  have hg : H h g ≠ 0 := (H_pos hh g).ne'
  have he : proj x (p.1-b) = k*g := by
    rw [proj_sub,wall_plane hh hp,support_eq hb]
    ring
  have hu : proj x (nativeMap B A h x p-b) = k * H h g := by
    rw [proj_sub,nativeMap,proj_plus,frame_proj,sub_self,cos_zero,sin_zero]
    rw [proj_sub] at he
    simp only [mul_zero,mul_one,add_zero]
    change proj x p.1 + k * offset h g - proj x b = _
    unfold offset
    linarith only [he]
  have hv : tangent x (nativeMap B A h x p-b) = tangent x (p.1-b) := by
    rw [tangent_sub,nativeMap,tangent_plus,tangent_frame,sub_self,sin_zero,cos_zero]
    simp only [mul_zero,zero_mul,add_zero,tangent_sub]
  change (b + frame x (g / H h g * _) _, h / H h g * _) = p
  rw [hu,hv]
  have h1 : g / H h g * (k * H h g) = k*g := by field_simp
  have h2 : h / H h g * (k * H h g) = p.2 := by
    unfold k
    field_simp
  rw [h1,h2,← he,point_frame,add_sub_cancel]

theorem support_relative (hb : Supports B x f.b) :
    support f.upper x = score B (Polygon.body f.s f.ℓ) x := by
  obtain ⟨a,ha⟩ := support_exists (Polygon.compact f.s f.ℓ)
    ⟨_,Polygon.before_mem f.s f.ℓ 0⟩ x
  unfold Fan.upper
  rw [support_eq (rel_support f.b ha),score_eq hb ha,difference,proj_sub]

theorem traveling_native {p : Space} (hh : 0 < h) (hb : Supports B y f.b)
    (hp : p ∈ wall B (Polygon.body f.s f.ℓ) h y) :
    traveling f B h y y p = p := by
  rw [traveling,planeDevelopment,start_angle,twist,point_frame,add_sub_cancel,
    support_relative f hb]
  exact native_inverse hh hb hp

theorem planeDevelopment_image (hh : 0 < h) (hl : f.L ≤ x) (he : x < y)
    (hy : f.takes y) (hb : exposed B y = {f.b}) :
    planeDevelopment f B h x y '' wall B (Polygon.body f.s f.ℓ) h y =
      (restart f x y hl he (f.within hy)).triangleAt h y := by
  let r := restart f x y hl he (f.within hy)
  have hy' : r.takes y := restart_takes f hl he (f.within hy) hy.1
  have hs : Supports B y f.b := show f.b ∈ exposed B y by rw [hb]; exact mem_singleton _
  have e : exposed (Polygon.body f.s f.ℓ) y =
      segment ℝ (Polygon.before f.s f.ℓ y) (Assembly.afterVertex f.s f.ℓ y) :=
    Set.ext fun _ => f.cap.face (Reversal.full f.cap hy.1)
  have hf : Aff (planeDevelopment f B h x y) :=
    (twist_aff _ _ _).comp (native_aff _ _ _ _)
  have hm (z : Point) (hz : Supports (Polygon.body f.s f.ℓ) y z) :
      planeDevelopment f B h x y (lift h z) = f.b + place h f.upper x y (z-f.b) := by
    rw [planeDevelopment,native_high _ _ hh,turn_top hs hz hh]
  have ha : Supports (Polygon.body f.s f.ℓ) y (Polygon.before f.s f.ℓ y) :=
    show _ ∈ exposed _ _ by rw [e]; exact left_mem_segment _ _ _
  have hz : Supports (Polygon.body f.s f.ℓ) y (Assembly.afterVertex f.s f.ℓ y) :=
    show _ ∈ exposed _ _ by rw [e]; exact right_mem_segment _ _ _
  rw [wall,hull,hf.join,hb,e,layer,layer,image_singleton,(lift_aff _).segment,
    image_singleton,hf.segment,hm _ ha,hm _ hz]
  rw [show planeDevelopment f B h x y (lift 0 f.b) = f.b by
    rw [planeDevelopment,native_zero,twist_center]]
  rw [convexJoin_singleton_segment]
  change triangle r.b (r.b + r.first h y) (r.b + r.last h y) = r.triangleAt h y
  rw [← r.sum_first hh he le_rfl,← r.sum_last hh hy',add_sub_cancel,add_sub_cancel]
  exact tri_cycle.symm

theorem traveling_table_label {p : Space} (hh : 0 < h) (hl : f.L ≤ x) (he : x < y)
    (hy : f.takes y) (hw : y-f.L ≤ π/2)
    (hx : Supports B x f.b) (hb : exposed B y = {f.b})
    (hp : p ∈ wall B (Polygon.body f.s f.ℓ) h y)
    (hz : (traveling f B h x y p).2 = 0)
    (hn : (traveling f B h x y p).1 ≠ f.b) :
    ∃ t ∈ Ioc x y, located B (Polygon.body f.s f.ℓ) h t (traveling f B h x y p).1 := by
  let r := restart f x y hl he (f.within hy)
  let q := planeDevelopment f B h x y p
  have hu : support f.upper x = proj r.L r.initial := by
    change support r.upper r.L = proj r.L r.initial
    exact support_eq r.initial_support.1
  have hmap : traveling f B h x y p = fanInSpace r h q := by
    rw [traveling,hu]
    rfl
  have hq : q ∈ r.triangleAt h y := by
    change q ∈ (restart f x y hl he (f.within hy)).triangleAt h y
    rw [← planeDevelopment_image f hh hl he hy hb]
    exact mem_image_of_mem _ hp
  have eq : (traveling f B h x y p).1 = q := by
    rw [hmap]
    have hz' : (fanInSpace r h q).2 = 0 := hmap ▸ hz
    exact congrArg Prod.fst (onPlane_on_table hh hz')
  have hb' : Supports B y f.b := show f.b ∈ exposed B y by rw [hb]; exact mem_singleton _
  have hw' : r.R-r.L ≤ π/2 := show y-x ≤ π/2 by linarith
  obtain ⟨t,ht,loc⟩ := fan_table_label hh hw' hx hb'
    (restart_takes f hl he (f.within hy) hy.1) hq (eq ▸ hn) (hmap ▸ hz)
  exact ⟨t,⟨ht.1,ht.2.elim LT.lt.le (fun he' => he'.1.le)⟩,eq.symm ▸ loc⟩

theorem twist_delta (b p : Point) (x y : ℝ) :
    twist b x y p = b + frame (y-x) (p-b).1 (p-b).2 := by
  unfold twist tangent proj frame
  rw [cos_sub,sin_sub,cos_add_pi_div_two,sin_add_pi_div_two]
  ext <;> simp <;> ring

theorem twist_trans (b p : Point) (x y z : ℝ) :
    twist b y z (twist b x y p) = twist b x z p := by
  rw [twist_delta b _ y z,twist_delta b p x y,add_sub_cancel_left,twist_delta,
    show z-x = (z-y)+(y-x) by ring]
  ext <;> simp only [frame,Prod.fst_add,Prod.snd_add,cos_add,sin_add] <;> ring

theorem twist_injective (b : Point) (x y : ℝ) : Function.Injective (twist b x y) := by
  intro p q he
  have e := congrArg (twist b y x) he
  simp only [twist_trans] at e
  simpa only [twist,point_frame,add_sub_cancel] using e

/-- Re-rooting a fan changes its planar placement by one rotation
for every face of the flat tail. -/
theorem planeDevelopment_rebase (B : Set Point) (hh : 0 < h) (p : Space) :
    planeDevelopment f B h x y p = twist f.b (angleAt h f.upper f.L x) x
      (planeDevelopment f B h f.L y p) := by
  have he : angleAt h f.upper x y =
      angleAt h f.upper f.L y - angleAt h f.upper f.L x + x := by
    unfold angleAt
    linarith [turn_add hh (support_continuous f.compact) f.L x y]
  unfold planeDevelopment
  rw [he,twist_delta f.b _ (angleAt h f.upper f.L x) x,
    twist_delta f.b _ y (angleAt h f.upper f.L y),add_sub_cancel_left,twist_delta,
    show angleAt h f.upper f.L y - angleAt h f.upper f.L x + x - y =
      (x-angleAt h f.upper f.L x)+(angleAt h f.upper f.L y-y) by ring]
  ext <;> simp [frame,cos_add,sin_add] <;> ring

theorem onPlane_injective (hh : 0 < h) (g x : ℝ) (b : Point) :
    Function.Injective (onPlane h g x b) := by
  intro p q he
  have e := onPlane_isometry (b := b) (x := x) (g := g) (p := p) (q := q) hh
  rw [he,sub_self,square,show FanMotion.sq (0 : Space).1 = 0 by simp [FanMotion.sq]] at e
  have e' : FanMotion.sq (p-q) = 0 := by simpa using e.symm
  exact sub_eq_zero.mp (sq_zero.mp e')

/-- The flat pieces of a moving fan preserve exactly their planar
contact relation during the whole rotation. -/
theorem traveling_contacts (hh : 0 < h) (z : ℝ) (p q : Space) :
    traveling f B h x y p = traveling f B h x z q ↔
      planeDevelopment f B h f.L y p = planeDevelopment f B h f.L z q := by
  unfold traveling
  rw [(onPlane_injective hh _ _ _).eq_iff,planeDevelopment_rebase f (x := x) (y := y) B hh,
    planeDevelopment_rebase f (x := x) (y := z) B hh,(twist_injective _ _ _).eq_iff]

theorem traveling_fix_rib {a : Point} {p : Space} (hh : 0 < h) (hl : x ≤ y)
    (hw : y-x < π) (hb : Supports B y f.b)
    (hx : Supports (Polygon.body f.s f.ℓ) x a)
    (hy : Supports (Polygon.body f.s f.ℓ) y a)
    (hp : p ∈ segment ℝ (lift 0 f.b) (lift h a)) :
    traveling f B h x y p = p := by
  have hg := rel_support f.b hx
  have hy' := rel_support f.b hy
  have he : place h f.upper x y (a-f.b) = tip h x (a-f.b) := by
    rcases hl.eq_or_lt with e | e
    · subst y
      exact start_place hh _ _ _
    · exact (fixed_place hh f.compact x hg hy' e hw).symm.trans (start_place hh _ _ _)
  have hsupport : support f.upper x = proj x (a-f.b) := support_eq hg
  have hlo : traveling f B h x y (lift 0 f.b) = lift 0 f.b := by
    rw [traveling,planeDevelopment,native_zero,twist_center,onPlane_pivot]
  have hhi : traveling f B h x y (lift h a) = lift h a := by
    have hw' : tip h x (a-f.b) = frame x (H h (proj x (a-f.b))) (tangent x (a-f.b)) := by
      rw [← tip_normal h x (a-f.b),← tip_tangent h x (a-f.b),point_frame]
    rw [traveling,planeDevelopment,native_high _ _ hh,turn_top hb hy hh,he,hw',hsupport]
    exact onPlane_rib hh rfl
  have ha : Aff (traveling f B h x y) :=
    (onPlane_affine _ _ _ _).comp ((twist_aff _ _ _).comp (native_aff _ _ _ _))
  obtain ⟨u,v,_,_,huv,rfl⟩ := hp
  rw [ha _ _ _ _ huv,hlo,hhi]

theorem support_wall_characterization {A B : Set Point} {a b : Point} {q : Space}
    (hh : 0 < h) (ha : Supports A x a) (hb : Supports B x b)
    (hq : q ∈ hull B A h) :
    proj x (q.1-b) = proj x (a-b)*(q.2/h) ↔ q ∈ wall B A h x := by
  refine ⟨?_,fun hp => ?_⟩
  · obtain ⟨b',hb',a',ha',u,v,hu,hv,he,rfl⟩ := mem_hull.mp hq
    rw [height_coord _ _ hh,proj_sub,proj_sub]
    change proj x (u • b' + v • a') - proj x b = _ → _
    rw [proj_linear]
    intro hp
    have hl : u*(proj x b - proj x b') + v*(proj x a - proj x a') = 0 := by
      linear_combination -hp + proj x b * he
    have ht := mul_nonneg hu (sub_nonneg.mpr (hb.2 _ hb'))
    have ht' := mul_nonneg hv (sub_nonneg.mpr (ha.2 _ ha'))
    have eqb : u = 0 ∨ proj x b = proj x b' :=
      (mul_eq_zero.mp (by linarith [hl,ht'] : u*(proj x b - proj x b') = 0)).imp_right sub_eq_zero.mp
    have eqa : v = 0 ∨ proj x a = proj x a' :=
      (mul_eq_zero.mp (by linarith [hl,ht] : v*(proj x a - proj x a') = 0)).imp_right sub_eq_zero.mp
    let bt := if u = 0 then b else b'
    let atop := if v = 0 then a else a'
    have hb'' : Supports B x bt := by
      by_cases eu : u = 0
      · simpa only [bt,ite_eq_left eu] using hb
      · refine ⟨by simpa only [bt,ite_eq_right eu] using hb',?_⟩
        intro w hw
        simpa only [bt,ite_eq_right eu,← eqb.resolve_left eu] using hb.2 w hw
    have ha'' : Supports A x atop := by
      by_cases ev : v = 0
      · simpa only [atop,ite_eq_left ev] using ha
      · refine ⟨by simpa only [atop,ite_eq_right ev] using ha',?_⟩
        intro w hw
        simpa only [atop,ite_eq_right ev,← eqa.resolve_left ev] using ha.2 w hw
    have hbt : u • lift 0 bt = u • lift 0 b' := by
      by_cases eu : u = 0 <;> simp [bt,eu]
    have hat : v • lift h atop = v • lift h a' := by
      by_cases ev : v = 0 <;> simp [atop,ev]
    exact mem_wall.mpr ⟨bt,atop,hb'',ha'',u,v,hu,hv,he,congrArg₂ (· + ·) hbt hat⟩
  · rw [proj_sub,wall_plane hh hp,support_eq hb,score_eq hb ha,difference,proj_sub]
    ring

/-- A point of a moving tail that is also on the original solid
lies on the exposed section of its instantaneous support plane. -/
theorem traveling_in_wall {p : Space} (hh : 0 < h) {a : Point}
    (hb : Supports B x f.b) (ha : Supports (Polygon.body f.s f.ℓ) x a)
    (hp : traveling f B h x y p ∈ hull B (Polygon.body f.s f.ℓ) h) :
    traveling f B h x y p ∈ wall B (Polygon.body f.s f.ℓ) h x := by
  have hg : support f.upper x = proj x (a-f.b) := by
    unfold Fan.upper
    exact support_eq (rel_support _ ha)
  apply (support_wall_characterization hh ha hb hp).mp
  rw [traveling,hg]
  exact onPlane_equation hh

theorem traveling_hull_contact {p : Space} (hh : 0 < h) {a : Point}
    (hb : exposed B x = {f.b}) (ha : exposed (Polygon.body f.s f.ℓ) x = {a})
    (hp : traveling f B h x y p ∈ hull B (Polygon.body f.s f.ℓ) h) :
    traveling f B h x y p ∈ segment ℝ (lift 0 f.b) (lift h a) := by
  have hb' : Supports B x f.b := show f.b ∈ exposed B x by rw [hb]; exact mem_singleton _
  have ha' : Supports (Polygon.body f.s f.ℓ) x a :=
    show a ∈ exposed _ _ by rw [ha]; exact mem_singleton _
  have hwall := traveling_in_wall f hh hb' ha' hp
  rw [wall,hull,hb,ha,layer,layer,image_singleton,image_singleton,convexJoin_singletons] at hwall
  exact hwall

end Prismatoid.Bloom
