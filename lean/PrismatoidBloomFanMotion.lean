import PrismatoidBloomPetals

/-!
Contacts of an inward fan with the remaining solid persist
backwards through the sweep. Any such point is an original
point in both the moving support plane and its own face.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events FanChain Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w) {h x y : ℝ} {p : Space}

theorem swingInward_support_section (hh : 0 < h) (hy : u.fan.takes y) (hx : u.fan.L ≤ x)
    (hxy : x ≤ y) (hp : u.swingInward h x y p ∈ hull c.B c.A h) :
    u.swingInward h x y p ∈ wall c.B c.A h (u.angle x) := by
  have hB := u.support_travel hy hx hxy
  obtain ⟨a,ha⟩ := u.chart.upper_pt x
  have hC : u.over '' hull c.B c.A h = hull u.chart.B u.chart.A h := by
    rw [hull,u.over_aff.join,u.chart_B,u.chart_A,hull]
    congr 1 <;> simp only [layer,image_image,u.over_lift]
  have he := mem_image_of_mem u.over hp
  change u.over (u.over (traveling u.fan u.chart.B h x y (u.over p))) ∈ _ at he
  rw [u.over_twice,hC] at he
  apply u.local_wall.mpr
  rw [swingInward,u.over_twice]
  exact traveling_in_wall u.fan hh hB ha he

theorem swingInward_anchor_original (hh : 0 < h) (hy : u.fan.takes y)
    (hp : p ∈ wall c.B c.A h (u.angle y))
    (hq : u.swingInward h u.fan.L y p ∈ hull c.B c.A h) :
    u.swingInward h u.fan.L y p = p := by
  let q := u.swingInward h u.fan.L y p
  have hQ : q ∈ wall c.B c.A h u.anchor := by
    have h := u.swingInward_support_section hh hy le_rfl hy.2.1.le hq
    rwa [u.at_left] at h
  have hEq := u.swingInward_at_anchor (h := h) (p := p) hy
  have hQ' : q ∈ c.source h (.bottom (normal u.anchor)) := by
    rwa [c.source_bottom h u.anchor_mem]
  have he := (native_inverse hh u.base_vertex hQ).trans hEq
  have equality := onPlane_injective hh _ _ _ he
  rw [← w.place_bottom h u.anchor_mem] at equality
  have e := (w.exact_identification (i := .bottom (normal u.anchor)) (j := .upper (u.angle y))
    hh ⟨_,u.anchor_mem,rfl⟩ (u.upper_triangle hy) hQ' hp equality).1
  exact e

theorem swingInward_event_original (hh : 0 < h) (hy : u.fan.takes y) (hx : u.fan.takes x)
    (hxy : x < y) (hp : p ∈ wall c.B c.A h (u.angle y))
    (hq : u.swingInward h x y p ∈ hull c.B c.A h) : u.swingInward h x y p = p := by
  let q := u.swingInward h x y p
  have hQ : q ∈ wall c.B c.A h (u.angle x) :=
    u.swingInward_support_section hh hy hx.2.1.le hxy.le hq
  have e : u.swingInward h x y p = u.swingInward h x x q :=
    (u.swingInward_native hh hx hQ).symm
  have e' := (u.swingInward_contacts hh x p q).mp e
  have he := congrArg u.atPoint e'
  rw [u.base_development hy,u.base_development hx] at he
  exact ((w.exact_identification (i := .upper (u.angle y)) (j := .upper (u.angle x))
    hh (u.upper_triangle hy) (u.upper_triangle hx) hp hQ he).1).symm

/-- At every comparison direction, including both types of event
where the supporting section grows from a rib to a facet, a contact
of the moving fan with the original solid is an original point. -/
theorem swingInward_preserves_original_contact (hh : 0 < h) (hy : u.fan.takes y)
    (hx : u.fan.L ≤ x) (hxy : x < y) (hp : p ∈ wall c.B c.A h (u.angle y))
    (hq : u.swingInward h x y p ∈ hull c.B c.A h) : u.swingInward h x y p = p := by
  rcases hx.eq_or_lt with e | hL
  · subst x
    exact u.swingInward_anchor_original hh hy hp hq
  by_cases hs : x ∈ u.fan.s
  · exact u.swingInward_event_original hh hy (u.fan.prior_arc hy hs hL hxy.le) hxy hp hq
  let U := u.fan.s.filter (fun i => x < i ∧ i ≤ y)
  have hU : U.Nonempty := ⟨y,Finset.mem_filter.mpr ⟨hy.1,hxy,le_rfl⟩⟩
  let z := U.min' hU
  obtain ⟨hz,hxz,hzy⟩ := Finset.mem_filter.mp (U.min'_mem hU)
  have htake : u.fan.takes z := u.fan.prior_arc hy hz (hL.trans hxz) hzy
  have hg (i) (hi : i ∈ u.fan.s) (hiz : i < z) : i ≤ x := by
    by_contra! h
    exact hiz.not_ge (U.min'_le _ (Finset.mem_filter.mpr ⟨hi,h,hiz.le.trans hzy⟩))
  have hbase : exposed u.chart.B x = {u.fan.b} :=
    Set.ext (u.pivot.inside _ ⟨hL,hxy.trans (u.travel_at hy).2⟩)
  have hcap : exposed u.chart.A x = {u.startVertex z} := by
    change exposed (Polygon.body u.fan.s u.fan.ℓ) x = _
    have e : exposed (Polygon.body u.fan.s u.fan.ℓ) x =
        segment ℝ (Polygon.before u.fan.s u.fan.ℓ x) (Assembly.afterVertex u.fan.s u.fan.ℓ x) :=
      Set.ext fun _ => u.fan.cap.face ⟨u.fan.start.trans_lt hL,
        hxy.le.trans ((u.fan.within hy).trans u.fan.stop)⟩
    rw [e,← Polygon.no_step hs,segment_same,startVertex,← Polygon.after_eq_before hxz hg]
  have hQ : u.inwardTrace h x y p ∈ hull c.B c.A h := by
    rwa [inwardTrace,ite_eq_right hxy.not_ge]
  have e := (u.inwardTrace_original_contact hh hx hxz hzy hy htake hbase hcap
    (u.support_at_start htake) hp hQ).1
  rwa [inwardTrace,ite_eq_right hxy.not_ge] at e

/-- An original point on two travel support planes stays fixed
as the moving direction varies anywhere between them. -/
theorem swingInward_fixed_between (hh : 0 < h) {z : ℝ}
    (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxz : x ≤ z) (hzy : z ≤ y)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hpx : p ∈ wall c.B c.A h (u.angle x)) :
    u.swingInward h z y p = p := by
  let b := u.fan.b
  have hB : Supports u.chart.B x b := u.support_travel hy hx (hxz.trans hzy)
  have hP := u.local_wall.mp hp
  have hX := u.local_wall.mp hpx
  obtain ⟨b',a,hb',ha,u₀,v,hu,hv,huv,e⟩ := mem_wall.mp hP
  have eB := (u.pivot_only hy b').mp hb'
  change b' = b at eB
  rw [eB] at e
  have hwidth : y-x < π := by linarith [u.fan.width,u.fan.within hy]
  by_cases hv' : v = 0
  · have eP : p = lift 0 u.o.b := by
      have e' : u.over p = lift 0 b := by
        simpa [hv',show u₀ = 1 by linarith] using e.symm
      have h := congrArg u.over e'
      simpa only [u.over_twice,u.over_lift,show b = u.atPoint u.o.b from rfl,u.point_twice] using h
    have hr : u.swingInward h z y (lift 0 u.o.b) = lift 0 u.o.b := by
      rw [swingInward,u.over_lift,traveling,planeDevelopment,native_zero,
        ← show u.fan.b = u.atPoint u.o.b from rfl,twist_center,
        onPlane_pivot,u.over_lift,show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
    rwa [eP]
  · have ht := wall_plane hh hX
    rw [← e,height_coord _ _ hh,FanMotion.support_eq hB,score,FanMotion.support_eq hB] at ht
    change proj x (u₀ • b + v • a) =
      proj x b + v * (FanMotion.support u.chart.A x-proj x b) at ht
    rw [proj_linear] at ht
    have hEq : proj x a = FanMotion.support u.chart.A x := by
      apply mul_left_cancel₀ hv'
      linear_combination ht - proj x b * huv
    have haX : Supports u.chart.A x a := by
      refine ⟨ha.1,fun d hd => ?_⟩
      rw [hEq]
      exact FanMotion.support_ge (Polygon.compact _ _) hd _
    have haZ : Supports u.chart.A z a := by
      rcases (hxz.trans hzy).eq_or_lt with eq | hx'
      · have e : z = y := hzy.antisymm (eq.symm ▸ hxz)
        rw [e]; exact ha
      · exact FanMotion.exposed_between haX ha hx' hwidth ⟨hxz,hzy⟩
    have hP' : u.over p ∈ segment ℝ (lift 0 b) (lift h a) := ⟨u₀,v,hu,hv,huv,e⟩
    have he := mem_image_of_mem u.over hP'
    rw [u.over_aff.segment,u.over_lift,u.over_lift,show b = u.atPoint u.o.b from rfl,
      u.point_twice,u.over_twice] at he
    exact u.swingInward_fixes_hinge hh hy (hx.trans hxz) hzy haZ ha he

/-- All contacts with a point stationary on the original solid
are nonincreasing over the entire inward sweep, rather than just
on each individual rotation interval. -/
theorem inwardTrace_solid_contacts (hh : 0 < h) (hy : u.fan.takes y)
    (hx : u.fan.L ≤ x) {z : ℝ} (hz : x ≤ z)
    (hp : p ∈ wall c.B c.A h (u.angle y)) {q : Space} (hq : q ∈ hull c.B c.A h)
    (he : u.inwardTrace h x y p = q) : u.inwardTrace h z y p = q := by
  rcases le_or_gt y z with hzy | hzy
  · rw [inwardTrace,ite_eq_left hzy]
    rcases le_or_gt y x with hx' | hx'
    · rwa [inwardTrace,ite_eq_left hx'] at he
    · rw [inwardTrace,ite_eq_right hx'.not_ge] at he
      exact (u.swingInward_preserves_original_contact hh hy hx hx' hp (he.symm ▸ hq)).symm.trans he
  · have hxy := hz.trans_lt hzy
    rw [inwardTrace,ite_eq_right hzy.not_ge]
    rw [inwardTrace,ite_eq_right hxy.not_ge] at he
    have hQ : u.swingInward h x y p ∈ hull c.B c.A h := he.symm ▸ hq
    have eq := u.swingInward_preserves_original_contact hh hy hx hxy hp hQ
    have hW := u.swingInward_support_section hh hy hx hxy.le hQ
    rw [eq] at hW
    exact (u.swingInward_fixed_between hh hy hx hz hzy.le hp hW).trans (eq.symm.trans he)

theorem inwardTrace_pair_contacts (hh : 0 < h) {z : ℝ} {q : Space}
    (hy : u.fan.takes y) (hz : u.fan.takes z)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (u.angle z))
    (hx : u.fan.L ≤ x) {t : ℝ} (ht : x ≤ t)
    (he : u.inwardTrace h x y p = u.inwardTrace h x z q) :
    u.inwardTrace h t y p = u.inwardTrace h t z q := by
  rcases le_or_gt y x with hyx | hyx
  · have h₁ := hyx.trans ht
    rw [inwardTrace,ite_eq_left hyx] at he
    rw [inwardTrace,ite_eq_left h₁]
    exact (u.inwardTrace_solid_contacts hh hz hx ht hq (in_hull hp) he.symm).symm
  · rcases le_or_gt z x with hzx | hzx
    · have h₂ := hzx.trans ht
      simp only [inwardTrace,ite_eq_left hzx] at he
      simp only [inwardTrace,ite_eq_left h₂]
      exact u.inwardTrace_solid_contacts hh hy hx ht hp (in_hull hq) he
    · have e := (u.inwardTrace_flat_pair hh hy hz hyx hzx p q).mp he
      have ep := (w.exact_identification (i := .upper (u.angle y)) (j := .upper (u.angle z))
        hh (u.upper_triangle hy) (u.upper_triangle hz) hp hq e).1
      rcases le_or_gt y t with hyt | hyt
      · rw [inwardTrace,ite_eq_left hyt]
        rcases le_or_gt z t with hzt | hzt
        · rw [inwardTrace,ite_eq_left hzt,ep]
        · rw [inwardTrace,ite_eq_right hzt.not_ge]
          exact ep.trans (u.swingInward_fixed_between hh hz hy.2.1.le hyt hzt.le hq (ep ▸ hp)).symm
      · rcases le_or_gt z t with hzt | hzt
        · rw [inwardTrace,ite_eq_right hyt.not_ge,inwardTrace,ite_eq_left hzt]
          exact (u.swingInward_fixed_between hh hy hz.2.1.le hzt hyt.le hp (ep.symm ▸ hq)).trans ep
        · exact (u.inwardTrace_flat_pair hh hy hz hyt hzt p q).mpr e

theorem swingInward_pivot : u.swingInward h x y (lift 0 u.o.b) = lift 0 u.o.b := by
  rw [swingInward,u.over_lift,traveling,planeDevelopment,native_zero,
    ← show u.fan.b = u.atPoint u.o.b from rfl,twist_center,
    onPlane_pivot,u.over_lift,show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]

theorem inwardTrace_pivot : u.inwardTrace h x y (lift 0 u.o.b) = lift 0 u.o.b := by
  by_cases h : y ≤ x
  · rw [inwardTrace,ite_eq_left h]
  · rw [inwardTrace,ite_eq_right h,u.swingInward_pivot]

theorem pivot_in_wall (hy : u.fan.takes y) :
    lift 0 u.o.b ∈ wall c.B c.A h (u.angle y) := by
  apply u.local_wall.mpr
  rw [u.over_lift]
  exact wall_low ((u.pivot_only hy _).mpr rfl) (u.support_at_start hy) _

theorem inwardTrace_table_contacts (hh : 0 < h) (hu : ¬u.leads) (hy : u.fan.takes y)
    (hx : u.fan.L ≤ x) {t : ℝ} (ht : x ≤ t)
    (hp : p ∈ wall c.B c.A h (u.angle y)) {q : Point}
    (hQ : q ∈ c.B ∨ (∃ z ∈ c.t, q ∈ c.home h z) ∨
      ∃ (v : Wing w) (z : ℝ), u ≠ v ∧ ¬v.wide ∧ v.fan.takes z ∧ q ∈ v.panel h z)
    (he : u.inwardTrace h x y p = lift 0 q) : u.inwardTrace h t y p = lift 0 q := by
  rcases le_or_gt y x with e | e
  · rw [inwardTrace,ite_eq_left (e.trans ht)]
    rwa [inwardTrace,ite_eq_left e] at he
  rw [inwardTrace,ite_eq_right e.not_ge] at he
  have hEq : (u.swingInward h x y p).1 = q := congrArg Prod.fst he
  have hZ : (u.swingInward h x y p).2 = 0 := congrArg Prod.snd he
  have hb : q = u.o.b := by
    by_contra hn
    have hw := u.swingInward_table hh hu hy hx e hp hZ (hEq.symm ▸ hn)
    rw [hEq] at hw
    rcases hQ with hB | ⟨z,hz,h⟩ | ⟨v,z,hne,hv,hz,h⟩
    · exact hw.off_base u hh hB
    · exact hw.avoids_home hh hz h
    · exact hw.avoids_other_fan u hh hne hv hz h
  rw [hb,← u.swingInward_pivot (h := h) (x := x) (y := y)] at he
  have hr := u.swingInward_rigid (x := x) hh hp (u.pivot_in_wall hy)
  rw [he,sub_self,show square 0 = 0 by simp [square,FanMotion.sq]] at hr
  rw [sub_eq_zero.mp (square_zero.mp hr.symm),u.inwardTrace_pivot,hb]

theorem onPlane_of_home (hh : 0 < h) {q : Point} (hq : q ∈ c.home h u.anchor) :
    onPlane h (score c.B c.A u.anchor) u.anchor u.o.b q ∈ hull c.B c.A h := by
  change q ∈ face c.B c.A h u.anchor at hq
  rw [← native_image c.B c.A hh] at hq
  obtain ⟨p,hp,rfl⟩ := hq
  rw [native_inverse hh u.base_vertex hp]
  exact in_hull hp

theorem settled_contact_other (hh : 0 < h) {v : Wing w} {z : ℝ} {q : Space}
    (hs : u.revSide ≠ v.revSide) (hn : normal u.anchor = normal v.anchor)
    (hy : u.fan.takes y) (hz : v.fan.takes z)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (v.angle z))
    (he : u.swingInward h u.fan.L y p = v.swingInward h v.fan.L z q) :
    u.swingInward h u.fan.L y p ∈ hull c.B c.A h := by
  have ep := u.swingInward_at_anchor (p := p) (h := h) hy
  have eq := v.swingInward_at_anchor (p := q) (h := h) hz
  rw [ep,eq,← same_normal_score c.B c.A hn,← onPlane_same_normal h _ hn] at he
  have hV := v.base_vertex
  have hV' : Supports c.B u.anchor v.o.b := Supports.change_normal hV hn.symm
  have hshift := onPlane_change_pivot h (score c.B c.A u.anchor) u.anchor v.o.b u.o.b
    (w.placeMap h (.upper (v.angle z)) q)
    ((u.base_vertex.2 _ hV'.1).antisymm (hV'.2 _ u.base_vertex.1))
  rw [hshift] at he
  have hpair := onPlane_injective hh _ _ _ he
  let o := w.placeMap h (.upper (u.angle y)) p
  have hP : o ∈ u.panel h y := by
    rw [← u.world_image hh hy,← w.place_upper h u hy]
    exact mem_image_of_mem _ hp
  have hQ : o ∈ v.panel h z := by
    rw [show o = w.placeMap h (.upper (v.angle z)) q from hpair,← v.world_image hh hz,
      ← w.place_upper h v hz]
    exact mem_image_of_mem _ hq
  by_cases hB : o ∈ c.B
  · have e := u.off_base hh hy hP hB
    rw [ep,show w.placeMap h (.upper (u.angle y)) p = u.o.b from e,onPlane_pivot]
    exact in_hull (wall_low u.base_vertex (c.upper_pt u.anchor).choose_spec _)
  · have hneq : u ≠ v := fun e => hs (congrArg (fun a : Wing w => a.revSide) e)
    have hm := (u.distinct_contact hh hy hP hz hQ hB hneq).1.native
    rw [ep]
    exact u.onPlane_of_home hh hm

theorem inwardTrace_opposing_contacts (hh : 0 < h) {v : Wing w} {z : ℝ} {q : Space}
    (hu : ¬u.leads) (hv : ¬v.leads) (hs : u.revSide ≠ v.revSide)
    (hn : normal u.anchor = normal v.anchor) (hy : u.fan.takes y) (hz : v.fan.takes z)
    (hx : u.fan.L ≤ x) {t : ℝ} (ht : x ≤ t)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (v.angle z))
    (he : u.inwardTrace h x y p = v.swingInward h v.fan.L z q) :
    u.inwardTrace h t y p = v.swingInward h v.fan.L z q := by
  rcases le_or_gt y x with eq | eq
  · rw [inwardTrace,ite_eq_left (eq.trans ht)]
    rwa [inwardTrace,ite_eq_left eq] at he
  have eh := he
  rw [inwardTrace,ite_eq_right eq.not_ge] at eh
  have hK : v.swingInward h v.fan.L z q ∈ hull c.B c.A h := by
    rw [← eh]
    rcases hx.eq_or_lt with eq₀ | eq₀
    · subst x
      exact u.settled_contact_other hh hs hn hy hz hp hq eh
    · exact u.inward_contact_other_fan hh hu hv hs hn hy hz eq₀ eq hp hq eh
  exact u.inwardTrace_solid_contacts hh hy hx ht hp hK he

end Prismatoid.Wing
