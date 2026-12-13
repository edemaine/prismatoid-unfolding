import PrismatoidBloomWing

/-!
Both fans on a bottom face use the same supporting plane after
their inward sweeps. Express that plane in either fan's travel
coordinates, with the tangential coordinate reversed for the
opposite fan.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Native

theorem mirror_sub (k : ℝ) (a b : Point) : mirror k a - mirror k b = mirror 0 (a-b) := by
  ext <;> simp [mirror]

theorem onPlane_flip (h g x k : ℝ) (b p : Point) :
    onPlane h g (back x) (mirror k b) (mirror k p) =
      (mirror k (onPlane h g x b p).1,(onPlane h g x b p).2) := by
  simp only [onPlane,mirror_sub,projection,tangent_projection,zero_mul,sub_zero,zero_sub]
  ext <;> simp [mirror,frame,back_cos,back_sin]
  ring

theorem onPlane_horizontal (h g x : ℝ) (b p : Point) :
    (onPlane h g x b p).1 = p + frame x ((g / H h g - 1) * proj x (p-b)) 0 := by
  let u := proj x (p-b)
  let v := tangent x (p-b)
  change b + frame x (g / H h g * u) v = p + frame x ((g / H h g-1)*u) 0
  calc
    _ = (b + frame x u v) + frame x ((g / H h g-1)*u) 0 := by
      ext <;> simp only [frame,Prod.fst_add,Prod.snd_add] <;> ring
    _ = _ := by rw [show frame x u v = p-b from point_frame _ _,add_sub_cancel]

theorem onPlane_change_pivot (h g x : ℝ) (b c p : Point) (he : proj x b = proj x c) :
    onPlane h g x b p = onPlane h g x c p := by
  apply Prod.ext
  · rw [onPlane_horizontal,onPlane_horizontal,proj_sub,proj_sub,he]
  · change h / H h g * proj x (p-b) = h / H h g * proj x (p-c)
    rw [proj_sub,proj_sub,he]

theorem same_normal_proj {x y : ℝ} (he : normal x = normal y) (p : Point) :
    proj x p = proj y p := by
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  simp only [normal,frame,one_mul,zero_mul,sub_zero,add_zero] at hc hs
  simp only [proj,hc,hs]

theorem same_normal_tangent {x y : ℝ} (he : normal x = normal y) (p : Point) :
    tangent x p = tangent y p := by
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  simp only [normal,frame,one_mul,zero_mul,sub_zero,add_zero] at hc hs
  simp only [tangent,proj,cos_add_pi_div_two,sin_add_pi_div_two,hc,hs]

theorem onPlane_same_normal (h g : ℝ) {x y : ℝ} (he : normal x = normal y) (b p : Point) :
    onPlane h g x b p = onPlane h g y b p := by
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  simp only [normal,frame,one_mul,zero_mul,sub_zero,add_zero] at hc hs
  simp only [onPlane,same_normal_proj he,same_normal_tangent he,frame,hc,hs]

theorem same_normal_score (B A : Set Point) {x y : ℝ} (he : normal x = normal y) :
    score B A x = score B A y := by
  have hfun : proj x = proj y := funext (same_normal_proj he)
  simp only [score,FanMotion.support,hfun]

end Prismatoid.Bloom

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events FanChain Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w)
variable {h x y : ℝ} {p : Space}

theorem tangent_atPoint_diff (p q : Point) :
    tangent u.fan.L (u.atPoint p-u.atPoint q) = u.sign (tangent u.anchor (p-q)) := by
  have he : u.fan.L = u.angle u.anchor := rfl
  rw [he]
  unfold atPoint angle sign
  cases e : u.revSide
  · rfl
  · simp only [ite_true,Chart.swap,mirror_sub,tangent_projection,zero_mul,zero_sub]

theorem local_score_anchor :
    score u.chart.B u.chart.A u.fan.L = score c.B c.A u.anchor := by
  have he : u.fan.L = u.angle u.anchor := rfl
  rw [he]
  obtain ⟨b,hb⟩ := c.base_pt u.anchor
  obtain ⟨a,ha⟩ := c.upper_pt u.anchor
  unfold chart angle
  cases e : u.revSide
  · rfl
  · simpa only [ite_true,Chart.flip_B,Chart.flip_A,Chart.swap] using Reversal.score_eq c.k hb ha

/-- At the end of the inward sweep the fan is the prescribed
planar development placed back in the native bottom plane. -/
theorem swingInward_at_anchor (hy : u.fan.takes y) :
    u.swingInward h u.fan.L y p =
      onPlane h (score c.B c.A u.anchor) u.anchor u.o.b
        (w.placeMap h (.upper (u.angle y)) p) := by
  have he : u.fan.L = u.angle u.anchor := rfl
  have hscore : FanMotion.support u.fan.upper u.fan.L = score c.B c.A u.anchor :=
    (support_relative u.fan u.first.1).trans u.local_score_anchor
  rw [swingInward,traveling,hscore,← u.base_development hy]
  let q := planeDevelopment u.fan u.chart.B h u.fan.L y (u.over p)
  change u.over (onPlane h (score c.B c.A u.anchor) u.fan.L u.fan.b q) =
    onPlane h (score c.B c.A u.anchor) u.anchor u.o.b (u.atPoint q)
  rw [he,show u.fan.b = u.atPoint u.o.b from rfl]
  unfold over angle atPoint
  cases e : u.revSide
  · rfl
  · change (mirror c.k (onPlane h (score c.B c.A u.anchor) (back u.anchor)
        (mirror c.k u.o.b) q).1,
      (onPlane h (score c.B c.A u.anchor) (back u.anchor) (mirror c.k u.o.b) q).2) = _
    have hq : q = mirror c.k (mirror c.k q) := (twice _ _).symm
    conv_lhs => rw [hq]
    rw [onPlane_flip,twice]
    rfl

theorem opposing_tangent {v : Wing w} (hs : u.revSide ≠ v.revSide)
    (hn : normal u.anchor = normal v.anchor) (p q : Point) :
    tangent u.fan.L (u.atPoint p-u.atPoint q) =
      -tangent v.fan.L (v.atPoint p-v.atPoint q) := by
  rw [u.tangent_atPoint_diff,v.tangent_atPoint_diff,same_normal_tangent hn]
  unfold sign
  cases hu : u.revSide <;> cases hv : v.revSide <;> simp_all

theorem placed_below_own_side (hh : 0 < h) (hn : ¬u.leads) (hy : u.fan.takes y)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hz : (u.swingInward h u.fan.L y p).2 ≤ 0) :
    0 ≤ tangent u.fan.L (u.atPoint (u.swingInward h u.fan.L y p).1-u.fan.b) := by
  let r := restart u.fan u.fan.L y le_rfl hy.2.1 (u.fan.within hy)
  let q := planeDevelopment u.fan u.chart.B h u.fan.L y (u.over p)
  have hq : q ∈ r.triangleAt h y := by
    rw [show r = restart u.fan u.fan.L y le_rfl hy.2.1 (u.fan.within hy) from rfl,
      ← planeDevelopment_image u.fan hh le_rfl hy.2.1 hy (Set.ext (u.pivot_only hy))]
    exact mem_image_of_mem _ (u.local_wall.mp hp)
  have hr : r.takes y := restart_takes u.fan le_rfl hy.2.1 (u.fan.within hy) hy.1
  have he : (u.atPoint (u.swingInward h u.fan.L y p).1,(u.swingInward h u.fan.L y p).2) =
      fanInSpace r h q := by
    have ht : FanMotion.support u.fan.upper u.fan.L = proj r.L r.initial :=
      show FanMotion.support r.upper r.L = _ from FanMotion.support_eq r.initial_support.1
    change u.over (u.swingInward h u.fan.L y p) = _
    rw [swingInward,u.over_twice,traveling,ht]
    rfl
  have hs : (fanInSpace r h q).2 ≤ 0 := congrArg Prod.snd he ▸ hz
  change 0 ≤ tangent r.L (u.atPoint (u.swingInward h u.fan.L y p).1-r.b)
  have eqPos : u.atPoint (u.swingInward h u.fan.L y p).1 = (fanInSpace r h q).1 :=
    congrArg Prod.fst he
  rw [eqPos]
  by_cases eq : q = r.b
  · rw [eq,fanInSpace,onPlane_pivot]
    simp [lift,tangent,proj]
  · exact (fan_below_tangent hh le_rfl (u.regular hh hn hy).1 hr hq eq hs).le

theorem over_plane_embedding (g : ℝ) (b p : Point) :
    u.over (onPlane h g u.anchor b p) =
      onPlane h g u.fan.L (u.atPoint b) (u.atPoint p) := by
  have he : u.fan.L = u.angle u.anchor := rfl
  rw [he]
  unfold over angle atPoint
  cases e : u.revSide
  · rfl
  · exact (onPlane_flip h g u.anchor c.k b p).symm

theorem Supports.change_normal {A : Set Point} {q : Point} {x y : ℝ}
    (hs : Supports A x q) (hn : normal x = normal y) : Supports A y q := by
  refine ⟨hs.1,fun r hr => ?_⟩
  simpa only [same_normal_proj hn] using hs.2 r hr

theorem neighbor_support_in_frame {v : Wing w} (hn : normal u.anchor = normal v.anchor) :
    Supports u.chart.B u.fan.L (u.atPoint v.o.b) := by
  rw [u.chart_B]
  apply (u.over_support c.B).mpr
  rw [u.at_left,u.point_twice]
  exact Supports.change_normal v.base_vertex hn.symm

theorem other_fan_in_bottom_plane {v : Wing w} {z : ℝ} {q : Space}
    (hn : normal u.anchor = normal v.anchor) (hz : v.fan.takes z) :
    ∃ a, u.over (v.swingInward h v.fan.L z q) =
      onPlane h (score u.chart.B u.chart.A u.fan.L) u.fan.L u.fan.b a := by
  refine ⟨u.atPoint (w.placeMap h (.upper (v.angle z)) q),?_⟩
  rw [v.swingInward_at_anchor hz,← same_normal_score c.B c.A hn,
    ← onPlane_same_normal h _ hn,u.over_plane_embedding, u.local_score_anchor]
  apply onPlane_change_pivot
  exact ((u.first.1.2 _ (u.neighbor_support_in_frame hn).1).antisymm
    ((u.neighbor_support_in_frame hn).2 _ u.first.1.1))

theorem other_fan_side_below {v : Wing w} {z : ℝ} {q : Space}
    (hh : 0 < h) (hv : ¬v.leads) (hs : u.revSide ≠ v.revSide)
    (hn : normal u.anchor = normal v.anchor) (hz : v.fan.takes z)
    (hq : q ∈ wall c.B c.A h (v.angle z))
    (hZ : (v.swingInward h v.fan.L z q).2 ≤ 0) :
    tangent u.fan.L ((u.over (v.swingInward h v.fan.L z q)).1-u.fan.b) ≤ 0 := by
  let Q := (v.swingInward h v.fan.L z q).1
  have hu : tangent u.fan.L (u.atPoint Q-u.atPoint v.o.b) ≤ 0 := by
    rw [u.opposing_tangent hs hn]
    exact neg_nonpos.mpr (v.placed_below_own_side hh hv hz hq hZ)
  have hv' : tangent u.fan.L (u.atPoint v.o.b-u.fan.b) ≤ 0 := by
    rw [tangent_sub]
    exact sub_nonpos.mpr (u.first.2 _ (u.neighbor_support_in_frame hn))
  change tangent u.fan.L (u.atPoint Q-u.fan.b) ≤ 0
  rw [← sub_add_sub_cancel (u.atPoint Q) (u.atPoint v.o.b) u.fan.b,tangent_plus]
  exact add_nonpos hu hv'

/-- If a triangle rotating inward meets the other, already flat
fan, it is at the hinge. This statement is in the actual chart of
the prescribed-base construction and uses its short-fan bounds. -/
theorem inward_contact_other_fan {v : Wing w} {z : ℝ} {q : Space}
    (hh : 0 < h) (hu : ¬u.leads) (hv : ¬v.leads)
    (hs : u.revSide ≠ v.revSide) (hn : normal u.anchor = normal v.anchor)
    (hy : u.fan.takes y) (hz : v.fan.takes z) (hx : u.fan.L < x) (hxy : x < y)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (v.angle z))
    (he : u.swingInward h x y p = v.swingInward h v.fan.L z q) :
    u.swingInward h x y p ∈ hull c.B c.A h := by
  let r := restart u.fan x y hx.le hxy (u.fan.within hy)
  let Q := planeDevelopment u.fan u.chart.B h x y (u.over p)
  let D := u.over (v.swingInward h v.fan.L z q)
  let g₀ := score u.chart.B u.chart.A u.fan.L
  have ht : FanMotion.support u.fan.upper x = proj r.L r.initial :=
    show FanMotion.support r.upper r.L = _ from FanMotion.support_eq r.initial_support.1
  have hEq : u.over (u.swingInward h x y p) = fanInSpace r h Q := by
    rw [swingInward,u.over_twice,traveling,ht]
    rfl
  have hd : fanInSpace r h Q = D := hEq.symm.trans (congrArg u.over he)
  by_cases haxis : Q-r.b ∈ rib (tip h r.L r.initial)
  · let a := Assembly.afterVertex u.fan.s u.fan.ℓ x
    have he' : r.initial = a-u.fan.b := rfl
    have htip : tip h r.L r.initial =
        frame x (H h (proj x (a-u.fan.b))) (tangent x (a-u.fan.b)) := by
      change tip h x r.initial = _
      rw [he',← tip_normal h x (a-u.fan.b),← tip_tangent h x (a-u.fan.b),point_frame]
    have hseg : Q ∈ segment ℝ r.b (r.b + tip h r.L r.initial) := by
      rw [← rib_eq,add_sub_cancel_left]
      exact haxis
    have heq : fanInSpace r h Q ∈ segment ℝ (lift 0 u.fan.b) (lift h a) := by
      have hw := mem_image_of_mem (onPlane h (proj r.L r.initial) r.L r.b) hseg
      rw [(onPlane_affine _ _ _ _).segment,onPlane_pivot,htip,
        show r.L = x from rfl,show r.b = u.fan.b from rfl,he'] at hw
      rw [onPlane_rib hh (a := a) (b := u.fan.b) rfl] at hw
      exact hw
    have hP := mem_image_of_mem u.over heq
    rw [u.over_aff.segment,u.over_lift,u.over_lift,show u.fan.b = u.atPoint u.o.b from rfl,
      u.point_twice,← hEq,u.over_twice] at hP
    have hAx : Supports u.chart.A x a := by
      have h := orig_support r.initial_support.1
      change Supports u.chart.A x (u.fan.b + (a-u.fan.b)) at h
      rwa [add_sub_cancel] at h
    have hB := u.support_travel hy hx.le hxy.le
    rw [u.chart_A,u.over_support _] at hAx
    rw [u.chart_B,u.over_support _] at hB
    rw [show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice] at hB
    exact in_hull (mem_wall.mpr ⟨_,_,hB,hAx,hP⟩)
  · exfalso
    have hQ : Q ∈ r.triangleAt h y := by
      rw [show r = restart u.fan x y hx.le hxy (u.fan.within hy) from rfl,
        ← planeDevelopment_image u.fan hh hx.le hxy hy (Set.ext (u.pivot_only hy))]
      exact mem_image_of_mem _ (u.local_wall.mp hp)
    have hr : r.takes y := restart_takes u.fan hx.le hxy (u.fan.within hy) hy.1
    have hproj : proj u.fan.L r.initial ≤ g₀ := by
      change proj u.fan.L r.initial ≤ score u.chart.B (Polygon.body u.fan.s u.fan.ℓ) u.fan.L
      rw [← support_relative u.fan u.first.1]
      exact FanMotion.support_ge u.fan.compact r.initial_support.1.1 u.fan.L
    obtain ⟨a,ha⟩ := u.other_fan_in_bottom_plane (h := h) (q := q) hn hz
    have ha' : proj u.fan.L (D.1-r.b) = D.2/h*g₀ := by
      change proj u.fan.L ((u.over (v.swingInward h v.fan.L z q)).1-u.fan.b) = _
      rw [show D = u.over (v.swingInward h v.fan.L z q) from rfl,ha]
      simpa only [g₀,mul_comm (score u.chart.B u.chart.A u.fan.L)] using
        (onPlane_equation (g := g₀) (x := u.fan.L) (b := u.fan.b) (p := a) hh)
    have hside : D.2 ≤ 0 → tangent u.fan.L (D.1-r.b) ≤ 0 :=
      u.other_fan_side_below hh hv hs hn hz hq
    have hc := fan_clears_predecessor_patch (K := {D}) hh
      (show u.fan.L < r.L from hx) (u.regular hh hu hy).1 hproj hr hQ haxis
      (fun _ he => mem_singleton_iff.mp he ▸ ha')
      (fun _ he => mem_singleton_iff.mp he ▸ hside)
    exact hc (mem_singleton_iff.mpr hd)

end Prismatoid.Wing
