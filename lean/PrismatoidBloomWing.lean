import PrismatoidBloomTravel
import PrismatoidEmbedded
import PrismatoidFrontier

/-!
Transfer the moving-fan collision checks to the actual short
fans of the prescribed-base cut tree. Arc labels are measured
in the common footprint coordinates, even for a backward fan.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Events FanChain

variable {c : Chart} {w : Plan c} (u : Wing w)
variable {x y h : ℝ} {p : Space}

def swingInward (h x y : ℝ) (p : Space) : Space :=
  u.over (Bloom.traveling u.fan u.chart.B h x y (u.over p))

theorem swingInward_continuous (hh : 0 < h) (y : ℝ) :
    Continuous (fun z : ℝ × Space => u.swingInward h z.1 y z.2) := by
  have hc : Continuous u.over := Solid.Aff.continuous_space u.over_aff
  have ht := Bloom.traveling_continuous u.fan u.chart.B hh y
  change Continuous (u.over ∘ (fun z : ℝ × Space => Bloom.traveling u.fan u.chart.B h z.1 y z.2) ∘
    fun z : ℝ × Space => (z.1, u.over z.2))
  exact hc.comp (ht.comp (continuous_fst.prodMk (hc.comp continuous_snd)))

theorem swingInward_rigid (hh : 0 < h) {q : Space}
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (u.angle y)) :
    square (u.swingInward h x y p - u.swingInward h x y q) = square (p-q) := by
  rw [swingInward,swingInward,u.over_sq]
  exact (Bloom.traveling_rigid u.fan hh _ _ (u.local_wall.mp hp)
    (u.local_wall.mp hq)).trans (u.over_sq _ _)

theorem swingInward_native (hh : 0 < h) (hy : u.fan.takes y)
    (hp : p ∈ wall c.B c.A h (u.angle y)) :
    u.swingInward h y y p = p := by
  rw [swingInward,Bloom.traveling_native u.fan hh ((u.pivot_only hy _).mpr rfl)
    (u.local_wall.mp hp),u.over_twice]

theorem angle_is_assigned (hy : u.fan.takes y) (hx : u.fan.L ≤ x)
    {t : ℝ} (ht : t ∈ Ioc x y) : u.assigns (u.angle t) := by
  rw [assigns,angle_twice]
  refine ⟨hx.trans_lt ht.1,?_⟩
  rcases ht.2.eq_or_lt with he | he
  · exact he.symm ▸ hy.2.2
  · exact Or.inl (he.trans_le (u.fan.within hy))

theorem support_travel (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxy : x ≤ y) :
    Supports u.chart.B x u.fan.b := by
  rcases hx.eq_or_lt with he | he
  · exact he ▸ u.first.1
  · exact (u.pivot.inside _ ⟨he,hxy.trans_lt (u.travel_at hy).2⟩ _).mpr rfl

/-- Any contact with the table away from the base pivot has a
normal assigned to the moving fan. -/
theorem swingInward_table (hh : 0 < h) (hn : ¬u.leads)
    (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxy : x < y)
    (hp : p ∈ wall c.B c.A h (u.angle y))
    (hz : (u.swingInward h x y p).2 = 0) (hb : (u.swingInward h x y p).1 ≠ u.o.b) :
    u.AssignedTo h (u.swingInward h x y p).1 := by
  let q := Bloom.traveling u.fan u.chart.B h x y (u.over p)
  have hB : exposed u.chart.B y = {u.fan.b} := Set.ext (u.pivot_only hy)
  have hP : u.over p ∈ wall u.chart.B u.chart.A h y := u.local_wall.mp hp
  have hb' : q.1 ≠ u.fan.b := by
    intro e
    apply hb
    change u.atPoint q.1 = u.o.b
    rw [e,show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
  obtain ⟨t,ht,hl⟩ := Bloom.traveling_table_label u.fan hh hx hxy hy (u.regular hh hn hy).1
    (u.support_travel hy hx hxy.le) hB hP hz hb'
  refine ⟨u.angle t,u.angle_is_assigned hy hx ht,u.tag ?_⟩
  change located u.chart.B u.chart.A h t (u.atPoint (u.atPoint q.1))
  rw [u.point_twice]
  exact hl

theorem AssignedTo.off_base {q : Point} (hl : u.AssignedTo h q) (hh : 0 < h) : q ∉ c.B := by
  obtain ⟨_,_,h⟩ := hl
  exact h.outside hh

theorem AssignedTo.avoids_other_fan {v : Wing w} {q : Point} (hl : u.AssignedTo h q)
    (hh : 0 < h) (he : u ≠ v) (hv : ¬v.wide) (hy : v.fan.takes y) :
    q ∉ v.panel h y := by
  intro hq
  have hB := hl.off_base u hh
  have hn : q ≠ v.o.b := fun e => hB (e.symm ▸ v.base_vertex.1)
  rcases v.position hh hy hq hn with h | h | h
  · exact (hl.avoids_home hh v.anchor_mem) h.native
  · exact he (hl.same h hh)
  · exact hv h.wide

/-- A completed ordinary petal on the table can meet an inward
fan only at its base pivot, away from the event where the next
triangle first becomes part of the flat tail. -/
theorem swingInward_avoids_completed (hh : 0 < h) (hn : ¬u.leads)
    (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxy : x < y)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hz : (u.swingInward h x y p).2 = 0)
    {v : Wing w} (hv : ¬v.wide) (hv' : u ≠ v) {z : ℝ} (hz' : v.fan.takes z)
    (hc : (u.swingInward h x y p).1 ∈ v.panel h z) : (u.swingInward h x y p).1 = u.o.b := by
  by_contra he
  exact (u.swingInward_table hh hn hy hx hxy hp hz he).avoids_other_fan u hh hv' hv hz' hc

/-- The sweep exposes a face to the already flattened tail when
the comparison direction reaches that face. Before then the face
retains its original pose. Time in this chart runs backwards. -/
def inwardTrace (h x y : ℝ) (p : Space) : Space :=
  if y ≤ x then p else u.swingInward h x y p

theorem inwardTrace_continuous (hh : 0 < h) (hy : u.fan.takes y)
    (hW : IsClosed (wall c.B c.A h (u.angle y))) :
    ContinuousOn (fun z : ℝ × Space => u.inwardTrace h z.1 y z.2)
      (univ ×ˢ wall c.B c.A h (u.angle y)) := by
  let W := wall c.B c.A h (u.angle y)
  let L : Set (ℝ × Space) := Iic y ×ˢ W
  let R : Set (ℝ × Space) := Ici y ×ˢ W
  have hl := (u.swingInward_continuous hh y).continuousOn (s := L)
  have hr := continuous_snd.continuousOn (s := R)
  have hl' := hl.congr (fun z (hz : z ∈ L) => show
      u.inwardTrace h z.1 y z.2 = u.swingInward h z.1 y z.2 by
    have hz' : z.1 ≤ y := hz.1
    rcases hz'.eq_or_lt with e | e
    · rw [e,inwardTrace,ite_eq_left le_rfl,u.swingInward_native hh hy hz.2]
    · rw [inwardTrace,ite_eq_right e.not_ge])
  have hr' := hr.congr (fun z (hz : z ∈ R) => show
      u.inwardTrace h z.1 y z.2 = z.2 by
    rw [inwardTrace,ite_eq_left (show y ≤ z.1 from hz.1)])
  apply (hl'.union_of_isClosed hr' (isClosed_Iic.prod hW) (isClosed_Ici.prod hW)).mono
  intro z hz
  rcases le_or_gt z.1 y with e | e
  · exact Or.inl ⟨e,hz.2⟩
  · exact Or.inr ⟨e.le,hz.2⟩

theorem inwardTrace_rigid (hh : 0 < h) {q : Space}
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (u.angle y)) :
    square (u.inwardTrace h x y p - u.inwardTrace h x y q) = square (p-q) := by
  by_cases he : y ≤ x
  · simp only [inwardTrace,ite_eq_left he]
  · simpa only [inwardTrace,ite_eq_right he] using u.swingInward_rigid (x := x) hh hp hq

theorem swingInward_contacts (hh : 0 < h) (z : ℝ) (p q : Space) :
    u.swingInward h x y p = u.swingInward h x z q ↔
      Bloom.planeDevelopment u.fan u.chart.B h u.fan.L y (u.over p) =
        Bloom.planeDevelopment u.fan u.chart.B h u.fan.L z (u.over q) := by
  have hinj : Function.Injective u.over := fun a b he => by
    have he' := congrArg u.over he
    rwa [u.over_twice,u.over_twice] at he'
  rw [swingInward,swingInward,hinj.eq_iff,Bloom.traveling_contacts u.fan hh]

theorem base_development (hy : u.fan.takes y) (p : Space) :
    u.atPoint (Bloom.planeDevelopment u.fan u.chart.B h u.fan.L y (u.over p)) =
      w.placeMap h (.upper (u.angle y)) p := by
  rw [w.place_upper h u hy]
  simp only [worldMap,fanMap,Function.comp_apply,Bloom.planeDevelopment,
    Fan.γ,ite_eq_right (not_le.mpr hy.2.1)]
  rfl

theorem inwardTrace_flat_pair (hh : 0 < h) {z : ℝ} (hy : u.fan.takes y) (hz : u.fan.takes z)
    (hx : x < y) (hx' : x < z) (p q : Space) :
    u.inwardTrace h x y p = u.inwardTrace h x z q ↔
      w.placeMap h (.upper (u.angle y)) p = w.placeMap h (.upper (u.angle z)) q := by
  simp only [inwardTrace,ite_eq_right hx.not_ge,ite_eq_right hx'.not_ge]
  rw [u.swingInward_contacts hh,← u.base_development hy,← u.base_development hz]
  exact ⟨congrArg u.atPoint,fun he => by
    have h := congrArg u.atPoint he
    rwa [u.point_twice,u.point_twice] at h⟩

/-- A rib with the same upper support at the moving direction
and at the original face is fixed throughout that rotation. -/
theorem swingInward_fixes_hinge (hh : 0 < h) (hy : u.fan.takes y) (hl : u.fan.L ≤ x)
    (hx : x ≤ y) {a : Point} (ha : Supports u.chart.A x a) (ha' : Supports u.chart.A y a)
    (hp : p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint a))) :
    u.swingInward h x y p = p := by
  have hP := mem_image_of_mem u.over hp
  rw [u.over_aff.segment,u.over_lift,u.over_lift,u.point_twice] at hP
  rw [swingInward,Bloom.traveling_fix_rib u.fan hh hx (by linarith [u.fan.width,u.fan.within hy])
    ((u.pivot_only hy _).mpr rfl) ha ha' hP,u.over_twice]

theorem support_before_sweep (hy : u.fan.takes y) (hx : u.fan.L ≤ x)
    (hxy : x < y) (hg : ∀ i ∈ u.fan.s, i < y → i ≤ x) :
    Supports u.chart.A x (u.startVertex y) := by
  rw [startVertex,← Polygon.after_eq_before hxy hg]
  have he := orig_support (u.fan.outgoing hx (hxy.le.trans (u.fan.within hy))).1
  change Supports u.chart.A x (u.fan.b + (Assembly.afterVertex u.fan.s u.fan.ℓ x-u.fan.b)) at he
  rwa [add_sub_cancel] at he

theorem support_at_start (hy : u.fan.takes y) : Supports u.chart.A y (u.startVertex y) := by
  change u.startVertex y ∈ exposed u.chart.A y
  rw [u.segment_top hy]
  exact left_mem_segment _ _ _

theorem inwardTrace_hinge (hh : 0 < h) {l r : ℝ} (hf : u.Follows r l)
    (hp : p ∈ wall c.B c.A h (u.angle l) ∩ wall c.B c.A h (u.angle r)) :
    u.inwardTrace h x l p = u.inwardTrace h x r p := by
  rcases lt_or_ge x l with hl | hl
  · exact (u.inwardTrace_flat_pair hh hf.prev hf.next hl (hl.trans hf.order) p p).mpr
      ((u.next_seam hh hf).2.1 ⟨hp.2,hp.1⟩).symm
  · rcases lt_or_ge x r with hr | hr
    · simp only [inwardTrace,ite_eq_left hl,ite_eq_right hr.not_ge]
      have hseg := u.common_wall hh hf.next hf.prev.2.1.le hf.order hf.gap
      have hP : p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint (u.startVertex r))) := by
        rw [← hseg]
        exact ⟨hp.2,hp.1⟩
      have hL := hf.prev.2.1.le.trans hl
      have hg (i) (hi : i ∈ u.fan.s) (hr' : i < r) : i ≤ x := (hf.gap i hi hr').trans hl
      exact (u.swingInward_fixes_hinge hh hf.next hL hr.le
        (u.support_before_sweep hf.next hL hr hg) (u.support_at_start hf.next) hP).symm
    · simp only [inwardTrace,ite_eq_left hl,ite_eq_left hr]

theorem inwardTrace_first_hinge (hh : 0 < h) (hy : u.fan.takes y) (hf : u.firstAt y)
    (hl : u.fan.L ≤ x) (hp : p ∈ wall c.B c.A h u.anchor ∩ wall c.B c.A h (u.angle y)) :
    u.inwardTrace h x y p = p := by
  rcases lt_or_ge x y with he | he
  · have hs := u.common_wall hh hy le_rfl hy.2.1 hf
    rw [u.at_left] at hs
    have hP : p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint (u.startVertex y))) := by
      rw [← hs]
      exact ⟨hp.2,hp.1⟩
    rw [inwardTrace,ite_eq_right he.not_ge]
    exact u.swingInward_fixes_hinge hh hy hl he.le
      (u.support_before_sweep hy hl he (fun z hz hez => (hf z hz hez).trans hl))
      (u.support_at_start hy) hP
  · rw [inwardTrace,ite_eq_left he]

/-- A contact with the solid in the open interval of a fan
rotation is an original point on its fixed hinge. Here `z` is
the first face of the tail. The two singleton supports are
the section of the solid between consecutive face normals. -/
theorem inwardTrace_original_contact (hh : 0 < h) {z : ℝ} {a : Point}
    (hx : u.fan.L ≤ x) (hxz : x < z) (hzy : z ≤ y)
    (hy : u.fan.takes y) (hz : u.fan.takes z)
    (hb : exposed u.chart.B x = {u.fan.b}) (ha : exposed u.chart.A x = {a})
    (ha' : Supports u.chart.A z a)
    (hp : p ∈ wall c.B c.A h (u.angle y))
    (hq : u.inwardTrace h x y p ∈ hull c.B c.A h) :
    u.inwardTrace h x y p = p ∧
      p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint a)) := by
  have hxy : x < y := hxz.trans_le hzy
  rw [inwardTrace,ite_eq_right hxy.not_ge] at hq ⊢
  let q := u.swingInward h x y p
  have hC : u.over '' hull c.B c.A h = hull u.chart.B u.chart.A h := by
    rw [hull,u.over_aff.join,u.chart_B,u.chart_A]
    simp only [layer,image_image,u.over_lift]
    rw [hull,layer,layer,image_image,image_image]
  have hq' : Bloom.traveling u.fan u.chart.B h x y (u.over p) ∈
      hull u.chart.B u.chart.A h := by
    rw [← hC,← u.over_twice (Bloom.traveling u.fan u.chart.B h x y (u.over p))]
    exact mem_image_of_mem _ hq
  have hseg := Bloom.traveling_hull_contact u.fan hh hb ha hq'
  have hQ : q ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint a)) := by
    have hm := mem_image_of_mem u.over hseg
    rw [u.over_aff.segment,u.over_lift,u.over_lift,show u.fan.b = u.atPoint u.o.b from rfl,
      u.point_twice] at hm
    exact hm
  have hs : Supports u.chart.A x a := show a ∈ exposed _ _ by rw [ha]; exact mem_singleton _
  have hfixed := u.swingInward_fixes_hinge hh hz hx hxz.le hs ha' hQ
  have hQ' : q ∈ wall c.B c.A h (u.angle z) := by
    apply u.local_wall.mpr
    have hp' := mem_image_of_mem u.over hQ
    rw [u.over_aff.segment,u.over_lift,u.over_lift,u.point_twice] at hp'
    exact mem_wall.mpr ⟨_,_,(u.pivot_only hz _).mpr rfl,ha',hp'⟩
  have eq : u.inwardTrace h x y p = u.inwardTrace h x z q := by
    rw [inwardTrace,ite_eq_right hxy.not_ge,inwardTrace,ite_eq_right hxz.not_ge,hfixed]
  have e := (u.inwardTrace_flat_pair hh hy hz hxy hxz p q).mp eq
  have ep := (w.exact_identification (i := .upper (u.angle y)) (j := .upper (u.angle z))
    hh (u.upper_triangle hy) (u.upper_triangle hz) hp hQ' e).1
  exact ⟨ep.symm,ep.symm ▸ hQ⟩

end Prismatoid.Wing
