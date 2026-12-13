import PrismatoidHinge

/-!
Classify every point of an upper triangle. Away from its pivot
the point lies on the attachment rib of the first triangle, has a
location with normal in the assigned interval, or lies in the
sweep of the lid hinge in the exceptional case.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} (u : Wing w) {x h : ℝ} {p : Point}

structure Tether (h x : ℝ) (p : Point) : Prop where
  first : u.firstAt x
  endpt : u.leftEnd h x = u.attach h
  along : p ∈ segment ℝ u.o.b (u.attach h)
  native : p ∈ c.home h u.anchor
  tag : located c.B c.A h u.anchor p

def AssignedTo (h : ℝ) (p : Point) :=
  ∃ y, u.assigns y ∧ located c.B c.A h y p

structure Beyond (h : ℝ) (p : Point) : Prop where
  wide : u.wide
  angle : w.β h ≤ -(π/2)
  swept : Swept (w.lidAt h) p
  off : p ≠ (c.v h,0)

theorem on_home (h : ℝ) (hp : u.atPoint p ∈ segment ℝ u.fan.b (u.fan.attached h)) :
    p ∈ c.home h u.anchor := by
  have he : u.atPoint p ∈ u.chart.home h u.fan.L := attached_in (f := u.fan) u.first.1 hp
  rwa [u.at_home,u.member] at he

theorem tether (hh : 0 < h) (hx : u.fan.takes x) (hn : p ≠ u.o.b)
    (hf : u.firstAt x) (hp : u.atPoint p ∈ segment ℝ u.fan.b (u.fan.attached h)) :
    u.Tether h x p := by
  have he : u.fan.edgePoint h x = u.fan.attached h := u.fan.attached_place hh hx hf
  have hno : u.atPoint p ≠ u.fan.b :=
    fun e => hn (by simpa only [show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
      using congrArg u.atPoint e)
  refine ⟨hf,congrArg u.atPoint he,?_,u.on_home h hp,?_⟩
  · have hm := mem_image_of_mem u.atPoint hp
    rw [u.seg_image,show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice,u.point_twice] at hm
    exact hm
  · have hw := u.tag (u.fan.attached_location u.first.1 hp hno)
    change located c.B c.A h (u.angle (u.angle u.anchor)) p at hw
    rwa [angle_twice] at hw

theorem position (hh : 0 < h) (hx : u.fan.takes x) (hp : p ∈ u.panel h x)
    (hn : p ≠ u.o.b) :
    u.Tether h x p ∨ u.AssignedTo h p ∨ u.Beyond h p := by
  have hno : u.atPoint p ≠ u.fan.b :=
    fun e => hn (by simpa only [show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
      using congrArg u.atPoint e)
  have hcase : u.fan.fits h ∨ (u.wide ∧ w.β h ≤ -(π/2)) := by
    by_cases hw : u.wide
    · rcases le_or_gt (w.β h) (-(π/2)) with h | h
      · exact Or.inr ⟨hw,h⟩
      · exact Or.inl (u.wide_fits hh hw h)
    · exact Or.inl (u.fits hh hw)
  by_cases hr : ∀ t ∈ Ioc (0 : ℝ) 1,
      ¬Rays.Beyond u.fan.L (tip h u.fan.L u.fan.initial) (t • (u.atPoint p-u.fan.b))
  · rcases u.fan.classify_radial hh hx u.first.1 u.end_support (u.in_panel.mp hp) hno hr
      with ⟨ha,_,hf,_⟩ | ⟨y,hy,ht⟩
    · exact Or.inl (u.tether hh hx hn hf ha)
    · exact Or.inr (Or.inl ⟨u.angle y,by unfold assigns; rwa [angle_twice],u.tag ht⟩)
  push Not at hr
  obtain ⟨t,ht,hit⟩ := hr
  rcases hcase with hf | ⟨hw,ha⟩
  · exact (Rays.initial (u.fan.in_sector hh hx) (initial_polar hh _ _)
      (u.fan.progress hh hf hx) (radial_mem ((u.fan.triangle_iff hh hx).mp
      (u.in_panel.mp hp)) ht) hit).elim
  by_cases he : p = (c.v h,0)
  · refine Or.inl (u.tether hh hx hn ?_ ?_)
    · rw [u.wide_one hw hx]
      exact u.first_hinge hw.1
    · rw [(u.leading_frame hw.1).1,id_eq,u.leading_pin hw.1 h,he]
      exact right_mem_segment ℝ _ _
  exact Or.inr (Or.inr ⟨hw,ha,u.swept hh hw hx hp ht hit,he⟩)

theorem off_base (hh : 0 < h) (hx : u.fan.takes x) (hp : p ∈ u.panel h x)
    (hb : p ∈ c.B) : p = u.o.b := by
  by_contra hn
  rcases u.position hh hx hp hn with ha | ⟨_,_,ht⟩ | hw
  · exact ha.tag.outside hh hb
  · exact ht.outside hh hb
  · exact hw.swept.strict (w.roof hh).base hb

theorem base_vertex : Supports c.B u.anchor u.o.b := by
  unfold anchor
  split
  · exact u.o.pivot.last.1
  · exact u.o.pivot.first.1

variable {y : ℝ} {v : Wing w}

theorem Beyond.avoids_home {u : Wing w} (hw : u.Beyond h p) (hh : 0 < h)
    (hy : y ∈ c.t) : p ∉ c.home h y := by
  intro hp
  have hroot (h₀ : p ∈ c.home h 0) : False := hw.off (w.root_tip hh hw.wide.1.1.2 h₀
    (hw.swept.contact (w.root_clear hh) h₀))
  obtain ⟨hl,hr⟩ := c.base.list.range y hy
  rcases hl.eq_or_lt with hy₀ | hy₀
  · rw [← hy₀] at hp; exact hroot hp
  rcases hr.eq_or_lt with hy₁ | hy₁
  · rw [hy₁,Chart.home,face_end] at hp; exact hroot hp
  exact hw.swept.strict (w.strict_home hh hy ⟨hy₀,hy₁⟩) hp

theorem Beyond.avoids_panel {u : Wing w} (hw : u.Beyond h p) (hh : 0 < h)
    (hv : v ≠ u) (hy : v.fan.takes y) : p ∉ v.panel h y := by
  intro hp
  have hn : ¬v.wide := fun h => hv (v.wide_same u h hw.wide)
  have hz := hw.swept.contact (v.clear hh hn hy) hp
  exact hw.off (v.only_pin hh hn hy hp hz hw.wide.2.2 hw.wide.2.1 hw.angle)

theorem AssignedTo.avoids_home {u : Wing w} (hp : u.AssignedTo h p) (hh : 0 < h)
    (hy : y ∈ c.t) : p ∉ c.home h y := by
  obtain ⟨x,hx,ht⟩ := hp
  intro h
  rcases Native.classify h with hb | hw
  · exact ht.outside hh hb.1
  obtain ⟨hx₁,hx₂⟩ := u.inside hx
  obtain ⟨hy₁,hy₂⟩ := c.base.list.range _ hy
  have he := normal_unique (ht.unique hh hw) (by linarith) (by linarith)
  exact u.not_base hx (he.symm ▸ hy)

theorem AssignedTo.same {u : Wing w} (hp : u.AssignedTo h p) (hq : v.AssignedTo h p)
    (hh : 0 < h) : u = v := by
  obtain ⟨x,hx,ht⟩ := hp
  obtain ⟨y,hy,hv⟩ := hq
  obtain ⟨hx₁,hx₂⟩ := u.inside hx
  obtain ⟨hy₁,hy₂⟩ := v.inside hy
  have he := normal_unique (ht.unique hh hv) (by linarith) (by linarith)
  exact u.same v hx (he.symm ▸ hy)

theorem home_contact (hh : 0 < h) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) (hy : y ∈ c.t) (hy' : p ∈ c.home h y) (hb : p ∉ c.B) :
    u.Tether h x p ∧ normal u.anchor = normal y := by
  have hn : p ≠ u.o.b := fun he => hb (he.symm ▸ u.base_vertex.1)
  rcases u.position hh hx hp hn with ha | ha | ha
  · rcases Native.classify hy' with hm | hm
    · exact (hb hm.1).elim
    exact ⟨ha,ha.tag.unique hh hm⟩
  · exact (ha.avoids_home hh hy hy').elim
  · exact (ha.avoids_home hh hy hy').elim

theorem distinct_contact (hh : 0 < h) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) (hy : v.fan.takes y) (hy' : p ∈ v.panel h y)
    (hb : p ∉ c.B) (he : u ≠ v) :
    u.Tether h x p ∧ v.Tether h y p ∧ normal u.anchor = normal v.anchor := by
  have hn : p ≠ u.o.b := fun e => hb (e.symm ▸ u.base_vertex.1)
  have hn' : p ≠ v.o.b := fun e => hb (e.symm ▸ v.base_vertex.1)
  rcases u.position hh hx hp hn with ha | ha | ha
  · obtain ⟨ht,hm⟩ := v.home_contact hh hy hy' u.anchor_mem ha.native hb
    exact ⟨ha,ht,hm.symm⟩
  · rcases v.position hh hy hy' hn' with h | h | h
    · exact (ha.avoids_home hh v.anchor_mem h.native).elim
    · exact (he (ha.same h hh)).elim
    · exact (h.avoids_panel hh he hx hp).elim
  · exact (ha.avoids_panel hh he.symm hy hy').elim

theorem lid_contact (hh : 0 < h) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) (hz : p ∈ w.lidAt h) : p ∈ w.hingeAt h := by
  by_cases hw : u.wide
  · rw [u.wide_one hw hx] at hp
    exact u.hinge_separate hh hw.1 hp hz
  · exact (u.contact hh hw hx hp hz).2.1

end Prismatoid.Wing

