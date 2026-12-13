import PrismatoidTree

/-!
All pairwise contacts are identified by the chosen tree of hinges.
This checks boundary points as well as relative interiors, including
coincidences of several faces at a corner.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} {x y h : ℝ} {p : Point}
variable {i j : FaceId} {S T : Patch} {u v : Wing w}

theorem fan_corner (h : ℝ) (hx : u.fan.takes x) :
    w.Joined h u.o.b (.upper (u.angle x)) .base := by
  apply u.along_path (fun y => w.Joined h u.o.b (.upper (u.angle y)) .base) _ _ hx
  · intro y hy hf
    exact .trans (.hinge (.start u y hy hf) (u.pivot_on y h))
      (.hinge (.bottom _ u.anchor_mem) u.base_vertex)
  · intro y z hf ih
    exact .trans (.hinge (.next u z y hf) (u.pivot_on y h)) ih

theorem Side.base_contact (hs : w.Side i S) (hh : 0 < h) (hp : p ∈ S h) (hb : p ∈ c.B) :
    w.Joined h p i .base := by
  cases hs with
  | home x hx => exact .hinge (.bottom x hx) (Native.base_contact hh hp hb)
  | fan u x hx =>
    rw [u.off_base hh hx hp hb]
    exact fan_corner h hx

theorem same_fan (hh : 0 < h) (hx : u.fan.takes x) (hp : p ∈ u.panel h x)
    (hy : u.fan.takes y) (hp' : p ∈ u.panel h y) (hb : p ∉ c.B) :
    w.Joined h p (.upper (u.angle x)) (.upper (u.angle y)) := by
  have hn : p ≠ u.o.b := fun he => hb (he.symm ▸ u.base_vertex.1)
  rcases lt_trichotomy x y with ho | ho | ho
  · obtain ⟨hf,he⟩ := u.linked_rib hh hx hy ho hp hp' hn
    exact .symm (.hinge (.next u x y hf) he)
  · rw [ho]
    exact .same _
  · obtain ⟨hf,he⟩ := u.linked_rib hh hy hx ho hp' hp hn
    exact .hinge (.next u y x hf) he

theorem fans (hh : 0 < h) (hx : u.fan.takes x) (hp : p ∈ u.panel h x)
    (hy : v.fan.takes y) (hp' : p ∈ v.panel h y) (hb : p ∉ c.B) :
    w.Joined h p (.upper (u.angle x)) (.upper (v.angle y)) := by
  by_cases he : u = v
  · subst v; exact same_fan hh hx hp hy hp' hb
  obtain ⟨hu,hv,hm⟩ := u.distinct_contact hh hx hp hy hp' hb he
  have h₁ : w.Joined h p (.upper (u.angle x)) (.bottom (normal u.anchor)) :=
    .hinge (.start u x hx hu.first) hu.enters
  rw [hm] at h₁
  exact .trans h₁ (.symm (.hinge (.start v y hy hv.first) hv.enters))

theorem fan_bottom (hh : 0 < h) (hx : u.fan.takes x) (hp : p ∈ u.panel h x)
    (hy : y ∈ c.t) (hp' : p ∈ c.home h y) (hb : p ∉ c.B) :
    w.Joined h p (.upper (u.angle x)) (.bottom (normal y)) := by
  obtain ⟨hu,he⟩ := u.home_contact hh hx hp hy hp' hb
  rw [← he]
  exact .hinge (.start u x hx hu.first) hu.enters

theorem Side.meet (hs : w.Side i S) (ht : w.Side j T) (hh : 0 < h)
    (hp : p ∈ S h) (hp' : p ∈ T h) : w.Joined h p i j := by
  by_cases hb : p ∈ c.B
  · exact .trans (hs.base_contact hh hp hb) (.symm (ht.base_contact hh hp' hb))
  cases hs with
  | home x hx =>
    cases ht with
    | home y hy =>
      have he : normal x = normal y := by
        by_contra hn
        exact hb (Native.separate hh hp hp' hn).1.1
      rw [he]
      exact .same _
    | fan v y hy => exact .symm (fan_bottom hh hy hp' hx hp hb)
  | fan u x hx =>
    cases ht with
    | home y hy => exact fan_bottom hh hx hp hy hp' hb
    | fan v y hy => exact fans hh hx hp hy hp' hb

theorem root_hinge (w : Plan c) (hh : 0 < h) (hp : p ∈ c.home h 0)
    (hz : p ∈ w.lidAt h) : p ∈ w.hingeAt h := by
  rcases w.eta_range.1.eq_or_lt with e | e
  · exact (w.shared_hinge h e.symm).mpr (w.root_contact hh hp hz)
  · rw [w.root_tip hh e hp hz]
    exact w.pin_hinge h

theorem Side.on_hinge (hs : w.Side i S) (hh : 0 < h) (hp : p ∈ S h)
    (hz : p ∈ w.lidAt h) : p ∈ w.hingeAt h := by
  cases hs with
  | home x hx =>
    change p ∈ c.home h x at hp
    obtain ⟨hl,hr⟩ := c.base.list.range x hx
    rcases hl.eq_or_lt with hy | hy
    · rw [← hy] at hp
      exact w.root_hinge hh hp hz
    rcases hr.eq_or_lt with he | he
    · rw [he,Chart.home,face_end] at hp
      exact w.root_hinge hh hp hz
    obtain ⟨_,_,hw⟩ := w.strict_home hh hx ⟨hy,he⟩
    exact (hw p hp p hz).false.elim
  | fan u x hx => exact u.lid_contact hh hx hp hz

theorem Side.lid_contact (hs : w.Side i S) (hh : 0 < h) (hp : p ∈ S h)
    (hz : p ∈ w.lidAt h) : w.Joined h p i .lid := by
  obtain ⟨_,hw,hw'⟩ := w.connector
  have he := hs.on_hinge hh hp hz
  exact .trans (hs.meet hw hh hp (hw' h hh he)) (.symm (.hinge .cap he))

theorem caps (w : Plan c) (hh : 0 < h) (hb : p ∈ c.B) (hz : p ∈ w.lidAt h) : False := by
  obtain ⟨_,_,he⟩ := (w.roof hh).base
  exact (he p hb p hz).false

theorem Tile.meet (hs : w.Tile i S) (ht : w.Tile j T) (hh : 0 < h)
    (hp : p ∈ S h) (hp' : p ∈ T h) : w.Joined h p i j := by
  cases hs with
  | base =>
    cases ht with
    | base => exact .same _
    | side _ _ ht => exact .symm (ht.base_contact hh hp' hp)
    | lid => exact (w.caps hh hp hp').elim
  | side _ _ hs =>
    cases ht with
    | base => exact hs.base_contact hh hp hp'
    | side _ _ ht => exact hs.meet ht hh hp hp'
    | lid => exact hs.lid_contact hh hp hp'
  | lid =>
    cases ht with
    | base => exact (w.caps hh hp' hp).elim
    | side _ _ ht => exact .symm (ht.lid_contact hh hp' hp)
    | lid => exact .same _

end Prismatoid.Plan

