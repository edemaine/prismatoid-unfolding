import PrismatoidJunction

/-!
The retained 3D ribs in a fan. The argument uses the endpoints of
the original edges, including for a fan at the end of a trapezoid.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Assembly

variable {c : Chart} {w : Plan c} (u : Wing w) {h x y : ℝ}

theorem at_left : u.angle u.fan.L = u.anchor := u.angle_twice _

theorem common_wall (hh : 0 < h) (hy : u.fan.takes y)
    (hl : u.fan.L ≤ x) (ho : x < y) (hg : ∀ i ∈ u.fan.s, i < y → i ≤ x) :
    wall c.B c.A h (u.angle y) ∩ wall c.B c.A h (u.angle x) =
      segment ℝ (Solid.lift 0 u.o.b) (Solid.lift h (u.atPoint (u.startVertex y))) := by
  have ht := u.travel_at hy
  have hw := u.fan.within hy
  have hw' : y-x < π := by linarith [u.fan.width]
  have hb : Supports u.chart.B x u.fan.b :=
    u.pivot.all _ ⟨hl,ho.le.trans ht.2.le⟩
  have ha : Supports u.chart.A x (u.startVertex y) := by
    rw [startVertex,← after_eq_before ho hg]
    exact (u.fan.cap.outgoing ⟨u.fan.start.trans hl,ho.trans_le (hw.trans u.fan.stop)⟩).1
  have hb' := (u.pivot_only hy _).mpr rfl
  have ha' : u.startVertex y ∈ exposed u.chart.A y := by
    rw [u.segment_top hy]; exact left_mem_segment _ _ _
  ext p
  rw [mem_inter_iff,u.local_wall,u.local_wall,← mem_inter_iff,
    common_rib hh ho hw' hb ha hb' ha']
  have hm := u.over_aff.segment (Solid.lift 0 u.fan.b) (Solid.lift h (u.startVertex y))
  rw [over_lift,over_lift,show u.fan.b = u.atPoint u.o.b from rfl,point_twice] at hm
  rw [← hm]
  constructor
  · intro hp; exact ⟨u.over p,hp,u.over_twice p⟩
  · rintro ⟨q,hq,rfl⟩
    rwa [over_twice]

theorem anchor_high (hh : 0 < h) (hx : u.fan.takes x) (hf : u.firstAt x) :
    nativeMap c.B c.A h u.anchor (Solid.lift h (u.atPoint (u.startVertex x))) = u.leftEnd h x := by
  have ha : Supports u.chart.A u.fan.L (u.endVertex u.fan.L) :=
    (u.fan.cap.outgoing ⟨u.fan.start,u.fan.order.trans_le u.fan.stop⟩).1
  have he : u.startVertex x = u.endVertex u.fan.L :=
    (after_eq_before hx.2.1 hf).symm
  have ht := u.over_top u.first.1 ha h
  rw [u.at_left] at ht
  rw [native_high _ _ hh,he,← ht,leftEnd,u.fan.attached_place hh hx hf]
  exact congrArg _ (Native.attached (f := u.fan) u.first.1 h)

theorem first_seam (hh : 0 < h) (hx : u.fan.takes x) (hf : u.firstAt x) :
    Seam (c.source h (.upper (u.angle x))) (c.source h (.bottom (normal u.anchor)))
      (w.placeMap h (.upper (u.angle x))) (w.placeMap h (.bottom (normal u.anchor))) (u.enters x h) := by
  rw [c.source_bottom h u.anchor_mem,w.place_bottom h u.anchor_mem,w.place_upper h u hx]
  have hi := u.common_wall hh hx le_rfl hx.2.1 hf
  rw [u.at_left] at hi
  refine seam_rib hh hi (u.world_aff _ _) (native_aff _ _ _ _) ?_ ?_ ?_
  · rw [u.world_pivot,native_zero]
  · rw [u.world_start hh hx,u.anchor_high hh hx hf]
  · rw [u.world_pivot,u.world_start hh hx]; rfl

theorem next_seam (hh : 0 < h) (f : u.Follows y x) :
    Seam (c.source h (.upper (u.angle y))) (c.source h (.upper (u.angle x)))
      (w.placeMap h (.upper (u.angle y))) (w.placeMap h (.upper (u.angle x))) (u.enters y h) := by
  rw [w.place_upper h u f.prev,w.place_upper h u f.next]
  have hi := u.common_wall hh f.next f.prev.2.1.le f.order f.gap
  refine seam_rib hh hi (u.world_aff _ _) (u.world_aff _ _) ?_ ?_ ?_
  · rw [u.world_pivot,u.world_pivot]
  · rw [u.world_start hh f.next]
    have he : u.startVertex y = u.endVertex x := (after_eq_before f.order f.gap).symm
    rw [he,u.world_end hh f.prev,f.edge hh]
  · rw [u.world_pivot,u.world_start hh f.next]; rfl

end Prismatoid.Wing

