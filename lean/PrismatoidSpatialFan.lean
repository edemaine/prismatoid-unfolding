import PrismatoidFlatten

/-!
Transport the original three-dimensional walls into the travel
frame of the fan and back. This includes the two end vertices of
the original top edge, with their order in that frame.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Assembly

variable {c : Chart} {w : Plan c} (u : Wing w) {h x : ℝ} {a b : Point} {p : Space}

def over (p : Space) : Space := (u.atPoint p.1,p.2)

theorem over_lift (z : ℝ) (a : Point) : u.over (Solid.lift z a) = Solid.lift z (u.atPoint a) := rfl

theorem over_twice (p : Space) : u.over (u.over p) = p := by simp [over,point_twice]

theorem at_aff : Aff u.atPoint := by
  intro a b y z he
  unfold atPoint
  cases u.revSide
  · rfl
  · exact Reversal.affine _ _ _ he

theorem at_sq (a b : Point) :
    FanMotion.sq (u.atPoint a-u.atPoint b) = FanMotion.sq (a-b) := by
  unfold atPoint
  cases u.revSide
  · rfl
  · exact mirror_sq _ _ _

theorem over_aff : Aff u.over := by
  intro a b y z he
  exact Prod.ext (u.at_aff a.1 b.1 y z he) rfl

theorem over_sq (p q : Space) : square (u.over p - u.over q) = square (p-q) := by
  simp only [square,over,Prod.fst_sub,Prod.snd_sub,u.at_sq]

theorem over_support (A : Set Point) :
    Supports (u.atPoint '' A) x a ↔ Supports A (u.angle x) (u.atPoint a) := by
  unfold atPoint angle
  cases u.revSide
  · change Supports (id '' A) x a ↔ Supports A x a
    rw [image_id]
  · simpa only [back_back,twice,ite_true,Chart.swap] using
      (Reversal.supports (k := c.k) (A := A) (x := back x) (a := mirror c.k a))

theorem over_wall (h x : ℝ) :
    u.over '' wall c.B c.A h (u.angle x) = wall u.chart.B u.chart.A h x := by
  rw [u.chart_B,u.chart_A]
  ext p
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨b,a,hb,ha,hs⟩ := mem_wall.mp hp
    refine mem_wall.mpr ⟨u.atPoint b,u.atPoint a,?_,?_,?_⟩
    · rwa [u.over_support,point_twice]
    · rwa [u.over_support,point_twice]
    · rw [← over_lift,← over_lift,← u.over_aff.segment]
      exact mem_image_of_mem _ hs
  · intro hp
    obtain ⟨b,a,hb,ha,hs⟩ := mem_wall.mp hp
    refine ⟨u.over p,mem_wall.mpr ⟨u.atPoint b,u.atPoint a,(u.over_support _).mp hb,
      (u.over_support _).mp ha,?_⟩,u.over_twice p⟩
    rw [← over_lift,← over_lift,← u.over_aff.segment]
    exact mem_image_of_mem _ hs

theorem local_wall : p ∈ wall c.B c.A h (u.angle x) ↔ u.over p ∈ wall u.chart.B u.chart.A h x := by
  rw [← u.over_wall]
  constructor
  · exact mem_image_of_mem _
  · rintro ⟨q,hq,he⟩
    simpa only [over_twice] using (show u.over (u.over p) ∈ wall c.B c.A h (u.angle x) by
      rw [← he,over_twice]; exact hq)

theorem over_top (hb : Supports u.chart.B x b) (ha : Supports u.chart.A x a) (h : ℝ) :
    u.atPoint (top u.chart.B u.chart.A h x a) =
      top c.B c.A h (u.angle x) (u.atPoint a) := by
  rw [u.chart_B] at hb ⊢
  rw [u.chart_A] at ha ⊢
  unfold angle atPoint at *
  cases e : u.revSide
  · rw [e] at *
    change top (id '' c.B) (id '' c.A) h x a = top c.B c.A h x a
    rw [image_id,image_id]
  · rw [e] at hb ha
    change Supports (mirror c.k '' c.B) x b at hb
    change Supports (mirror c.k '' c.A) x a at ha
    simpa only [Reversal.image_twice,ite_true,Chart.swap] using (Reversal.top_eq c.k h hb ha).symm

def fanMap (h x : ℝ) :=
  twist u.fan.b x (u.fan.γ h x) ∘ nativeMap u.chart.B u.chart.A h x

def worldMap (h x : ℝ) := u.atPoint ∘ u.fanMap h x ∘ u.over

theorem fan_aff (h x : ℝ) : Aff (u.fanMap h x) :=
  (twist_aff _ _ _).comp (native_aff _ _ _ _)

theorem world_aff (h x : ℝ) : Aff (u.worldMap h x) :=
  u.at_aff.comp ((u.fan_aff h x).comp u.over_aff)

theorem world_rigid (hh : 0 < h) (x : ℝ) :
    Rigid (u.worldMap h x) (wall c.B c.A h (u.angle x)) := by
  intro p hp q hq
  simp only [worldMap,fanMap,Function.comp_apply,at_sq,twist_sq]
  rw [native_rigid _ _ hh x _ (u.local_wall.mp hp) _ (u.local_wall.mp hq),over_sq]

theorem fan_pivot (h x : ℝ) : u.fanMap h x (Solid.lift 0 u.fan.b) = u.fan.b := by
  rw [fanMap,Function.comp_apply,native_zero,twist_center]

theorem world_pivot (h x : ℝ) : u.worldMap h x (Solid.lift 0 u.o.b) = u.o.b := by
  change u.atPoint (u.fanMap h x (Solid.lift 0 u.fan.b)) = _
  rw [u.fan_pivot]
  exact u.point_twice _

def startVertex (x : ℝ) := before u.fan.s u.fan.ℓ x
def endVertex (x : ℝ) := afterVertex u.fan.s u.fan.ℓ x

theorem pivot_only (hx : u.fan.takes x) (b : Point) : Supports u.chart.B x b ↔ b = u.fan.b :=
  u.pivot.inside _ (u.travel_at hx) _

theorem segment_top (hx : u.fan.takes x) :
    exposed u.chart.A x = segment ℝ (u.startVertex x) (u.endVertex x) :=
  Set.ext fun _ => u.fan.cap.face (Reversal.full u.fan.cap hx.1)

theorem fan_high (hh : 0 < h) (hx : u.fan.takes x) (ha : Supports u.chart.A x a) :
    u.fanMap h x (Solid.lift h a) = u.fan.b + place h u.fan.upper u.fan.L x (a-u.fan.b) := by
  rw [fanMap,Function.comp_apply,native_high _ _ hh,Fan.γ,ite_eq_right (not_le.mpr hx.2.1)]
  exact turn_top ((u.pivot_only hx _).mpr rfl) ha hh _ _

theorem fan_start (hh : 0 < h) (hx : u.fan.takes x) :
    u.fanMap h x (Solid.lift h (u.startVertex x)) = u.fan.edgePoint h x := by
  have ha : u.startVertex x ∈ exposed u.chart.A x := by
    rw [u.segment_top hx]
    exact left_mem_segment _ _ _
  rw [u.fan_high hh hx ha]
  change u.fan.b + u.fan.first h x = _
  rw [← u.fan.sum_first hh hx.2.1 (u.fan.within hx),add_sub_cancel]

theorem fan_end (hh : 0 < h) (hx : u.fan.takes x) :
    u.fanMap h x (Solid.lift h (u.endVertex x)) =
      u.fan.edgePoint h x + frame (u.fan.γ h x) 0 (u.fan.ℓ x) := by
  have ha : u.endVertex x ∈ exposed u.chart.A x := by
    rw [u.segment_top hx]
    exact right_mem_segment _ _ _
  rw [u.fan_high hh hx ha]
  change u.fan.b + u.fan.last h x = _
  rw [← u.fan.sum_last hh hx,add_sub_cancel]

theorem world_start (hh : 0 < h) (hx : u.fan.takes x) :
    u.worldMap h x (Solid.lift h (u.atPoint (u.startVertex x))) = u.leftEnd h x := by
  simp only [worldMap,Function.comp_apply,over_lift,point_twice,u.fan_start hh hx,leftEnd]

theorem world_end (hh : 0 < h) (hx : u.fan.takes x) :
    u.worldMap h x (Solid.lift h (u.atPoint (u.endVertex x))) = u.rightEnd h x := by
  simp only [worldMap,Function.comp_apply,over_lift,point_twice,u.fan_end hh hx,rightEnd]

theorem fan_image (hh : 0 < h) (hx : u.fan.takes x) :
    u.fanMap h x '' wall u.chart.B u.chart.A h x = u.fan.triangleAt h x := by
  have hb : exposed u.chart.B x = {u.fan.b} := Set.ext (u.pivot_only hx)
  rw [wall,hull,(u.fan_aff h x).join,hb,u.segment_top hx,layer,layer,image_singleton,
    (lift_aff _).segment,image_singleton,(u.fan_aff h x).segment,u.fan_pivot,
    u.fan_start hh hx,u.fan_end hh hx,convexJoin_singleton_segment]
  exact (tri_cycle).symm

theorem world_image (hh : 0 < h) (hx : u.fan.takes x) :
    u.worldMap h x '' wall c.B c.A h (u.angle x) = u.panel h x := by
  rw [worldMap,image_comp,image_comp,u.over_wall,u.fan_image hh hx]
  rfl

end Prismatoid.Wing

