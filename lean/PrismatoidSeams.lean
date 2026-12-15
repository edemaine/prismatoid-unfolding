import PrismatoidSpatialRib

/-!
All retained edges, including all edges of the base and the single
edge of the lid. Agreement is pointwise on the entire 3D edge, so
interchanging its endpoints on one face would fail this test.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Assembly

variable {c : Chart} {w : Plan c} {x h : ℝ} {i j : FaceId} {S : Patch}

theorem base_seam (w : Plan c) (hh : 0 < h) (hx : x ∈ c.t) :
    Seam (c.source h (.bottom (normal x))) (c.source h .base)
      (w.placeMap h (.bottom (normal x))) (w.placeMap h .base) (c.foot x h) := by
  obtain ⟨a,ha⟩ := support_exists (Polygon.compact c.s c.ℓ) ⟨0,c.start_A.1⟩ x
  change Supports c.A x a at ha
  rw [c.source_bottom h hx,w.place_bottom h hx,w.place_base,Chart.source,Seam,lower_edge hh ha]
  have he : EqOn (nativeMap c.B c.A h x) Prod.fst (layer (exposed c.B x) 0) := by
    rintro _ ⟨b,_,rfl⟩
    exact native_zero _ _ _ _ _
  refine ⟨exposed_edge c.base.convex (c.base.edge _ hx) _,he,?_⟩
  rw [Set.EqOn.image_eq he,fst_image]
  rfl

theorem socket_source (w : Plan c) (h : ℝ) :
    c.source h w.socket = wall c.B c.A h w.hingeAngle := by
  rw [socket,hingeAngle,Fan.lifted]
  split
  · rfl
  · rename_i hn
    have he := le_antisymm (le_of_not_gt hn) w.eta_range.1
    rw [c.source_bottom h c.base.list.start,he,add_zero,wall_end]

theorem socket_edge (w : Plan c) (hh : 0 < h) :
    c.source h .lid ∩ c.source h w.socket = layer (exposed c.A w.hingeAngle) h := by
  obtain ⟨b,hb⟩ := support_exists c.base.compact c.base.exists_pt w.hingeAngle
  rw [w.socket_source,Chart.source,higher_edge hh hb]

theorem socket_segment (w : Plan c) (h : ℝ) :
    layer (exposed c.A w.hingeAngle) h =
      segment ℝ (Solid.lift h (before c.s c.ℓ w.hingeAngle))
        (Solid.lift h (afterVertex c.s c.ℓ w.hingeAngle)) := by
  have he : exposed c.A w.hingeAngle =
      segment ℝ (before c.s c.ℓ w.hingeAngle) (afterVertex c.s c.ℓ w.hingeAngle) :=
    Set.ext (fun _ => c.cap.face w.hinge_range)
  rw [he,layer,(lift_aff h).segment]

theorem socket_agree (w : Plan c) (hh : 0 < h) :
    EqOn (w.placeMap h .lid) (w.placeMap h w.socket) (layer (exposed c.A w.hingeAngle) h) := by
  rcases w.eta_range.1.eq_or_lt with e | e
  · have he : w.hingeAngle = 2*π := by simp [hingeAngle,Fan.lifted,← e]
    rw [he,socket,ite_eq_right e.not_lt,w.place_bottom h c.base.list.start,w.place_lid]
    rintro _ ⟨a,ha,rfl⟩
    rw [native_high _ _ hh]
    change reflect (w.σ h) (c.v h) a = _
    rw [w.shared_reflect h e.symm (supports_end.mp ha)]
    simp [top,Chart.v,rootOffset,frame]
  obtain ⟨u,hu⟩ := w.leading_wing e
  have ht := u.leads_takes hu
  have he : w.hingeAngle = w.η := ite_eq_left e
  have hm := w.place_upper h u ht
  obtain ⟨hf,hg⟩ := u.leading_frame hu
  rw [hg,id_eq] at hm
  rw [w.socket_segment h,he,socket,ite_eq_left e,hm,w.place_lid]
  apply (lid_aff _ _).eq_on (u.world_aff _ _)
  · have hs := u.world_start hh ht
    rw [Wing.leftEnd,Wing.startVertex,show u.fan.s = c.s from congrArg Chart.s (u.same_frame hu.2).1,
      show u.fan.ℓ = c.ℓ from congrArg Chart.ℓ (u.same_frame hu.2).1,hf,id_eq,id_eq,
      u.hinge_start hh hu] at hs
    rw [hs]
    change reflect _ _ (before c.s c.ℓ w.η) = _
    rw [(w.unshared e).from_origin]
    simp [reflect]
  · have hs := u.world_end hh ht
    rw [Wing.rightEnd,Wing.endVertex,show u.fan.s = c.s from congrArg Chart.s (u.same_frame hu.2).1,
      show u.fan.ℓ = c.ℓ from congrArg Chart.ℓ (u.same_frame hu.2).1,hf,id_eq,id_eq,
      u.hinge_start hh hu,u.hinge_angle hh hu] at hs
    rw [hs]
    change reflect _ _ (afterVertex c.s c.ℓ w.η) = _
    rw [step (w.unshared e).upper,(w.unshared e).from_origin,Reflection.reflects_tangent,
      w.sigma_eq,add_sub_cancel_left]
    simp [reflect]

/-- The image and agreement remain true for a lid of zero area.
The edge condition is required only when the lid is a facet. -/
theorem Retain.incidence (e : w.Retain i j S) (hh : 0 < h) :
    (i ≠ .lid ∨ Full c.A → EdgeSegment (c.source h i ∩ c.source h j)) ∧
    EqOn (w.placeMap h i) (w.placeMap h j) (c.source h i ∩ c.source h j) ∧
    w.placeMap h i '' (c.source h i ∩ c.source h j) = S h := by
  suffices Seam (c.source h i) (c.source h j) (w.placeMap h i) (w.placeMap h j) (S h) ∨
      (i = .lid ∧ j = w.socket ∧ S = w.hingeAt) by
    rcases this with hh' | ⟨rfl,rfl,rfl⟩
    · exact ⟨fun _ => hh'.1,hh'.2⟩
    rw [w.socket_edge hh]
    refine ⟨fun hx => exposed_edge (Polygon.convex _ _)
      (cycle_edge c.cap (w.hinge_mem (hx.resolve_left (not_not.mpr rfl)))) _,
      w.socket_agree hh,?_⟩
    rw [w.socket_segment h,w.place_lid,(lid_aff _ _).segment]
    rfl
  cases e with
  | bottom x hx => exact Or.inl (w.base_seam hh hx)
  | start u x hx hf => exact Or.inl (u.first_seam hh hx hf)
  | next u x y hf => exact Or.inl (u.next_seam hh hf)
  | cap => exact Or.inr ⟨rfl,rfl,rfl⟩

end Prismatoid.Plan

