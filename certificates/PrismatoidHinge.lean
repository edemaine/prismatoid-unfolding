import PrismatoidSweep

/-!
The leading upper triangle really has the chosen edge as one side.
For a wide leading triangle the ray test may fail. In that event
the point is in the closed positive sweep of the lid. Only the
initial tip can then touch another panel.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} (u : Wing w) {x h : ℝ} {p : Point}

def firstAt (x : ℝ) := ∀ i ∈ u.fan.s, i < x → i ≤ u.fan.L

theorem first_hinge (hl : u.leads) : u.firstAt w.η := by
  intro i hi ht
  change i ∈ u.chart.s at hi
  rw [(u.same_frame hl.2).1] at hi
  exact (ht.not_ge (w.first hi)).elim

theorem leading_frame (hl : u.leads) : u.atPoint = id ∧ u.angle = id := by
  constructor <;> ext <;> simp [atPoint,angle,hl.2]

theorem leading_pin (hl : u.leads) (h : ℝ) : u.fan.attached h = (c.v h,0) := by
  have hL := (u.leading hl).1
  have hb := (u.leading hl).2.1
  rw [u.fan.attached_origin h hL]
  have he : u.fan.initial = -w.b := by
    unfold Fan.initial Fan.z
    change Assembly.afterVertex u.chart.s u.chart.ℓ u.fan.L-u.fan.b = _
    rw [hL,hb,(u.same_frame hl.2).1,c.cap.start,zero_sub]
  rw [Fan.u,he,hL]
  change (Development.offset h (proj 0 (-w.b)),0) = (Development.offset h c.G,0)
  rw [c.root_score w.start.1]
  simp [proj]

theorem hinge_start (hh : 0 < h) (hl : u.leads) :
    u.fan.edgePoint h w.η = (c.v h,0) :=
  (u.fan.attached_place hh (u.leads_takes hl) (u.first_hinge hl)).trans (u.leading_pin hl h)

theorem hinge_angle (hh : 0 < h) (hl : u.leads) : u.fan.γ h w.η = w.β h := by
  rw [Fan.γ,ite_eq_right (not_le.mpr (u.leads_takes hl).2.1),u.leading_turn hh hl]

theorem hinge_form (hh : 0 < h) (hl : u.leads) :
    u.panel h w.η = triangle (c.v h,0) ((c.v h,0)+frame (w.β h) 0 (c.ℓ w.η)) w.b := by
  rw [panel,(u.leading_frame hl).1,image_id]
  change triangle (u.fan.edgePoint h w.η) (u.fan.edgePoint h w.η +
    frame (u.fan.γ h w.η) 0 (u.fan.ℓ w.η)) u.fan.b = _
  have he : u.fan.ℓ = c.ℓ := congrArg Chart.ℓ (u.same_frame hl.2).1
  rw [u.hinge_start hh hl,u.hinge_angle hh hl,he,(u.leading hl).2.1]

theorem hinge_panel (hh : 0 < h) (hl : u.leads) :
    u.panel h w.η = convexJoin ℝ {w.b} (w.hingeAt h) := by
  rw [u.hinge_form hh hl,w.upper_hinge h hl.1.2,tri_cycle,triangle,convexJoin_singleton_segment]

theorem hinge_contains (hh : 0 < h) (hl : u.leads) :
    w.hingeAt h ⊆ u.panel h w.η := by
  rw [u.hinge_panel hh hl]
  exact subset_convexJoin_right (singleton_nonempty _)

theorem hinge_separate (hh : 0 < h) (hl : u.leads)
    (hp : p ∈ u.panel h w.η) (hz : p ∈ w.lidAt h) : p ∈ w.hingeAt h := by
  have hn := w.unshared hl.1.2
  have ha := hn.apex (x := w.η) ⟨hn.pos.le,le_rfl⟩
  have hb := u.fan.start_above_pivot hh (u.leads_takes hl)
  rw [u.hinge_angle hh hl,(u.leading hl).2.1,u.hinge_start hh hl] at hb
  have hz' : c.v h * cos (w.β h) ≤ proj (w.β h) p := by
    unfold Plan.lidAt Chart.capImage at hz
    rw [Reflection.lid_image] at hz
    obtain ⟨a,ha',rfl⟩ := hz
    rw [Reflection.reflected,w.sigma_eq,add_sub_cancel_right]
    have ht := ha.2 a ha'
    rw [show proj w.η 0 = 0 by simp [proj]] at ht
    linarith
  have he : proj (w.β h) (c.v h,0) = c.v h*cos (w.β h) := by simp [proj,mul_comm]
  rw [he] at hb
  have ht : proj (w.β h) p ≤ c.v h*cos (w.β h) := by
    rw [u.hinge_form hh hl] at hp
    exact tri_le hp he.le (by rw [proj_plus,he,frame_proj,sub_self]; simp) hb.le
  have hw := (Reflection.on_edge c.cap ⟨hn.pos,hn.lt.le⟩ ha hz)
  rw [w.sigma_eq,add_sub_cancel_left] at hw
  unfold Plan.hingeAt Chart.rim Plan.hingeAngle Fan.lifted
  rw [ite_eq_left hn.pos,w.sigma_eq]
  exact hw.mp (ht.antisymm hz')

theorem wide_fits (hh : 0 < h) (hw : u.wide) (he : -(π/2) < w.β h) : u.fan.fits h := by
  left
  intro i hi
  rw [u.wide_one hw hi,u.leading_turn hh hw.1,(u.leading hw.1).1]
  exact ⟨by linarith,by linarith [w.beta_nonpos hh hw.2.1,pi_pos]⟩

theorem swept (hh : 0 < h) (hw : u.wide) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hit : Rays.Beyond u.fan.L (tip h u.fan.L u.fan.initial) (t • (u.atPoint p-u.fan.b))) :
    Swept (w.lidAt h) p := by
  obtain ⟨δ,hd,hit⟩ := hit
  have he : tip h u.fan.L u.fan.initial = (c.v h,0)-w.b := by
    rw [← u.leading_pin hw.1 h,Fan.attached,(u.leading hw.1).2.1,add_sub_cancel_left]
  rw [he,(u.leading hw.1).1,(u.leading hw.1).2.1,(u.leading_frame hw.1).1,id_eq,
    show frame 0 δ 0 = (δ,0) by simp [frame]] at hit
  rw [u.wide_one hw hx,u.hinge_form hh hw.1] at hp
  apply Swept.enlarge _ (w.hinge_subset h)
  rw [w.upper_hinge h hw.1.1.2]
  exact Swept.along hp ht hd hit

theorem only_pin (hh : 0 < h) (hn : ¬u.wide) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) (hz : p ∈ w.lidAt h)
    (he : π/2 < w.η) (ho : ¬w.openTurn) (ht : w.β h ≤ -(π/2)) :
    p = (c.v h,0) := by
  obtain ⟨hl,_,ha⟩ := u.contact hh hn hx hp hz
  have hη : 0 < w.η := by linarith [pi_pos]
  have hs := u.root_side hl hη (fun hm => hn ⟨hm,ho,he⟩)
  have hd : u.sign (w.d h) = 0 := by simp [sign,hs,w.flat hh ho]
  have h₁ : u.sign w.η < u.sign (w.r h) := by
    simp only [sign,hs,ite_true,Plan.r,w.flat hh ho]
    linarith [pi_pos]
  have h₂ : u.sign (w.r h) < 0 := by
    simp only [sign,hs,ite_true]
    exact neg_neg_of_pos ((w.r_range hh).2.2 hη)
  have hb := u.below hh hx
  have hz' := mem_image_of_mem u.atPoint hz
  rw [← u.lid_image] at hz'
  rw [hd] at ha hb hz'
  have hem := (ha.reverse_point hh hb hx h₁ h₂ (u.in_panel.mp hp) hz').2
  have eq₁ : c.k = 0 := c.zero_k (w.unshared hη).unshared
  have eq₂ : u.chart.v h = c.v h := by rw [chart,hs,ite_eq_left rfl,c.flip_v]
  rw [eq₂] at hem
  rw [← u.point_twice p,hem]
  simp [atPoint,hs,Chart.swap,mirror,eq₁]

theorem wide_same (v : Wing w) (hu : u.wide) (hv : v.wide) : u = v := by
  have h₁ := u.assigned_mem (u.leads_takes hu.1)
  have h₂ := v.assigned_mem (v.leads_takes hv.1)
  rw [(u.leading_frame hu.1).2,id_eq] at h₁
  rw [(v.leading_frame hv.1).2,id_eq] at h₂
  exact u.same v h₁ h₂

end Prismatoid.Wing

