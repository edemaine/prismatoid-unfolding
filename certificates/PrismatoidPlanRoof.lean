import PrismatoidPlan

/-!
Native faces of a chosen plan, for any positive height. This joins
the cyclic input, the reference direction and the turned or unturned
support proofs. Every non-root bottom face strictly clears the lid.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native
open Development

variable {c : Chart} (w : Plan c) {h x y : ℝ} {p a b : Point}

theorem roof (hh : 0 < h) : Roof c.B c.s c.ℓ h (w.d h) (w.r h) (c.v h) := by
  by_cases ho : w.openTurn
  · obtain ⟨hd,hr⟩ := w.raised hh ho
    rw [hd,hr]
    exact (w.swing hh ho).roof
  · rw [w.flat hh ho]
    obtain ⟨hr,hη,_⟩ := w.r_range hh
    exact c.roof_zero hh (fun i hi => ⟨hη.trans (w.first hi),
      by linarith [(Reversal.full c.cap hi).2]⟩)

theorem flip_lid (h : ℝ) :
    c.flip.capImage h (-w.d h + -w.r h) = c.swap '' w.lidAt h := by
  rw [← neg_add]
  exact c.flip_lid h (w.root_case h)

theorem flip_rim (h : ℝ) :
    c.flip.rim h (-w.d h + -w.r h) (FanChain.Fan.lifted (-w.η)) =
      c.swap '' w.hingeAt h := by
  have he : FanChain.Fan.lifted (-w.η) = turnBack w.hingeAngle := by
    rcases w.eta_range.1.eq_or_lt with h | h
    · simp [hingeAngle,FanChain.Fan.lifted,← h,turnBack]
    · have h' := (w.unshared h).lt
      simp [hingeAngle,FanChain.Fan.lifted,turnBack,h,h'.ne,not_lt.mpr (neg_nonpos.mpr h.le),
        back,sub_eq_add_neg]
  rw [he,← neg_add]
  exact c.flip_rim h (w.root_case h) w.hinge_range

theorem roof_flip (hh : 0 < h) :
    Roof c.flip.B c.flip.s c.flip.ℓ h (-w.d h) (-w.r h) (c.flip.v h) := by
  have hc := w.roof hh
  refine ⟨c.flip.cap,hh,rfl,by rw [cos_neg]; exact hc.cosine,?_,?_,?_⟩
  · exact Reflection.supports_zero c.flip.cap (fun i hi =>
      ⟨(w.cone_reverse hh i hi).1,by
        linarith [(w.d_range hh).2.2,(w.cone_reverse hh i hi).2.2]⟩)
  · rintro _ ⟨b,hb,rfl⟩
    rw [Chart.swap,negative,w.k_zero hh,sub_zero,cos_neg,c.flip_v]
    exact hc.lower _ hb
  · intro z hz
    change z ∈ c.flip.capImage h (-w.d h + -w.r h) at hz
    rw [w.flip_lid] at hz
    obtain ⟨q,hq,rfl⟩ := hz
    rw [Chart.swap,negative,w.k_zero hh,sub_zero,cos_neg,c.flip_v]
    exact hc.upper _ hq

theorem open_score (ho : w.openTurn) : 0 < c.G := by
  have he := w.choice.resolve_left (fun h => ho.1.ne' h.1)
  have hq := (he.2.resolve_left ho.2.not_ge) w.b w.start
  rw [c.root_score w.start.1]
  exact (Prescribed.positive_branch ho.1 w.eta_range.2 hq
    (ho.2.trans_eq (w.coordinates ho.1))).1

theorem small (hh : 0 < h) (hx : x ∈ c.t) (hr : x ∈ Ioo 0 (2*π)) (hs : c.G ≤ c.g x) :
    SmallTip c.B c.A h (w.d h) (c.v h) x := by
  by_cases ho : w.openTurn
  · rw [(w.raised hh ho).1]
    exact (w.swing hh ho).tip (w.bottom hx hr.1) hr.2 hs (c.base_pt x)
  · have hf := w.roof hh
    rw [w.flat hh ho] at hf ⊢
    exact hf.tip_front (normal_neq hr) hs

theorem marked_tip (hh : 0 < h) (hm : Marks.marked c.t (closed c.s) x)
    (hr : x ∈ Ioo 0 (2*π)) : SmallTip c.B c.A h (w.d h) (c.v h) x :=
  w.small hh hm.1 hr (c.best _ hm)

theorem opposite_tip (hh : 0 < h) (hm : Marks.marked c.flip.t (closed c.flip.s) x)
    (hr : x ∈ Ioo 0 (2*π)) : SmallTip c.flip.B c.flip.A h (-w.d h) (c.flip.v h) x := by
  have hs : c.G ≤ c.g (back x) := by
    rw [← c.flip_g,back_back,← c.flip_G]
    exact c.flip.best _ hm
  have ht := c.flip_tip (w.small hh (reverse_iff.mp hm.1)
    ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩ hs) (w.k_zero hh)
  rwa [back_back] at ht

theorem strict_home (hh : 0 < h) (hx : x ∈ c.t) (hr : x ∈ Ioo 0 (2*π)) :
    StrictlyClears (c.home h x) (w.lidAt h) := by
  by_cases ho : w.openTurn
  · exact (w.roof hh).small (w.small hh hx hr (c.minimum (w.open_score ho).le hx))
  have hs : w.σ h = w.r h := by rw [σ,w.flat hh ho,zero_add]
  obtain ⟨hr₁,hr₂,_⟩ := w.r_range hh
  rcases le_or_gt x (3*π/2) with hπ | hπ
  · exact c.flat_clear hh (σ := w.σ h) (fun i hi =>
      ⟨by linarith [w.first hi],by linarith [(Reversal.full c.cap hi).2]⟩)
      hx hr hπ (by linarith [w.bottom hx hr.1])
  have hb : back x ∈ Ioo 0 (2*π) := ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩
  have hd : StrictlyClears (c.flip.home h (back x)) (c.flip.capImage h (-w.σ h)) :=
    c.flip.flat_clear hh (fun i hi => ⟨by linarith [(c.flip.cap.strict _ hi).1],
      by linarith [(w.cone_reverse hh i hi).2.2]⟩) (reverse_mem.mpr hx) hb
      (by unfold back; linarith [pi_pos]) (by linarith [hb.1])
  rw [c.flip_home,c.flip_lid h (w.root_case h)] at hd
  simpa only [Chart.swap,image_twice,lidAt] using Reversal.strict c.k hd

theorem apex_zero (hu : 0 < w.η) (ha : Supports c.A 0 a) : a = 0 := by
  have he := c.cap.unique (show 2*π ∈ Ioc 0 (2*π) from ⟨by linarith [pi_pos],le_rfl⟩)
    (w.unshared hu).unshared (supports_end.mpr ha)
  rw [← no_step (w.unshared hu).unshared,c.cap.finish] at he
  exact he

theorem root_upper (h : ℝ) (ha : Supports c.A 0 a) : proj (w.d h) a = 0 := by
  rcases w.eta_range.1.eq_or_lt with he | he
  · rw [d,w.beta_zero he.symm h,max_self]
    have hh := support_eq ha
    rw [support_eq c.start_A] at hh
    simpa [proj] using hh.symm
  · rw [w.apex_zero he ha]
    simp [proj]

theorem root_clear (hh : 0 < h) : Clears (c.home h 0) (w.lidAt h) :=
  ((w.roof hh).root (fun _ ha => w.root_upper h ha)).1

theorem root_contact (hh : 0 < h) (hp : p ∈ c.home h 0) (hz : p ∈ w.lidAt h) :
    ∃ a, Supports c.A 0 a ∧ p = a + (c.v h,0) :=
  ((w.roof hh).root (fun _ ha => w.root_upper h ha)).2 p hp hz

theorem root_tip (hh : 0 < h) (hu : 0 < w.η)
    (hp : p ∈ c.home h 0) (hz : p ∈ w.lidAt h) : p = (c.v h,0) := by
  obtain ⟨a,ha,he⟩ := w.root_contact hh hp hz
  rwa [w.apex_zero hu ha,zero_add] at he

theorem hinge_subset (h : ℝ) : w.hingeAt h ⊆ w.lidAt h := by
  unfold hingeAt Chart.rim Reflection.hinge lidAt Chart.capImage
  rw [← Reflection.reflects_segment,Reflection.lid_image]
  apply image_mono
  exact (Polygon.convex _ _).segment_subset (before_mem _ _ _)
    ((c.cap.face w.hinge_range).mpr (right_mem_segment ℝ _ _)).1

theorem shared_reflect (h : ℝ) (he : w.η = 0) (ha : Supports c.A 0 a) :
    reflect (w.σ h) (c.v h) a = a + (c.v h,0) := by
  have hh := support_eq ha
  rw [support_eq c.start_A] at hh
  have hz : a.1 = 0 := by simpa [proj] using hh.symm
  rw [w.sigma_shared h he]
  ext <;> simp [reflect,hz]

theorem shared_hinge (h : ℝ) (he : w.η = 0) :
    p ∈ w.hingeAt h ↔ ∃ a, Supports c.A 0 a ∧ p = a + (c.v h,0) := by
  have hη : w.hingeAngle = 2*π := by simp [hingeAngle,FanChain.Fan.lifted,he]
  unfold hingeAt Chart.rim Reflection.hinge
  rw [hη,← Reflection.reflects_segment]
  have hs (a : Point) : a ∈ segment ℝ (before c.s c.ℓ (2*π))
      (Assembly.afterVertex c.s c.ℓ (2*π)) ↔ Supports c.A 0 a := by
    rw [← c.cap.face ⟨by linarith [pi_pos],le_rfl⟩,supports_end]
    rfl
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(hs _).mp ha,w.shared_reflect h he ((hs _).mp ha)⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(hs _).mpr ha,w.shared_reflect h he ha⟩

theorem shared_attachment (h : ℝ) (he : w.η = 0) : w.hingeAt h ⊆ c.home h 0 := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := (w.shared_hinge h he).mp hp
  have ht : a+(c.v h,0) = top c.B c.A h 0 a := by simp [top,Chart.v,rootOffset,frame]
  rw [ht]
  exact mem_face.mpr ⟨_,a,w.start.1,ha,right_mem_segment ℝ _ _⟩

theorem upper_hinge (h : ℝ) (hu : 0 < w.η) :
    w.hingeAt h = segment ℝ (c.v h,0) ((c.v h,0) + frame (w.β h) 0 (c.ℓ w.η)) := by
  have hw := w.unshared hu
  unfold hingeAt Chart.rim Reflection.hinge hingeAngle FanChain.Fan.lifted
  rw [ite_eq_left hu,step hw.upper,hw.from_origin,Reflection.reflects_tangent,
    w.sigma_eq,add_sub_cancel_left]
  simp [reflect]

theorem pin_hinge (h : ℝ) : (c.v h,0) ∈ w.hingeAt h := by
  rcases w.eta_range.1.eq_or_lt with e | e
  · exact (w.shared_hinge h e.symm).mpr ⟨_,c.start_A,(zero_add _).symm⟩
  · rw [w.upper_hinge h e]
    exact left_mem_segment ℝ _ _

end Prismatoid.Plan

