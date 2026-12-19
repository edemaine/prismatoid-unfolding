import PrismatoidRays
import Mathlib.Analysis.Convex.Topology


/-!
A local test for the arcs swept out in a normal gap. The pivot is
zero. A continuous function of an upper support pair (x,a) and a
test point p detects when p is on the rib or its extending ray.
The test needs no global hypothesis about the order of the arcs.
-/

noncomputable section

namespace Prismatoid.ArcTest

open Set Real Petals Sectors Rays

variable {A B : Set Point} {x y L R t h q : ℝ} {a b p : Point}

def Supports (A : Set Point) (x : ℝ) (a : Point) : Prop :=
  a ∈ A ∧ ∀ b ∈ A, proj x b ≤ proj x a

def graph (A : Set Point) (L R : ℝ) : Set (ℝ × Point) :=
  {z | z.1 ∈ Icc L R ∧ Supports A z.1 z.2}

theorem compact_graph (hc : IsCompact A) (L R : ℝ) : IsCompact (graph A L R) := by
  let F (b : Point) : Set (ℝ × Point) := {p | proj p.1 b ≤ proj p.1 p.2}
  have hf (b) : IsClosed (F b) := by
    apply isClosed_le <;> unfold proj <;> fun_prop
  have heq : graph A L R = (Icc L R ×ˢ A) ∩ ⋂ b ∈ A, F b := by
    ext z
    simp [graph,Supports,F,and_assoc]
  rw [heq]
  exact (isCompact_Icc.prod hc).inter_right (isClosed_biInter fun b _ => hf b)

theorem support_exists (hc : IsCompact A) (hn : A.Nonempty) (x : ℝ) :
    ∃ a, Supports A x a := by
  have h : Continuous (proj x) := by unfold proj; fun_prop
  obtain ⟨a,ha,he⟩ := hc.exists_isMaxOn hn h.continuousOn
  exact ⟨a,ha,fun b hb => he hb⟩

theorem support_convex (hc : Convex ℝ A) (x : ℝ) :
    Convex ℝ {a | Supports A x a} := by
  intro a ha b hb u v hu hv huv
  refine ⟨hc ha.1 hb.1 hu hv huv,?_⟩
  intro c hc
  rw [proj_linear]
  have h₁ := mul_le_mul_of_nonneg_left (ha.2 c hc) hu
  have h₂ := mul_le_mul_of_nonneg_left (hb.2 c hc) hv
  linarith only [h₁,h₂,congrArg (fun t => t*proj x c) huv]

/-- A compact set with interval projection and convex vertical
sections is connected. Vertical sections may be entire edges. -/
theorem connected_graph (hc : IsCompact A) (hn : A.Nonempty) (hv : Convex ℝ A)
    (L R : ℝ) : IsPreconnected (graph A L R) := by
  apply isPreconnected_closed_iff.mpr
  intro U V hu hv' hcov hU hV
  let G := graph A L R
  have hG : IsCompact G := compact_graph hc L R
  have hproj : Icc L R ⊆ Prod.fst '' (G ∩ U) ∪ Prod.fst '' (G ∩ V) := by
    intro t ht
    obtain ⟨a,ha⟩ := support_exists hc hn t
    have hg : (t,a) ∈ G := ⟨ht,ha⟩
    rcases hcov hg with h | h
    · exact Or.inl ⟨(t,a),⟨hg,h⟩,rfl⟩
    · exact Or.inr ⟨(t,a),⟨hg,h⟩,rfl⟩
  have side (S : Set (ℝ × Point)) (he : (G ∩ S).Nonempty) :
      (Icc L R ∩ Prod.fst '' (G ∩ S)).Nonempty := by
    obtain ⟨z,hz⟩ := he
    exact ⟨z.1,hz.1.1,z,hz,rfl⟩
  obtain ⟨t,ht,⟨⟨x,a⟩,⟨ha,ha'⟩,e⟩,⟨⟨y,b⟩,⟨hb,hb'⟩,e'⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _
      ((hG.inter_right hu).image continuous_fst).isClosed
      ((hG.inter_right hv').image continuous_fst).isClosed hproj (side _ hU) (side _ hV)
  change x = t at e
  change y = t at e'
  subst x
  subst y
  let f : Point → ℝ × Point := fun p => (t,p)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  obtain ⟨z,hz,hu',hv''⟩ :=
    isPreconnected_closed_iff.mp (support_convex hv t).isPreconnected (f ⁻¹' U) (f ⁻¹' V)
      (hu.preimage hf) (hv'.preimage hf) (fun p hp => hcov (show (t,p) ∈ G from ⟨ht,hp⟩))
      ⟨a,ha.2,ha'⟩ ⟨b,hb.2,hb'⟩
  exact ⟨(t,z),⟨ht,hz⟩,hu',hv''⟩

def tip (h x : ℝ) (a : Point) := a + frame x (Development.offset h (proj x a)) 0

def onArc (h x : ℝ) (a p : Point) : Prop :=
  (∃ t ∈ Ioc (0 : ℝ) 1, p = t • tip h x a) ∨ Beyond x (tip h x a) p

def test (h : ℝ) (p : Point) (x : ℝ) (a : Point) :=
  x + arctan (tangent x a / max (Development.H h (proj x a)) (proj x p))

theorem test_continuous (hh : 0 < h) :
    Continuous (fun z : Point × ℝ × Point => test h z.1 z.2.1 z.2.2) := by
  have hpos (z : Point × ℝ × Point) :
      max (Development.H h (proj z.2.1 z.2.2)) (proj z.2.1 z.1) ≠ 0 :=
    (lt_of_lt_of_le (Development.H_pos hh _) (le_max_left _ _)).ne'
  have h1 : Continuous (fun z : Point × ℝ × Point => tangent z.2.1 z.2.2) := by
    unfold tangent proj; fun_prop
  have h2 : Continuous (fun z : Point × ℝ × Point =>
      max (Development.H h (proj z.2.1 z.2.2)) (proj z.2.1 z.1)) := by
    unfold Development.H proj; fun_prop
  exact continuous_snd.fst.add (continuous_arctan.comp (h1.div h2 hpos))

theorem initial_test (hh : 0 < h) (x : ℝ) (a : Point) :
    test h 0 x a = Development.bearing h a.1 a.2 x := by
  have hz : proj x 0 = 0 := by simp [proj]
  have h₁ : proj x a = Development.gap a.1 a.2 x := by unfold proj Development.gap; ring
  have h₂ : tangent x a = Development.tang a.1 a.2 x := by
    unfold tangent proj Development.tang
    rw [cos_add_pi_div_two,sin_add_pi_div_two]
    ring
  rw [test,hz,max_eq_left (Development.H_pos hh _).le,h₁,h₂]
  rfl

theorem tip_eq (h x : ℝ) (a : Point) :
    tip h x a = Development.nativeTip h a.1 a.2 x := by
  have he : proj x a = Development.gap a.1 a.2 x := by unfold proj Development.gap; ring
  rw [tip,he]
  ext <;> simp [Development.nativeTip,frame]

theorem initial_polar (hh : 0 < h) (x : ℝ) (a : Point) :
    Polar (test h 0 x a) (tip h x a) := by
  rw [initial_test hh,tip_eq,← Development.native_rib hh]
  refine ⟨Development.ribLength h a.1 a.2,?_,?_⟩
  · unfold Development.ribLength
    positivity
  · simp [Development.spoke,frame]

theorem tip_normal (h x : ℝ) (a : Point) :
    proj x (tip h x a) = Development.H h (proj x a) := by
  rw [tip,proj_plus,proj_frame,sub_self,cos_zero,mul_one,Development.offset]
  ring

theorem tip_tangent (h x : ℝ) (a : Point) : tangent x (tip h x a) = tangent x a := by
  rw [tip,tangent_plus,tangent_polar,sub_self,sin_zero,mul_zero,add_zero]

theorem test_range (h : ℝ) (p : Point) (x : ℝ) (a : Point) :
    x-π/2 < test h p x a ∧ test h p x a < x+π/2 := by
  unfold test
  constructor
  · rw [sub_eq_add_neg]
    exact add_lt_add_right (neg_pi_div_two_lt_arctan _) _
  · exact add_lt_add_right (arctan_lt_pi_div_two _) _

theorem point_equal (hx : proj x a = proj x b) (hy : tangent x a = tangent x b) :
    a = b := by
  calc
    a = frame x (proj x a) (tangent x a) := (point_frame x a).symm
    _ = b := by rw [hx,hy,point_frame]

theorem proj_smul (x t : ℝ) (a : Point) : proj x (t • a) = t*proj x a := by
  simpa using proj_linear x t 0 a 0

/-- At zero the angular test is the native rib angle. At a point in
the exterior equality to its polar angle certifies membership in the
rib or the ray, according to the point's normal coordinate. -/
theorem hit (hh : 0 < h) (hp : Polar (test h p x a) p) : onArc h x a p := by
  obtain ⟨hl,hr⟩ := test_range h p x a
  have hp' := hp.positive hl hr
  have he : tangent x p = proj x p * (tangent x a /
      max (Development.H h (proj x a)) (proj x p)) := by
    have ht : tan (test h p x a - x) =
        tangent x a / max (Development.H h (proj x a)) (proj x p) := by
      rw [test,add_sub_cancel_left,tan_arctan]
    rw [← ht,tan_eq_sin_div_cos]
    have hc : cos (test h p x a - x) ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩).ne'
    obtain ⟨v,_,hv⟩ := hp
    have hx : proj x p = v * cos (test h p x a - x) :=
      (congrArg (proj x) hv).trans (proj_frame x _ v)
    have hy : tangent x p = v * sin (test h p x a - x) :=
      (congrArg (tangent x) hv).trans (tangent_polar x _ v)
    rw [hx,hy]
    field_simp
  have hH := Development.H_pos hh (proj x a)
  rcases le_or_gt (proj x p) (Development.H h (proj x a)) with hle | hgt
  · rw [max_eq_left hle] at he
    refine Or.inl ⟨proj x p / Development.H h (proj x a),
      ⟨div_pos hp' hH, (div_le_one hH).mpr hle⟩,point_equal (x := x) ?_ ?_⟩
    · rw [proj_smul,tip_normal,div_mul_cancel₀ _ hH.ne']
    · rw [tangent_smul,tip_tangent,he]
      ring
  rw [max_eq_right hgt.le, mul_div_cancel₀ _ hp'.ne'] at he
  refine Or.inr ⟨proj x p-Development.H h (proj x a),
    sub_pos.mpr hgt,point_equal (x := x) ?_ ?_⟩
  · rw [proj_plus,tip_normal,proj_frame,sub_self,cos_zero,mul_one]
    ring
  · rw [tangent_plus,tip_tangent,tangent_polar,sub_self,sin_zero,mul_zero,add_zero,he]

theorem test_mono (h : ℝ) (p : Point)
    (ha : Supports A x a) (hb : Supports A x b) (ht : tangent x a ≤ tangent x b) :
    test h p x a ≤ test h p x b := by
  have he := le_antisymm (hb.2 _ ha.1) (ha.2 _ hb.1)
  unfold test
  rw [he]
  exact add_le_add_right (arctan_mono (div_le_div_of_nonneg_right ht
    ((Real.sqrt_nonneg _).trans (le_max_left _ _)))) _

/-- A radial segment that misses an arc keeps the same side of
the angular test that it started on. -/
theorem radial (hh : 0 < h) (hp : Polar y p)
    (hs : ∀ t ∈ Ioc (0 : ℝ) 1, ¬onArc h x a (t • p)) :
    (test h 0 x a < y → test h p x a < y) ∧
    (y < test h 0 x a → y < test h p x a) := by
  let f (t : ℝ) := test h (t • p) x a
  have hc : Continuous f := by
    change Continuous ((fun z : Point × ℝ × Point => test h z.1 z.2.1 z.2.2) ∘
      fun t : ℝ => (t • p, x, a))
    exact (test_continuous hh).comp ((continuous_id.smul continuous_const).prodMk continuous_const)
  have hne (t) (ht : t ∈ Ioc (0 : ℝ) 1) (he : f t = y) : False :=
    hs t ht (hit hh (show Polar (f t) (t • p) from he.symm ▸ hp.smul ht.1))
  have h₀ : f 0 = test h 0 x a := by simp [f]
  have h₁ : f 1 = test h p x a := by simp [f]
  rw [← h₀,← h₁]
  constructor
  · intro h'
    by_contra! h''
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show y ∈ Icc (f 0) (f 1) from ⟨h'.le,h''⟩)
    exact hne t ⟨ht.1.lt_of_ne (by rintro rfl; exact h'.ne he),ht.2⟩ he
  · intro h'
    by_contra! h''
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
      (show y ∈ Icc (f 1) (f 0) from ⟨h'',h'.le⟩)
    exact hne t ⟨ht.1.lt_of_ne (by rintro rfl; exact h'.ne' he),ht.2⟩ he


def Outgoing (A : Set Point) (x : ℝ) (a : Point) : Prop :=
  Supports A x a ∧ ∀ z, Supports A x z → tangent x z ≤ tangent x a

def Incoming (A : Set Point) (x : ℝ) (a : Point) : Prop :=
  Supports A x a ∧ ∀ z, Supports A x z → tangent x a ≤ tangent x z

/-- If a comparison cut is exactly at an upper edge, the normal
of that edge may occur only on the side that takes the edge.
The strict inequality at R rules out its incoming endpoint as
the chosen right endpoint in that case. -/
def Assigned (A : Set Point) (h L R : ℝ) (b p : Point) : Prop :=
  ∃ x ∈ Ioc L R, ∃ z, Supports A x z ∧ onArc h x z p ∧
    (x = R → tangent R z < tangent R b)

theorem Assigned.open_end (w : Assigned A h L R b p) (hb : Incoming A R b) :
    ∃ x ∈ Ioo L R, ∃ z, Supports A x z ∧ onArc h x z p := by
  obtain ⟨x,hx,z,hz,hz',ht⟩ := w
  refine ⟨x,⟨hx.1,hx.2.lt_of_ne ?_⟩,z,hz,hz'⟩
  intro e
  subst x
  exact (ht rfl).not_ge (hb.2 z hz)

theorem cross (hh : 0 < h) (hc : IsCompact A) (hv : Convex ℝ A)
    (ho : L < R) (ha : Outgoing A L a) (hb : Supports A R b) (hp : Polar y p)
    (hl : test h p L a < y) (hr : y < test h p R b) : Assigned A h L R b p := by
  let F : ℝ × Point → ℝ := fun z => test h p z.1 z.2
  have hf : Continuous F := by
    change Continuous ((fun z : Point × ℝ × Point => test h z.1 z.2.1 z.2.2) ∘
      fun z : ℝ × Point => (p, z))
    exact (test_continuous hh).comp (continuous_const.prodMk continuous_id)
  have h₁ : (L,a) ∈ graph A L R := ⟨⟨le_rfl,ho.le⟩,ha.1⟩
  have h₂ : (R,b) ∈ graph A L R := ⟨⟨ho.le,le_rfl⟩,hb⟩
  obtain ⟨⟨x,z⟩,⟨hx,hz⟩,he⟩ :=
    (connected_graph hc ⟨b,hb.1⟩ hv L R).intermediate_value h₁ h₂ hf.continuousOn
      (show y ∈ Icc (F (L,a)) (F (R,b)) from ⟨hl.le,hr.le⟩)
  change test h p x z = y at he
  change x ∈ Icc L R at hx
  change Supports A x z at hz
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2⟩,z,hz,hit hh (he.symm ▸ hp),?_⟩
  · intro e
    subst x
    exact (test_mono h p hz ha.1 (ha.2 z hz)).not_gt (hl.trans_eq he.symm)
  · intro e
    subst x
    by_contra! h'
    exact (test_mono h p hb hz h').not_gt (he.trans_lt hr)

theorem locate (hh : 0 < h) (hc : IsCompact A) (hv : Convex ℝ A)
    (ho : L < R) (ha : Outgoing A L a) (hb : Supports A R b) (hp : Polar y p)
    (hl : test h 0 L a < y) (hr : y < test h 0 R b)
    (hs : ∀ t ∈ Ioc (0 : ℝ) 1, ¬onArc h L a (t • p))
    (ht : ∀ t ∈ Ioc (0 : ℝ) 1, ¬onArc h R b (t • p)) :
    Assigned A h L R b p :=
  cross hh hc hv ho ha hb hp ((radial hh hp hs).1 hl) ((radial hh hp ht).2 hr)

theorem radial_mem {c d : Point} (hp : p ∈ triangle 0 c d) (ht : t ∈ Ioc (0 : ℝ) 1) :
    t • p ∈ triangle 0 c d := by
  have h0 : (0 : Point) ∈ triangle 0 c d := subset_convexHull ℝ _ (by simp)
  have hm := convex_convexHull ℝ _ hp h0 ht.1.le (sub_nonneg.mpr ht.2)
    (show t+(1-t) = 1 by ring)
  simpa [triangle] using hm

/-- A single developed triangle. At a point other than the pivot
the contact must be on the attached rib, or its normal is in the
assigned gap. Only ray avoidance on the segment to the point is
needed, so the same lemma covers the upper part of a wide hinge. -/
theorem contained {u v : ℝ} {c d : Point}
    (hh : 0 < h) (hc : IsCompact A) (hv : Convex ℝ A)
    (ha : Outgoing A L a) (hb : Supports A R b)
    (f : InSector L R (test h 0 L a) (test h 0 R b) u v c d)
    (h₁ : Endpoint L R b c) (h₂ : Endpoint L R b d)
    (hp : p ∈ triangle 0 c d) (hne : p ≠ 0)
    (hi : ∀ t ∈ Ioc (0 : ℝ) 1, ¬Beyond L (tip h L a) (t • p)) :
    (u = test h 0 L a ∧ p ∈ rib c) ∨ Assigned A h L R b p := by
  obtain ⟨y,hy,hp'⟩ := f.polar hp hne
  rcases hy.1.eq_or_lt with e | e
  · left
    have he := f.near_rib hp (e.symm ▸ hp')
    exact ⟨he.1.symm,he.2⟩
  right
  apply locate hh hc hv f.sector.gap ha hb hp' e hy.2
  · intro t ht
    rintro (⟨s,hs,he⟩ | g)
    · have hr : Polar (test h 0 L a) (t • p) :=
        he.symm ▸ (initial_polar hh L a).smul hs.1
      exact e.ne (f.sector.unique ⟨le_rfl,f.sector.order.le⟩ ⟨hy.1,hy.2.le⟩ hr (hp'.smul ht.1))
    · exact hi t ht g
  · intro t ht
    have hpt := radial_mem hp ht
    rintro (⟨s,hs,he⟩ | ⟨s,hs,he⟩)
    · exact f.far_rib hpt (he.symm ▸ (initial_polar hh R b).smul hs.1)
    · exact terminal f (initial_polar hh R b) (tip_tangent h R b) h₁ h₂ hpt hs.le he

theorem fan_triangle {u v : ℝ} {c d : Point}
    (hh : 0 < h) (hc : IsCompact A) (hv : Convex ℝ A)
    (ha : Outgoing A L a) (hb : Supports A R b)
    (f : InSector L R (test h 0 L a) (test h 0 R b) u v c d)
    (h₁ : Endpoint L R b c) (h₂ : Endpoint L R b d)
    (hg : (Advances L (tip h L a) c ∧ Advances L (tip h L a) d) ∨
      (proj L c ≤ proj L (tip h L a) ∧ proj L d ≤ proj L (tip h L a)))
    (hp : p ∈ triangle 0 c d) (hne : p ≠ 0) :
    (u = test h 0 L a ∧ p ∈ rib c) ∨ Assigned A h L R b p :=
  contained hh hc hv ha hb f h₁ h₂ hp hne
    (fun _ ht => initial f (initial_polar hh L a) hg (radial_mem hp ht))


end Prismatoid.ArcTest
