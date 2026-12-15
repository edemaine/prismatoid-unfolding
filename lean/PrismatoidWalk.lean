import PrismatoidChart

/-!
A legal direction at a chosen marked edge. For the two-direction
case the comparison uses the length of the bottom edge. In the
one-direction case we construct the earlier mark, derive the
normal-cone width at the seam and apply the projection inequality.
-/

noncomputable section

namespace Prismatoid.Chart

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native
open Development

variable {c : Chart} {η u x y R : ℝ} {a b : Point}

structure Next (c : Chart) (η : ℝ) : Prop where
  unshared : 2*π ∉ c.s
  upper : η ∈ c.s
  first : ∀ i ∈ c.s, η ≤ i
  bottom : ∀ i ∈ c.t, 0 < i → η < i

def Eligible (c : Chart) (η : ℝ) :=
  Next c η ∧ (c.G+c.g η ≤ 0 ∨ ∀ b, Outgoing c.B 0 b → (-b).2 ≤ 0)

def MarkedRoot (c : Chart) :=
  2*π ∈ c.s ∨ (∃ η, Next c η) ∨ (∃ η, Next c.flip η)

theorem Next.pos (w : Next c η) : 0 < η := (c.cap.strict _ w.upper).1

theorem Next.lt (w : Next c η) : η < 2*π := w.bottom _ c.base.list.stop (by linarith [pi_pos])

theorem Next.gap (w : Next c η) : Gap (closed c.s) 0 η := by
  refine ⟨(closed_ok c.cap).start,by simp [closed,w.upper],w.pos,?_⟩
  intro i hi hi'
  simp only [closed,Finset.mem_insert] at hi
  rcases hi with e | e | h
  · exact e.le
  · exact (hi'.not_ge (w.lt.le.trans_eq e.symm)).elim
  · exact (hi'.not_ge (w.first _ h)).elim

theorem Next.short (w : Next c η) : η < π := by
  obtain ⟨R,hg,_⟩ := precedes c.base.list.start c.base.list.stop (by linarith [pi_pos])
  have hr := c.base.width hg
  rw [sub_zero] at hr
  exact (w.bottom _ hg.right hg.order).trans hr

theorem Next.apex (w : Next c η) (hx : x ∈ Icc 0 η) : Supports c.A x 0 :=
  Reflection.supports_zero c.cap (fun i hi =>
    ⟨hx.2.trans (w.first _ hi),by linarith [show i ≤ 2*π from (c.cap.cap.angle _ hi).2,hx.1]⟩)

theorem Next.from_origin (w : Next c η) : before c.s c.ℓ η = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact ite_eq_right (not_lt.mpr (w.first i hi))

theorem Next.startB (w : Next c η) (hb : Outgoing c.B 0 b)
    (hx : x ∈ Icc 0 η) : Supports c.B x b := by
  obtain ⟨R,hg,_⟩ := precedes c.base.list.start c.base.list.stop (by linarith [pi_pos])
  obtain ⟨b',hw⟩ := c.base.pivot _ _ hg
  rw [same_outgoing hb hw.first]
  exact hw.all _ ⟨hx.1,hx.2.trans (w.bottom _ hg.right hg.order).le⟩

theorem Next.score_at (w : Next c η) (hb : Outgoing c.B 0 b) (hx : x ∈ Icc 0 η) :
    c.g x = Development.gap (-b).1 (-b).2 x := by
  rw [g,Native.score_eq (w.startB hb hx) (w.apex hx),difference,← proj_sub,zero_sub,proj_gap]

theorem root_score (c : Chart) (hb : Supports c.B 0 b) : c.G = (-b).1 := by
  rw [G,g,Native.score_eq hb c.start_A,difference]
  simp [proj]

theorem Next.base_gap (w : Next c η) (hg : Gap c.t 0 R) : η < R :=
  w.bottom _ hg.right hg.order

theorem Next.width (w : Next c η) (hf : Full c.A) (hu : u ∈ c.s)
    (hl : ∀ i ∈ c.s, i ≤ u) : back u + η < π := by
  have he : u < 2*π := (Reversal.full c.cap hu).2.lt_of_ne (by
    intro e; exact w.unshared (e ▸ hu))
  have hz : 0 < back u := sub_pos.mpr he
  have hs : ∀ x ∈ Icc (-(back u)) η, Supports c.A x 0 := by
    intro x hx
    apply Reflection.supports_zero c.cap
    intro i hi
    exact ⟨hx.2.trans (w.first i hi),by unfold back at hx; linarith [hl i hi,hx.1]⟩
  linarith only [hf.width (show -(back u) ≤ η by linarith [w.pos]) hs]

theorem Next.last (w : Next c η) :
    ∃ u ∈ c.s, (∀ i ∈ c.s, i ≤ u) ∧ u ∈ Ioo 0 (2*π) := by
  obtain ⟨u,hu,hm⟩ := c.s.exists_max_image id ⟨η,w.upper⟩
  exact ⟨_,hu,hm,(Reversal.full c.cap hu).1,(Reversal.full c.cap hu).2.lt_of_ne
    (by intro e; exact w.unshared (e ▸ hu))⟩

theorem Next.other (w : Next c η) (hu : u ∈ c.s) (hl : ∀ i ∈ c.s, i ≤ u)
    (hx : u ∈ Ioo 0 (2*π)) (ht : ∀ i ∈ c.t, i < 2*π → i < u) :
    Next c.flip (back u) := by
  refine ⟨mt (in_rev_end c.cap).mp w.unshared,(in_rev_mid c.cap hx).mpr hu,?_,?_⟩
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (show i ∈ rev c.s from hi)
    have h : y ≠ 2*π := by intro e; exact w.unshared (e ▸ hy)
    rw [turnBack,ite_eq_right h]
    exact back_le.mpr (hl _ hy)
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (show i ∈ reverse c.t from hi)
    intro h
    exact back_lt.mpr (ht _ hy (sub_pos.mp h))

theorem Next.previous (w : Next c η) (hf : Full c.A) (hn : ¬∃ y, Next c.flip y) :
    ∃ δ, 0 < δ ∧ δ+η < π ∧ c.G ≤ c.g (back δ) ∧ Supports c.A (back δ) 0 := by
  obtain ⟨u,hu,hl,hx⟩ := w.last
  have he : ∃ i ∈ c.t, i < 2*π ∧ u ≤ i := by
    by_contra! hh
    exact hn ⟨_,w.other hu hl hx hh⟩
  obtain ⟨i,hi,hi',h'⟩ := he
  have hm : ∃ j, Marks.marked c.t (closed c.s) j ∧ u ≤ j ∧ j < 2*π := by
    by_cases hh : u ∈ c.t
    · exact ⟨u,⟨hh,Or.inl (by simp [closed,hu])⟩,le_rfl,hx.2⟩
    obtain ⟨L,R,hg,hw⟩ := c.base.list.pair hx hh
    have hr : R ≤ i := le_of_not_gt (fun he => hw.1.not_ge (h'.trans (hg.empty _ hi he)))
    exact ⟨R,hg.right_mark (by simp [closed,hu]) hw,hw.2.le,hr.trans_lt hi'⟩
  obtain ⟨j,hj,ho,hj'⟩ := hm
  refine ⟨back j,sub_pos.mpr hj',by linarith [back_le.mpr ho,w.width hf hu hl],?_⟩
  rw [back_back]
  refine ⟨c.best _ hj,?_⟩
  have hs : Supports c.A (-back j) 0 := by
    apply Reflection.supports_zero c.cap
    exact fun i hi => ⟨by linarith [(Reversal.full c.cap hi).1,show 0 < back j from sub_pos.mpr hj'],
      by unfold back; linarith [hl i hi]⟩
  have heq : proj (-back j) = proj j := by
    ext p
    simp [proj,back_cos,back_sin]
  simpa only [Supports,heq] using hs

theorem eligible_of_vertex (w : Next c η) (hb : Outgoing c.B 0 b)
    (h : c.G+c.g η ≤ 0 ∨ (-b).2 ≤ 0) : Eligible c η := by
  exact ⟨w,h.imp_right (fun hm _ hv => by rw [same_outgoing hv hb]; exact hm)⟩

theorem Next.single (w : Next c η) (hf : Full c.A) (hn : ¬∃ y, Next c.flip y) : Eligible c η := by
  obtain ⟨δ,hd,hw,hm,hs⟩ := w.previous hf hn
  obtain ⟨_,b,_,hb,_⟩ := (c.base.edge _ c.base.list.start).endpoints
  have he : c.G ≤ Development.gap (-b).1 (-b).2 (-δ) := by
    apply hm.trans
    rw [g,score,support_eq hs,← proj_gap,← zero_sub b,proj_sub]
    have hx (p : Point) : proj (-δ) p = proj (back δ) p := by simp [proj,back_cos,back_sin]
    rw [hx,hx]
    exact sub_le_sub_left (support_ge c.base.compact hb.1.1 _) _
  rw [c.root_score hb.1] at he
  apply eligible_of_vertex w hb
  rw [c.root_score hb.1,w.score_at hb ⟨w.pos.le,le_rfl⟩]
  exact Prescribed.direction_single hd w.pos hw he

theorem Next.double (w : Next c η) (w' : Next c.flip y) :
    Eligible c η ∨ Eligible c.flip y := by
  obtain ⟨a,b,ha,hb,ht⟩ := (c.base.edge _ c.base.list.start).endpoints
  have hm : Outgoing c.flip.B 0 (c.swap a) := by
    have hh := (Reversal.outgoing (k := c.k)).mpr (incoming_end.mpr ha)
    rw [back_end] at hh
    exact hh
  have he : (-b).2 + (-c.swap a).2 = -(tangent 0 b-tangent 0 a) := by
    simp [tangent,proj,swap,mirror,c.zero_k w.unshared]
    ring
  rcases Prescribed.direction_pair he (sub_pos.mpr ht) with h | h
  · exact Or.inl (eligible_of_vertex w hb (Or.inr h))
  · exact Or.inr (eligible_of_vertex w' hm (Or.inr h))

theorem next_twice (w : Next c.flip.flip η) : Next c η := by
  have hs : c.flip.flip.s = c.s := by
    change rev (rev c.s) = c.s
    unfold rev
    rw [Finset.image_image]
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
      rw [Function.comp_apply,involution (Reversal.full c.cap hj).1] at he
      exact he ▸ hj
    · intro hi
      exact Finset.mem_image.mpr ⟨i,hi,involution (Reversal.full c.cap hi).1⟩
  have ht : c.flip.flip.t = c.t := reverse_reverse _
  obtain ⟨hu,ha,hb,hc⟩ := w
  rw [hs] at hu ha hb
  rw [ht] at hc
  exact ⟨hu,ha,hb,hc⟩

theorem choose (w : MarkedRoot c) (ha : Full c.A) :
    2*π ∈ c.s ∨ (∃ η, Eligible c η) ∨ (∃ η, Eligible c.flip η) := by
  rcases w with h | h
  · exact Or.inl h
  right
  by_cases hf : ∃ η, Next c η
  · obtain ⟨η,hη⟩ := hf
    by_cases hr : ∃ y, Next c.flip y
    · obtain ⟨y,hy⟩ := hr
      exact (hη.double hy).imp (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)
    · exact Or.inl ⟨_,hη.single ha hr⟩
  · obtain ⟨y,hy⟩ := h.resolve_left hf
    exact Or.inr ⟨_,hy.single (c.mirrored ha) (fun ⟨_,w⟩ => hf ⟨_,next_twice w⟩)⟩

end Prismatoid.Chart

