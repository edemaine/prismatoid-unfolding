import PrismatoidFanChain

/-!
From the original edge list to separation of a whole fan from other
petals. A chosen interval and its endpoint convention determine which
normals can occur. Short fans and the long positive-turn fan are
handled by the same result.
-/

noncomputable section

namespace Prismatoid.FanChain.Fan

open Set Real Petals Sectors ArcTest FanMotion Rays Coordinates

variable (f : Fan) {h x y : ℝ} {p : Point} {B : Set Point}

def interval (x : ℝ) : Prop := f.L < x ∧ (x < f.R ∨ (x = f.R ∧ f.takeLast = true))

def fits (h : ℝ) : Prop :=
  (∀ x, f.takes x → f.L-π/2 < angleAt h f.upper f.L x ∧
    angleAt h f.upper f.L x < f.L+π/2) ∨
  (∀ x, f.takes x → f.L < angleAt h f.upper f.L x ∧
    angleAt h f.upper f.L x < f.L+π)

/-- The span of the actual upper edges is sufficient here, even
if the comparison direction is farther away. -/
theorem short (hh : 0 < h) (hw : ∀ x, f.takes x → x-f.L ≤ π/2) : f.fits h := by
  left
  intro x hx
  obtain ⟨ha,hb⟩ := angle_root_bounds hh f.compact hx.2.1
  constructor <;> linarith [hw x hx]

theorem ordinary (hh : 0 < h) (hw : f.R-f.L ≤ π/2) : f.fits h :=
  f.short hh (fun _ hx => by linarith [f.within hx])

theorem special (hh : 0 < h)
    (hp : f.L ≤ angleAt h f.upper f.L x) (hq : angleAt h f.upper f.L x < f.L+π/2)
    (hmin : ∀ t, f.takes t → x ≤ t) (hw : ∀ t, f.takes t → t-x ≤ π/2) : f.fits h := by
  have h₁ (t) (ht : f.takes t) : f.L-π/2 < angleAt h f.upper f.L t ∧
      angleAt h f.upper f.L t < f.L+π := by
    rcases (hmin t ht).eq_or_lt with e | e
    · rw [← e]
      constructor <;> linarith [pi_pos]
    · obtain ⟨ha,hb⟩ := contraction hh f.compact f.L e
      constructor <;> linarith [hw t ht]
  by_cases he : ∀ t, f.takes t → angleAt h f.upper f.L t < f.L+π/2
  · exact Or.inl fun t ht => ⟨(h₁ t ht).1,he t ht⟩
  push Not at he
  obtain ⟨y,hy,hs⟩ := he
  right
  intro t ht
  refine ⟨?_,(h₁ t ht).2⟩
  rcases lt_trichotomy t y with e | e | e
  · linarith [hw y hy,hmin t ht,(contraction hh f.compact f.L e).2]
  · subst t
    linarith [pi_pos]
  · linarith [hw t ht,hmin y hy,(contraction hh f.compact f.L e).1]

theorem endpoints (hh : 0 < h) (hx : f.takes x) :
    Endpoint f.L f.R f.final (f.first h x) ∧ Endpoint f.L f.R f.final (f.last h x) := by
  have h₁ := f.incoming hx.2.1 (f.within hx)
  have h₂ := f.outgoing hx.2.1.le (f.within hx)
  have he (a : Point) (ha : Supports f.upper x a) (e : x = f.R) :
      tangent f.R a ≤ tangent f.R f.final := by
    have ht := hx.2.2.resolve_left (not_lt.mpr e.ge)
    rw [final,ite_eq_left ht.2]
    exact (f.outgoing f.order.le le_rfl).2 a (e ▸ ha)
  exact ⟨endpoint hh f.compact h₁.1 f.final_support hx.2.1.le (f.within hx) f.order (he _ h₁.1),
    endpoint hh f.compact h₂.1 f.final_support hx.2.1.le (f.within hx) f.order (he _ h₂.1)⟩

/-- Pass a property along a chain whose consecutive ribs agree. -/
theorem propagate (hh : 0 < h) (W : Point → Prop) (hi : W (tip h f.L f.initial))
    (hs : ∀ t, f.takes t → W (f.first h t) → W (f.last h t))
    (hx : f.takes x) : W (f.first h x) ∧ W (f.last h x) := by
  have pass : W (f.last h f.L) → W (f.first h x) := by
    refine interval_induction (L := f.L) (R := x) f.s
      (fun u v => W (f.last h u) → W (f.first h v)) ?_ ?_ le_rfl hx.2.1 le_rfl
    · intro u v hu ho hv hg
      have he : f.z u = f.a v := by rw [a,z,Polygon.after_eq_before ho hg]
      have hl := (f.outgoing hu (ho.le.trans (hv.trans (f.within hx)))).1
      rw [he] at hl
      have hr := (f.incoming (hu.trans_lt ho) (hv.trans (f.within hx))).1
      have eq := fixed_place hh f.compact f.L hl hr ho (by linarith [f.width,f.within hx])
      rw [last,he,eq]
      exact id
    · intro u t v hu hut htv hv ht left right ha
      exact right (hs t (f.prior_arc hx ht (hu.trans_lt hut) (htv.le.trans hv)) (left ha))
  have h₁ := pass (by rwa [f.first_place hh])
  exact ⟨h₁,hs x hx h₁⟩

theorem progress (hh : 0 < h) (hf : f.fits h) (hx : f.takes x) :
    (Advances f.L (tip h f.L f.initial) (f.first h x) ∧
      Advances f.L (tip h f.L f.initial) (f.last h x)) ∨
    (proj f.L (f.first h x) ≤ proj f.L (tip h f.L f.initial) ∧
      proj f.L (f.last h x) ≤ proj f.L (tip h f.L f.initial)) := by
  rcases hf with hr | hr
  · left
    refine f.propagate hh (Advances f.L (tip h f.L f.initial)) (Or.inl rfl) ?_ hx
    intro t ht h'
    right
    obtain ⟨h₀,h₁⟩ := hr t ht
    have hm : tangent f.L (tip h f.L f.initial) ≤ tangent f.L (f.first h t) :=
      h'.elim (fun e => (congrArg (tangent f.L) e).symm.le) LT.lt.le
    apply lt_of_le_of_lt hm
    rw [f.relative_step hh ht.1,tangent_plus,tangent_frame,zero_mul,zero_add]
    exact lt_add_of_pos_right _ (mul_pos (f.cap.strict t ht.1).2
      (cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩))
  · right
    refine f.propagate hh (fun z => proj f.L z ≤ proj f.L (tip h f.L f.initial)) le_rfl ?_ hx
    intro t ht h'
    obtain ⟨h₀,h₁⟩ := hr t ht
    rw [f.relative_step hh ht.1,proj_plus,frame_proj,zero_mul,zero_add]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (f.cap.strict t ht.1).2.le
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))).trans h'

/-- Classification by the supporting normal. The endpoint R can occur
only for the fan that takes an upper edge there. -/
theorem assigned (hs : Supports B f.L f.b) (ht : Supports B f.R f.b)
    (hw : Assigned f.upper h f.L f.R f.final (p-f.b)) :
    ∃ t, f.interval t ∧ located B (Polygon.body f.s f.ℓ) h t p := by
  have hbase := support_interval hs ht f.order f.width
  by_cases he : f.takeLast = true
  · obtain ⟨t,ho,hp⟩ := hw.tag hbase
    exact ⟨t,⟨ho.1,ho.2.lt_or_eq.imp_right (fun e => ⟨e,he⟩)⟩,orig_located hp⟩
  · have hi : Incoming f.upper f.R f.final := by
      rw [final,ite_eq_right he]
      exact f.incoming f.order le_rfl
    obtain ⟨t,ho,hp⟩ := hw.tag_open hbase hi
    exact ⟨t,⟨ho.1,Or.inl ho.2⟩,orig_located hp⟩

def attached (h : ℝ) := f.b + tip h f.L f.initial

theorem attached_place (hh : 0 < h) (hx : f.takes x)
    (hg : ∀ i ∈ f.s, i < x → i ≤ f.L) : f.edgePoint h x = f.attached h := by
  have he : f.z f.L = f.a x := by rw [a,z,Polygon.after_eq_before hx.2.1 hg]
  have hm := f.initial_support.1
  change Supports f.upper f.L (f.z f.L) at hm
  rw [he] at hm
  have hl := fixed_place hh f.compact f.L hm (f.incoming hx.2.1 (f.within hx)).1 hx.2.1
    (by linarith [f.within hx,f.width])
  rw [start_place hh] at hl
  rw [attached,initial,he,hl,add_comm]
  exact sub_eq_iff_eq_add.mp (f.sum_first hh hx.2.1 (f.within hx))

theorem attached_location (hs : Supports B f.L f.b)
    (hp : p ∈ segment ℝ f.b (f.attached h)) (hn : p ≠ f.b) :
    located B (Polygon.body f.s f.ℓ) h f.L p := by
  rw [← rib_eq,attached,add_sub_cancel_left] at hp
  obtain ⟨t,ht,he⟩ := hp
  have ht' : 0 < t := ht.1.lt_of_ne (by
    intro e
    rw [← e,zero_smul] at he
    exact hn (sub_eq_zero.mp he))
  have w : onArc h f.L f.initial (p-f.b) := Or.inl ⟨t,⟨ht',ht.2⟩,he⟩
  exact orig_located (w.located (rel_at_pivot hs) f.initial_support.1)

theorem classify_radial (hh : 0 < h) (hx : f.takes x)
    (hs : Supports B f.L f.b) (ht : Supports B f.R f.b)
    (hp : p ∈ f.triangleAt h x) (hn : p ≠ f.b)
    (hr : ∀ t ∈ Ioc (0 : ℝ) 1, ¬Beyond f.L (tip h f.L f.initial) (t • (p-f.b))) :
    (p ∈ segment ℝ f.b (f.attached h) ∧ f.edgePoint h x = f.attached h ∧
      (∀ i ∈ f.s, i < x → i ≤ f.L) ∧ located B (Polygon.body f.s f.ℓ) h f.L p) ∨
    (∃ t, f.interval t ∧ located B (Polygon.body f.s f.ℓ) h t p) := by
  obtain ⟨h₁,h₂⟩ := f.endpoints hh hx
  have hw := contained hh f.compact f.convex f.initial_support f.final_support
    (f.in_sector hh hx) h₁ h₂ ((f.triangle_iff hh hx).mp hp) (sub_ne_zero.mpr hn) hr
  rcases hw with hw | hw
  · obtain ⟨he,hg⟩ := f.initial_contact hh hx hw
    have hp' : p ∈ segment ℝ f.b (f.attached h) := by
      rw [← rib_eq,attached,add_sub_cancel_left]
      exact he
    exact Or.inl ⟨hp',f.attached_place hh hx hg,hg,f.attached_location hs hp' hn⟩
  · exact Or.inr (f.assigned hs ht hw)

theorem classify (hh : 0 < h) (hx : f.takes x)
    (hs : Supports B f.L f.b) (ht : Supports B f.R f.b) (hf : f.fits h)
    (hp : p ∈ f.triangleAt h x) (hn : p ≠ f.b) :
    (p ∈ segment ℝ f.b (f.attached h) ∧ f.edgePoint h x = f.attached h ∧
      (∀ i ∈ f.s, i < x → i ≤ f.L) ∧ located B (Polygon.body f.s f.ℓ) h f.L p) ∨
    (∃ t, f.interval t ∧ located B (Polygon.body f.s f.ℓ) h t p) := by
  apply f.classify_radial hh hx hs ht hp hn
  intro t ht'
  exact Rays.initial (f.in_sector hh hx) (initial_polar hh _ _) (f.progress hh hf hx)
    (radial_mem ((f.triangle_iff hh hx).mp hp) ht')

theorem off_base (hh : 0 < h) (hx : f.takes x)
    (hs : Supports B f.L f.b) (ht : Supports B f.R f.b) (hf : f.fits h)
    (hp : p ∈ f.triangleAt h x) (hb : p ∈ B) : p = f.b := by
  by_contra hn
  rcases f.classify hh hx hs ht hf hp hn with ⟨_,_,_,h⟩ | ⟨_,_,h⟩
  · exact h.outside hh hb
  · exact h.outside hh hb


end Prismatoid.FanChain.Fan
