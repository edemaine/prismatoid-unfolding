import PrismatoidTurnedFan

/-!
Boundary contacts with the actual lid hinge. The developed cap is the
convex hull of its reflected vertices. Equality with a tilted support
value will force membership in the exposed face of the lid at its
physical hinge normal, even when the tilted direction is an edge normal.
-/

noncomputable section

namespace Prismatoid.Contacts

open Petals TurnedFan Real

variable {s : Finset ℝ} {ℓ γ : ℝ → ℝ} {θ d r j i φ u v x η ρ : ℝ} {b z : Point}

theorem force_term {f g : ℝ → ℝ} (h : ∀ i ∈ s, f i ≤ g i)
    (he : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i) (hi : i ∈ s) : f i = g i := by
  refine (h i hi).eq_or_lt.resolve_right ?_
  intro hh
  exact (Finset.sum_lt_sum h ⟨i,hi,hh⟩).not_ge he

theorem exposed_hull {A : Set Point} {t T D : ℝ} (hz : z ∈ convexHull ℝ A)
    (h : ∀ y ∈ A, T ≤ proj t y ∧ (proj t y ≤ T → proj d y = D))
    (he : proj t z ≤ T) : proj d z = D := by
  suffices convexHull ℝ A ⊆ {y | T ≤ proj t y ∧ (proj t y ≤ T → proj d y = D)} from
    (this hz).2 he
  apply convexHull_min (fun _ hy => h _ hy)
  intro p hp q hq a b ha hb hab
  change T ≤ proj t p ∧ (proj t p ≤ T → proj d p = D) at hp
  change T ≤ proj t q ∧ (proj t q ≤ T → proj d q = D) at hq
  change T ≤ proj t (a • p + b • q) ∧
    (proj t (a • p + b • q) ≤ T → proj d (a • p + b • q) = D)
  rw [proj_linear,proj_linear]
  have heq : a*T+b*T = T := by rw [← add_mul,hab,one_mul]
  have h₁ := mul_le_mul_of_nonneg_left hp.1 ha
  have h₂ := mul_le_mul_of_nonneg_left hq.1 hb
  refine ⟨by linarith only [h₁,h₂,heq],?_⟩
  intro he'
  have hap : a*proj d p = a*D := by
    rcases ha.eq_or_lt with h | h
    · simp [← h]
    rw [hp.2 (le_of_mul_le_mul_left (by linarith only [he',heq,h₂]) h)]
  have hbq : b*proj d q = b*D := by
    rcases hb.eq_or_lt with h | h
    · simp [← h]
    rw [hq.2 (le_of_mul_le_mul_left (by linarith only [he',heq,h₁]) h)]
  rw [hap,hbq,← add_mul,hab,one_mul]

/-- When every contributing edge is parallel to the hinge, an exposed
vertex projects to the hinge line. The second branch uses the closed
polygon in reverse order to include the angular wraparound. -/
theorem exposed_vertex (c : Cap s ℓ id) (hl : ∀ a ∈ s, 0 < ℓ a)
    (ha : ∀ a ∈ s, ρ-a ≤ π ∧ a ≤ 2*π+ρ)
    (hp : ∀ a ∈ s, a ≤ ρ → sin (η-a) = 0)
    (hw : ∀ a ∈ s, a = 2*π+ρ → sin (η-a) = 0)
    (hx : nativeProjection s ℓ id ρ ρ ≤ nativeProjection s ℓ id ρ x) :
    nativeProjection s ℓ id η x = 0 := by
  simp only [nativeProjection,id] at hx ⊢
  by_cases hm : x ≤ π+ρ
  · have hterm (a) (he : a ∈ s) :
        (if a < x then ℓ a * sin (ρ-a) else 0) ≤
        (if a < ρ then ℓ a * sin (ρ-a) else 0) := by
      by_cases h : a < ρ
      · rw [ite_eq_left h]
        split
        · exact le_rfl
        · exact mul_nonneg (c.length a he)
            (sin_nonneg_of_nonneg_of_le_pi (by linarith) (ha a he).1)
      rw [ite_eq_right h]
      split
      · next h' =>
        rw [← neg_sub a ρ,sin_neg]
        exact mul_nonpos_of_nonneg_of_nonpos (c.length a he)
          (neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
      · exact le_rfl
    apply Finset.sum_eq_zero
    intro a he
    split
    · next h =>
      rcases le_or_gt a ρ with he' | he'
      · rw [hp a he he',mul_zero]
      have hf := force_term hterm hx he
      rw [ite_eq_left h,ite_eq_right (not_lt.mpr he'.le),← neg_sub a ρ,sin_neg,mul_neg] at hf
      have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr he') (by linarith)
      linarith only [hf,mul_pos (hl a he) hs]
    · exact rfl
  · have hfull := c.closedProjection ρ
    simp only [id] at hfull
    have hterm (a) (he : a ∈ s) :
        (if a < x then ℓ a * sin (ρ-a) else 0) ≤ ℓ a * sin (ρ-a) := by
      split
      · exact le_rfl
      · next h =>
        rw [← sin_add_two_pi (ρ-a)]
        exact mul_nonneg (c.length a he)
          (sin_nonneg_of_nonneg_of_le_pi (by linarith [(ha a he).2]) (by linarith))
    have hpref : (∑ a ∈ s, ℓ a * sin (ρ-a)) ≤
        ∑ a ∈ s, if a < x then ℓ a * sin (ρ-a) else 0 := by
      rw [hfull]
      refine le_trans ?_ hx
      apply Finset.sum_nonneg
      intro a he
      split
      · next h =>
        exact mul_nonneg (c.length a he)
          (sin_nonneg_of_nonneg_of_le_pi (by linarith) (ha a he).1)
      · exact le_rfl
    have hη := c.closedProjection η
    simp only [id] at hη
    refine Eq.trans ?_ hη
    apply Finset.sum_congr rfl
    intro a he
    split
    · exact rfl
    · next h =>
      rcases (ha a he).2.eq_or_lt with he' | he'
      · rw [hw a he he',mul_zero]
      have hf := force_term hterm hpref he
      rw [ite_eq_right h,← sin_add_two_pi (ρ-a)] at hf
      have hs := sin_pos_of_pos_of_lt_pi (show 0 < ρ-a+2*π by linarith) (by linarith)
      linarith only [hf,mul_pos (hl a he) hs]

theorem reflected_vertex (ℓ : ℝ → ℝ) (s : Finset ℝ) (d r η v x : ℝ) :
    proj (d+r-η) (reflect (d+r) v (chain s ℓ id id x)) =
      v*cos (d+r-η) - nativeProjection s ℓ id η x := by
  have he := reflected_proj (-(d+r-η)) (d+r) v (chain s ℓ id id x)
  rw [neg_neg,cos_neg,show d+r+ -(d+r-η) = η by ring,proj_chain] at he
  exact he

theorem on_hinge (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (t : Tilt s γ θ d r j φ j) (hl : ∀ a ∈ s, 0 < ℓ a)
    (hp : ∀ a ∈ s, a ≤ d+r+φ → sin (η-a) = 0)
    (hw : ∀ a ∈ s, a = 2*π+r → sin (η-a) = 0)
    (hz : z ∈ lid s ℓ id (d+r) v)
    (he : proj (-φ) z ≤ v * cos φ - nativeProjection s ℓ id (d+r+φ) (d+r+φ)) :
    proj (d+r-η) z = v * cos (d+r-η) := by
  refine exposed_hull hz ?_ he
  rintro _ ⟨x,rfl⟩
  rw [reflected_proj,proj_chain,reflected_vertex]
  change v*cos φ-nativeProjection s ℓ id (d+r+φ) (d+r+φ) ≤
      v*cos φ-nativeProjection s ℓ id (d+r+φ) x ∧
    (v*cos φ-nativeProjection s ℓ id (d+r+φ) x ≤
      v*cos φ-nativeProjection s ℓ id (d+r+φ) (d+r+φ) →
      v*cos (d+r-η)-nativeProjection s ℓ id η x = v*cos (d+r-η))
  refine ⟨sub_le_sub_left (projection_at_support c f t x) _,?_⟩
  intro hx
  have hv : nativeProjection s ℓ id η x = 0 := by
    refine exposed_vertex (ρ := d+r+φ) c hl ?_ hp ?_ (by linarith only [hx])
    · intro a ha
      obtain ⟨_,hlo,hhi⟩ := f.cone a ha
      exact ⟨by linarith [f.start,f.ref,t.hi],by linarith [t.lo]⟩
    · intro a ha h
      exact hw a ha (by linarith [(f.cone a ha).2.2,t.lo])
  rw [hv,sub_zero]

/-- Contact forces the initial tip to be tight on the reference line
and forces equality on every charged edge. -/
theorem saturated (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (t : Tilt s γ θ d r j φ j) (hv : 0 ≤ v)
    (hm : proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) ≤ v * cos d)
    (hz : z ∈ lid s ℓ id (d+r) v)
    (hcontact : proj (-φ) z ≤ proj (-φ) (fanStart s ℓ id γ θ u j)) :
    proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) = v * cos d ∧
    proj (-φ) z ≤ v * cos φ - nativeProjection s ℓ id (d+r+φ) (d+r+φ) ∧
    (∀ i ∈ s, θ < i → i < j →
      (if i < d+r+φ then ℓ i * sin (d+r+φ-i) else 0) = ℓ i * sin (φ+γ i)) := by
  have hc : 0 < factor θ d φ :=
    div_pos (cos_pos_of_mem_Ioo ⟨by linarith [t.lo,f.ref,f.start],t.hi⟩) f.cos_pos
  have ht : factor θ d φ * prior s ℓ θ d +
      nativeProjection s ℓ id (d+r+φ) (d+r+φ) ≤ stripProjection s ℓ id γ φ j := by
    unfold prior nativeProjection stripProjection
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ hi => term_comparison c f t hi
  have he : factor θ d φ * cos (θ-d) = cos (θ+φ) :=
    div_mul_cancel₀ _ f.cos_pos.ne'
  have hu := mul_le_mul_of_nonneg_left (root_term f t.lo t.hi.le) hv
  have hcost := congrArg (fun y => u*y) he
  have hz' := lid_ge (projection_at_support c f t) hz
  unfold fanStart at hcontact
  rw [proj_plus,loss_chain,frame_tilt,zero_mul,sub_zero] at hcontact
  rw [initial_projection] at hm ⊢
  have hb := mul_le_mul_of_nonneg_left hm hc.le
  refine ⟨le_antisymm hm ?_,by linarith only [hcontact, ht, hb, hu,hcost],?_⟩
  · apply le_of_mul_le_mul_left _ hc
    linarith only [hcontact, ht, hu, hcost, hz']
  · intro i hi hs hi'
    have hrev : stripProjection s ℓ id γ φ j ≤ factor θ d φ * prior s ℓ θ d +
        nativeProjection s ℓ id (d+r+φ) (d+r+φ) := by
      linarith only [hcontact, hb, hu, hcost, hz']
    unfold prior nativeProjection stripProjection at hrev
    rw [Finset.mul_sum,← Finset.sum_add_distrib] at hrev
    have hforce := force_term (fun _ h => term_comparison c f t h) hrev hi
    simpa only [ite_eq_right (not_le.mpr hs),ite_eq_left hi',mul_zero,zero_add] using hforce


/-- The hinge is the only edge allowed at the support directions of
the initial vertex. Every nonhinge developed edge turns strictly away
in the sum of the original and developed angles. -/
structure Hinge (s : Finset ℝ) (γ : ℝ → ℝ) (d r j η : ℝ) : Prop where
  low : ∀ a ∈ s, a = r → sin (η-a) = 0
  high : ∀ a ∈ s, a = 2*π+r → sin (η-a) = 0
  strict : ∀ a ∈ s, a ≤ j → a+γ a = d+r → sin (η-a) = 0

theorem force_parallel (f : Frame s γ θ d r j) (h : Hinge s γ d r j η)
    (hθ : θ = 0)
    (hl : ∀ a ∈ s, 0 < a ∧ 0 < ℓ a)
    (ht : φ = -d ∨ ∃ k ∈ s, θ < k ∧ k ≤ j ∧ γ k = -φ ∧ Tilt s γ θ d r j φ k)
    (he : ∀ a ∈ s, θ < a → a < j →
      (if a < d+r+φ then ℓ a * sin (d+r+φ-a) else 0) = ℓ a * sin (φ+γ a)) :
    ∀ a ∈ s, a ≤ d+r+φ → sin (η-a) = 0 := by
  intro a ha hh
  rcases ht with hh' | ⟨k,hk,hk',hkj,hγ,tk⟩
  · exact h.low a ha (by linarith [(f.cone a ha).2.1])
  have hpos : θ < a := hθ.symm ▸ (hl a ha).1
  have hak := hh.trans tk.reach
  have haj := hak.trans hkj
  rcases (f.arc a ha hpos haj).2.2.eq_or_lt with e | e
  · exact h.strict a ha haj e.symm
  have hak' : a < k := hak.lt_of_ne fun h => by rw [h] at e; linarith [tk.reach]
  have hQ : φ+γ a ≤ π/2 := by
    linarith [f.spread a ha hpos haj k hk hk' hkj]
  have hs := sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π/2) ≤ d+r+φ-a by linarith [pi_pos]) hQ (by linarith)
  have hforce := he a ha hpos (hak'.trans_le hkj)
  have hstrict := mul_lt_mul_of_pos_left hs (hl a ha).2
  rcases hh.eq_or_lt with e' | e'
  · rw [ite_eq_right (not_lt.mpr e'.ge)] at hforce
    rw [show d+r+φ-a = 0 by linarith, sin_zero, mul_zero] at hstrict
    exact False.elim (hstrict.ne hforce)
  · rw [ite_eq_left e'] at hforce
    exact False.elim (hstrict.ne hforce)

/-- A point shared by the two closed sets is on the lid hinge, and
the fan itself must have started at the selected root. The result
covers the case when the tilted separator has a different normal
from the physical hinge. -/
theorem fan_contact (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (h : Hinge s γ d r j η) (hl : ∀ a ∈ s, 0 < a ∧ 0 < ℓ a)
    (hv : 0 ≤ v)
    (hm : proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) ≤ v * cos d)
    (htight : proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) = v * cos d → θ = 0)
    (hb : proj d b < v * cos d)
    (hrib : ∀ a ∈ s, θ < a → a ≤ j →
       proj (γ a) b < proj (γ a) (fanStart s ℓ id γ θ u a))
    (hz : z ∈ lid s ℓ id (d+r) v) (hy : z ∈ fanTriangle s ℓ id γ θ u j b) :
    θ = 0 ∧ proj (d+r-η) z = v * cos (d+r-η) := by
  obtain ⟨φ,t,ht⟩ := choose_tilt f
  have hp : proj (-φ) b < proj (-φ) z := by
    rcases ht with he | ⟨a,ha,hθa,haj,hg,t'⟩
    · rw [he,neg_neg]
      exact hb.trans_le (hinge_line c f hz)
    · have hr := hrib a ha hθa haj
      rw [hg] at hr
      exact hr.trans_le (start_below (projection_bound c f t' hv hm) hz)
  have he : proj (-φ) z ≤ proj (-φ) (fanStart s ℓ id γ θ u j) := by
    by_contra! hf
    apply lt_irrefl (proj (-φ) z)
    refine tri_lt hy hf ?_ hp
    have hγ := t.positive j f.edge.1 f.edge.2 le_rfl
    rw [proj_plus,frame_tilt,zero_mul,zero_sub,add_comm (γ j) φ,id_eq]
    linarith only [hf,mul_nonneg (c.length j f.edge.1)
      (sin_nonneg_of_nonneg_of_le_pi hγ.1 hγ.2)]
  obtain ⟨h₁,h₂,h₃⟩ := saturated c f t hv hm hz he
  have hu := htight h₁
  have ha := force_parallel f h hu hl ht h₃
  exact ⟨hu,on_hinge c f t (fun a hh => (hl a hh).2) ha h.high hz h₂⟩


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {F : Angles.Fan V}

/-- The sum of original and developed angles increases strictly
after the hinge. When a native edge is first, contraction from
the root gives the same strict bound. -/
theorem only_first {k : ℕ} (h : 0 < k) (ha : k ≤ F.n)
    (hr : F.x 0 = θ)
    (hstep : d+r ≤ 2*θ ∨ (d+r = F.x 1+F.ψ 1 ∧ F.x 1 = η))
    (he : F.x k+F.ψ k = d+r) : F.x k = η := by
  rcases hstep with hs | hs
  · have ht := (F.contraction h ha).1
    rw [F.root,hr] at ht
    linarith
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k from h) with h₁ | h₁
  · rw [← h₁,hs.2]
  · linarith [(F.contraction h₁ ha).1,hs.1]

theorem positive_hinge (p : TurnedFan.Path s γ θ d r j F) : Hinge s γ d r j r := by
  refine ⟨fun _ _ h => by rw [h,sub_self,sin_zero],?_,?_⟩
  · intro a _ ha
    rw [ha,show r-(2*π+r) = -(2*π) by ring,sin_neg,sin_two_pi,neg_zero]
  · intro a ha haj he
    suffices a = r by rw [this,sub_self,sin_zero]
    rcases le_or_gt a θ with hn | hn
    · rw [p.before a ha hn] at he
      linarith [(p.cone a ha).1,(p.cone a ha).2.1]
    obtain ⟨k,h0,hk,hx,hψ⟩ := p.developed a ha hn haj
    rw [← hx]
    apply only_first (d := d) (r := r) h0 hk p.root _ (by rw [hx,hψ,he])
    rcases p.span with h | h
    · exact Or.inl h.1
    · exact Or.inr ⟨by rw [h.2.2.1,h.2.2.2.1,add_comm],h.2.2.1⟩

/-- Forward and reverse walks when the reference direction is the
native root normal. This includes the exceptional large negative turn. -/
theorem original_frame (c : Cap s ℓ id) (p : Assembly.Prefix s γ θ r j F) :
    Frame s γ θ 0 r j := by
  refine ⟨p.near.1,by linarith [pi_pos],by simpa using p.near.2,
    ⟨p.edge.1,p.edge.2.1⟩,fun i hi => ⟨(c.angle i hi).1,p.cone i hi⟩,p.before,?_,?_⟩
  · intro a ha hn hj
    obtain ⟨h₀,h₁,h₂⟩ := p.angle_bounds ha hn hj
    exact ⟨by linarith [p.edge.2.2],by linarith [p.edge.2.2,p.near.2],by linarith⟩
  · intro a ha hn hj y hy hm hyj
    exact (p.spread ha hn hj hy hm hyj).le

theorem original_hinge (c : Cap s ℓ id) (p : Assembly.Prefix s γ θ r j F)
    (hl : ∀ a ∈ s, 0 < a)
    (hcap : ∀ a ∈ s, η ≤ a ∧ a ≤ 2*π+η)
    (hs : (0 < r ∧ r ≤ η) ∨ (η ≤ r ∧ r ≤ 0))
    (hfirst : 2*θ < r → F.x 1 = η) : Hinge s γ 0 r j η := by
  refine ⟨?_,?_,?_⟩
  · intro a ha h
    have he : a = η := by
      rcases hs with hs | hs
      · linarith [(hcap a ha).1,hs.2]
      · linarith [hl a ha,hs.2]
    rw [he,sub_self,sin_zero]
  · intro a ha h
    have he : a = 2*π+η := by
      rcases hs with hs | hs
      · have hc : a ≤ 2*π := (c.angle a ha).2
        linarith [hs.1]
      · linarith [(hcap a ha).2,hs.1]
    rw [he,show η-(2*π+η) = -(2*π) by ring,sin_neg,sin_two_pi,neg_zero]
  · intro a ha haj he
    suffices a = η by rw [this,sub_self,sin_zero]
    rcases le_or_gt a θ with hn | hn
    · rw [p.before a ha hn] at he
      linarith [(p.cone a ha).1,hl a ha]
    obtain ⟨k,h0,hk,hx,hψ⟩ := p.developed a ha hn haj
    rw [← hx]
    apply only_first (d := 0) (r := r) h0 hk p.root _ (by rw [hx,hψ,he])
    rcases le_or_gt r (2*θ) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by simpa using p.hinge.resolve_left (not_le.mpr h),hfirst h⟩

theorem root_projection {h a A : ℝ} (hh : 0 < h) (ha : a ≤ A)
    (c : Cap s ℓ id) (p : Assembly.Prefix s γ θ r j F) :
    proj 0 (Assembly.afterVertex s ℓ θ + frame θ (U h a) 0) ≤ U h A * cos 0 ∧
    (proj 0 (Assembly.afterVertex s ℓ θ + frame θ (U h a) 0) = U h A * cos 0 → θ = 0) := by
  have hπ : θ ≤ π := by linarith [p.near.2,pi_pos]
  have hn := Assembly.native_x c hπ
  have ho := (mul_le_of_le_one_right (offset_pos hh a).le (cos_le_one θ)).trans (offset_mono hh ha)
  rw [proj_plus,frame_proj,zero_sub,cos_neg,zero_mul,add_zero,cos_zero,mul_one]
  have he : proj 0 (Assembly.afterVertex s ℓ θ) = (Assembly.afterVertex s ℓ θ).1 := by
    simp [proj]
  rw [he]
  refine ⟨by linarith only [hn,ho],?_⟩
  intro eq
  rcases p.near.1.eq_or_lt with h | h
  · exact h.symm
  · have hlt := mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ h)
      (offset_pos hh a)
    rw [cos_zero] at hlt
    linarith only [eq,hn,hlt,offset_mono hh ha]


end Prismatoid.Contacts
