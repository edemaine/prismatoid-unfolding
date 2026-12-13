import PrismatoidAssembly

/-!
A common tilted comparison for the fan carrying the hinge and the
other nearby fans in prescribed-base.tex. In the coordinates of the
travel frame the root tip is (v,0). The lid is reflected by d+r and
the supporting line is normal to n_d. The proof allows θ-d < 0 at the
initial fan, whose native prefix is empty. The actual projection is
along n_{-φ}, where φ = λ-d may have either sign.
-/

noncomputable section

namespace Prismatoid.TurnedFan

open Petals Real

variable {s : Finset ℝ} {ℓ γ : ℝ → ℝ} {θ d r j i φ u v x : ℝ} {b : Point}

structure Frame (s : Finset ℝ) (γ : ℝ → ℝ) (θ d r j : ℝ) : Prop where
  start : 0 ≤ θ
  ref : d < π/2
  near : θ-d < π/2
  edge : j ∈ s ∧ θ < j
  cone : ∀ i ∈ s, d ≤ i ∧ r ≤ i ∧ i ≤ 2*π+r
  before : ∀ i ∈ s, i ≤ θ → γ i = i
  arc : ∀ i ∈ s, θ < i → i ≤ j →
      θ-γ i < π/2 ∧ γ i-d ≤ π ∧ d+r ≤ i+γ i
  spread : ∀ i ∈ s, θ < i → i ≤ j →
    ∀ k ∈ s, θ < k → k ≤ j → γ i - γ k ≤ π/2

def prior (s : Finset ℝ) (ℓ : ℝ → ℝ) (θ d : ℝ) :=
  ∑ i ∈ s, if i ≤ θ then ℓ i * sin (i-d) else 0

def factor (θ d φ : ℝ) := cos (θ+φ) / cos (θ-d)

theorem Frame.cos_pos (f : Frame s γ θ d r j) : 0 < cos (θ-d) :=
  cos_pos_of_mem_Ioo ⟨by linarith [f.start,f.ref],f.near⟩

theorem root_term (f : Frame s γ θ d r j) (hl : 0 ≤ d+φ)
    (hm : θ+φ ≤ π/2) : factor θ d φ * cos d ≤ cos φ := by
  have h0 := sin_nonneg_of_nonneg_of_le_pi f.start
    (show θ ≤ π by linarith [f.ref,f.near])
  have hs := sin_nonneg_of_nonneg_of_le_pi hl
    (show d+φ ≤ π by linarith [f.ref,f.start])
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ f.cos_pos]
  rw [cos_add,cos_sub]
  rw [add_comm d φ,sin_add] at hs
  linarith only [mul_nonneg h0 hs]

theorem native_term (f : Frame s γ θ d r j) (hl : 0 ≤ d+φ)
    (hm : θ+φ ≤ π/2) (hd : d ≤ i) (hi : i ≤ θ) :
    factor θ d φ * sin (i-d) + sin (d+φ) ≤ sin (φ+i) := by
  have hy : 0 ≤ θ-i := sub_nonneg.mpr hi
  have hc := cos_le_cos_of_nonneg_of_le_pi hy (show θ-d ≤ π by linarith [f.near,pi_pos])
    (show θ-i ≤ θ-d by linarith)
  have hs := sin_nonneg_of_nonneg_of_le_pi hl (show d+φ ≤ π by linarith [pi_pos])
  rw [← le_sub_iff_add_le, factor,div_mul_eq_mul_div,div_le_iff₀ f.cos_pos]
  have hbase : sin (φ+i)*cos (θ-d) - cos (θ+φ)*sin (i-d) =
      sin (d+φ)*cos (θ-i) := by
    rw [sin_add,cos_sub,cos_add,sin_sub,sin_add,cos_sub]
    ring
  linarith only [hbase, mul_le_mul_of_nonneg_left hc hs]

/-- The conditions a given tilt must satisfy through the queried edge. -/
structure Tilt (s : Finset ℝ) (γ : ℝ → ℝ) (θ d r j φ x : ℝ) : Prop where
  lo : 0 ≤ d+φ
  hi : θ+φ < π/2
  reach : d+r+φ ≤ x
  start : θ < x
  stop : x ≤ j
  positive : ∀ i ∈ s, θ < i → i ≤ j → 0 ≤ φ+γ i ∧ φ+γ i ≤ π
  compare : ∀ i ∈ s, θ < i → i < d+r+φ → φ+γ i ≤ π/2

theorem projection_at_support (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (t : Tilt s γ θ d r j φ x) (z : ℝ) :
    nativeProjection s ℓ id (d+r+φ) z ≤ nativeProjection s ℓ id (d+r+φ) (d+r+φ) := by
  have hi (i) (hi : i ∈ s) (ha : i < d+r+φ) : d+r+φ-i ≤ π/2 := by
    by_cases h : i ≤ θ
    · linarith [(f.cone i hi).1, (f.cone i hi).2.1, t.hi]
    · have hu := (f.arc i hi (not_le.mp h) ((ha.trans_le t.reach).le.trans t.stop)).2.2
      linarith [t.compare i hi (not_le.mp h) ha]
  have hp := cap_comparison (ψ := fun i => -i) (φ := d+r+φ) c
    (ρ := d+r+φ) (x := d+r+φ)
    (fun i h => by simp only [id]; linarith [(f.cone i h).2.2,t.lo])
    le_rfl
    (fun i h h' => by
      change i < d+r+φ at h'
      exact ⟨by linarith,by linarith [pi_pos,hi i h h']⟩)
    (fun i h h' => by
      simp only [id,← sub_eq_add_neg]
      exact ⟨le_rfl,hi i h h'⟩) z
  simpa only [stripProjection,nativeProjection,sub_eq_add_neg,id] using hp

theorem term_comparison (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (t : Tilt s γ θ d r j φ x) (hi : i ∈ s) :
    factor θ d φ * (if i ≤ θ then ℓ i * sin (i-d) else 0) +
      (if i < d+r+φ then ℓ i * sin (d+r+φ-i) else 0) ≤
      if i < x then ℓ i * sin (φ+γ i) else 0 := by
  have hL := c.length i hi
  by_cases hu : i ≤ θ
  · have hh := f.cone i hi
    have hc := native_term f t.lo t.hi.le hh.1 hu
    rw [ite_eq_left hu,ite_eq_left (hu.trans_lt t.start), f.before i hi hu]
    have he := mul_le_mul_of_nonneg_left hc hL
    by_cases ha : i < d+r+φ
    · rw [ite_eq_left ha]
      have hs := sin_le_sin_of_le_of_le_pi_div_two
        (show -(π/2) ≤ d+r+φ-i by linarith [pi_pos])
        (show d+φ ≤ π/2 by linarith [hh.1,t.hi]) (by linarith [hh.2.1])
      linarith only [he,mul_le_mul_of_nonneg_left hs hL]
    · rw [ite_eq_right ha]
      have hs := sin_nonneg_of_nonneg_of_le_pi t.lo (by linarith [hh.1,t.hi,pi_pos])
      linarith only [he,mul_nonneg hL hs]
  rw [ite_eq_right hu,mul_zero,zero_add]
  by_cases ha : i < x
  · rw [ite_eq_left ha]
    have hij := ha.le.trans t.stop
    have hp := t.positive i hi (not_le.mp hu) hij
    by_cases hn : i < d+r+φ
    · rw [ite_eq_left hn]
      exact mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [pi_pos]) (t.compare i hi (not_le.mp hu) hn)
        (by linarith [(f.arc i hi (not_le.mp hu) hij).2.2])) hL
    · rw [ite_eq_right hn]
      exact mul_nonneg hL (sin_nonneg_of_nonneg_of_le_pi hp.1 hp.2)
  · rw [ite_eq_right ha,ite_eq_right (show ¬ i < d+r+φ from fun h => ha (h.trans_le t.reach))]

/-- Express the support hypothesis using the actual first endpoint. -/
theorem initial_projection (s : Finset ℝ) (ℓ : ℝ → ℝ) (θ d u : ℝ) :
    proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) =
    u*cos (θ-d) - prior s ℓ θ d := by
  rw [proj_plus,frame_proj,show d-θ = -(θ-d) by ring,cos_neg,zero_mul,add_zero]
  suffices proj d (Assembly.afterVertex s ℓ θ) = -prior s ℓ θ d by linarith
  induction s using Finset.induction_on with
  | empty => simp [proj,Assembly.afterVertex,prior]
  | @insert i s hi ih =>
    unfold Assembly.afterVertex prior at *
    rw [Finset.sum_insert hi,Finset.sum_insert hi,proj_plus,ih]
    by_cases h : i ≤ θ
    · rw [ite_eq_left h,ite_eq_left h,frame_proj,← neg_sub i d,sin_neg]
      ring
    · simp [h,proj]

theorem projection_bound (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (t : Tilt s γ θ d r j φ x) (hv : 0 ≤ v)
    (hm : proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) ≤ v * cos d) :
    LidBound s ℓ id γ θ (d+r) u v φ x := by
  have hc : 0 < factor θ d φ :=
    div_pos (cos_pos_of_mem_Ioo ⟨by linarith [t.lo,f.ref,f.start],t.hi⟩) f.cos_pos
  have ht : factor θ d φ * prior s ℓ θ d +
      nativeProjection s ℓ id (d+r+φ) (d+r+φ) ≤ stripProjection s ℓ id γ φ x := by
    unfold prior nativeProjection stripProjection
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ hi => term_comparison c f t hi
  have he : factor θ d φ * cos (θ-d) = cos (θ+φ) :=
    div_mul_cancel₀ _ f.cos_pos.ne'
  rw [initial_projection] at hm
  intro z
  linarith only [projection_at_support c f t z, ht, mul_le_mul_of_nonneg_left hm hc.le,
    mul_le_mul_of_nonneg_left (root_term f t.lo t.hi.le) hv,
    congrArg (fun y => u*y) he]

/-- No case split on the sign of the hinge rotation. Choose the least
developed angle up to the queried edge if it is below d. -/
theorem choose_tilt (f : Frame s γ θ d r j) :
    ∃ φ, Tilt s γ θ d r j φ j ∧
      (φ = -d ∨ ∃ k ∈ s, θ < k ∧ k ≤ j ∧ γ k = -φ ∧ Tilt s γ θ d r j φ k) := by
  let active := s.filter fun i => θ < i ∧ i ≤ j
  have mem (i) (hi : i ∈ s) (ha : θ < i) (he : i ≤ j) : i ∈ active :=
    Finset.mem_filter.mpr ⟨hi,ha,he⟩
  obtain ⟨hj,hθj⟩ := f.edge
  obtain ⟨k,hk,hm⟩ := Finset.exists_min_image active γ ⟨j,mem j hj hθj le_rfl⟩
  obtain ⟨hks,hkθ,hkj⟩ := Finset.mem_filter.mp hk
  rcases le_or_gt d (γ k) with hl | hl
  · refine ⟨-d,⟨by linarith,by linarith [f.near],by linarith [(f.cone j hj).2.1],
      hθj,le_rfl,?_,?_⟩,Or.inl rfl⟩
    · intro i hi hai hij
      exact ⟨by linarith [hm i (mem i hi hai hij)],
        by linarith [(f.arc i hi hai hij).2.1]⟩
    · intro i hi _ hr
      exfalso
      linarith [(f.cone i hi).2.1]
  · have hkturn := f.arc k hks hkθ hkj
    have ht (x) (ha : k ≤ x) (hb : x ≤ j) : Tilt s γ θ d r j (-γ k) x := by
      refine ⟨by linarith,by linarith [hkturn.1],by linarith [hkturn.2.2],
        hkθ.trans_le ha,hb,?_,?_⟩
      · intro i hi hai hij
        exact ⟨by linarith [hm i (mem i hi hai hij)],
          by linarith [f.spread i hi hai hij k hks hkθ hkj,pi_pos]⟩
      · intro i hi hai hlt
        have hij : i ≤ j := by linarith [hkturn.2.2]
        linarith [f.spread i hi hai hij k hks hkθ hkj]
    exact ⟨-γ k,ht j hkj le_rfl,Or.inr
      ⟨k,hks,hkθ,hkj,by simp,ht k le_rfl hkj⟩⟩

theorem hinge_line (c : Cap s ℓ id) (f : Frame s γ θ d r j) {z : Point}
    (hz : z ∈ lid s ℓ id (d+r) v) : v * cos d ≤ proj d z := by
  have hx : ∀ x, nativeProjection s ℓ id (d+r+(-d)) x ≤ 0 := by
    intro x
    have hp : nativeProjection s ℓ id (d+r+(-d)) x ≤
        stripProjection s ℓ id id 0 (d+r+(-d)) := by
      refine cap_comparison c ?_ le_rfl ?_ ?_ _
      · intro i hi
        simp only [id]
        linarith [(f.cone i hi).2.2]
      · intro i hi h
        exfalso
        simp only [id] at h
        linarith [(f.cone i hi).2.1]
      · intro i hi h
        exfalso
        simp only [id] at h
        linarith [(f.cone i hi).2.1]
    have he : stripProjection s ℓ id id 0 (d+r+(-d)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact ite_eq_right (show ¬ id i < d+r+(-d) by simp only [id]; linarith [(f.cone i hi).2.1])
    exact hp.trans_eq he
  simpa using lid_ge hx hz

/-- Nonoverlap of a closed fan triangle and the full reflected lid.
The common pivot lies strictly on the triangle side of the line. -/
theorem separates (c : Cap s ℓ id) (f : Frame s γ θ d r j) (hv : 0 ≤ v)
    (hm : proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) ≤ v * cos d)
    (hb : proj d b < v * cos d)
    (hrib : ∀ i ∈ s, θ < i → i ≤ j →
       proj (γ i) b < proj (γ i) (fanStart s ℓ id γ θ u i)) :
    ∃ φ, 0 < cos φ ∧ ∀ z ∈ lid s ℓ id (d+r) v,
      proj (-φ) b < proj (-φ) z ∧ ∀ y ∈ fanTriangle s ℓ id γ θ u j b,
        proj (-φ) y ≤ proj (-φ) z := by
  obtain ⟨φ,t,ht⟩ := choose_tilt f
  refine ⟨φ,cos_pos_of_mem_Ioo ⟨by linarith [t.lo,f.ref],by linarith [f.start,t.hi]⟩,?_⟩
  intro z hz
  have hj := start_below (projection_bound c f t hv hm) hz
  have hp : proj (-φ) b < proj (-φ) z := by
    rcases ht with he | ⟨i,hi,hθi,hij,hg,t'⟩
    · rw [he,neg_neg]
      exact hb.trans_le (hinge_line c f hz)
    · have hr := hrib i hi hθi hij
      rw [hg] at hr
      exact hr.trans_le (start_below (projection_bound c f t' hv hm) hz)
  refine ⟨hp,?_⟩
  intro y hy
  refine tri_le hy hj ?_ hp.le
  have hγ := t.positive j f.edge.1 f.edge.2 le_rfl
  rw [proj_plus,frame_tilt,zero_mul,zero_sub,add_comm (γ j) φ,id_eq]
  linarith only [hj,mul_nonneg (c.length j f.edge.1)
    (sin_nonneg_of_nonneg_of_le_pi hγ.1 hγ.2)]


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {f : Angles.Fan V}

/-- In the first alternative, every edge is within π/2 of the fan root.
In the second, every edge is within π/2 of the first upper event,
which may be more than π/2 from the root. -/
structure Path (s : Finset ℝ) (γ : ℝ → ℝ) (θ d r j : ℝ) (f : Angles.Fan V) : Prop where
  root : f.x 0 = θ
  start : 0 ≤ θ
  ref : d < π/2
  near : θ-d < π/2
  edge : j ∈ s ∧ θ < j
  cone : ∀ i ∈ s, d ≤ i ∧ r ≤ i ∧ i ≤ 2*π+r
  before : ∀ i ∈ s, i ≤ θ → γ i = i
  developed : ∀ i ∈ s, θ < i → i ≤ j →
    ∃ k : ℕ, 0 < k ∧ k ≤ f.n ∧ f.x k = i ∧ f.ψ k = γ i
  span : (d+r ≤ 2*θ ∧ j ≤ θ+π/2) ∨
    (θ = 0 ∧ 0 ≤ d ∧ f.x 1 = r ∧ f.ψ 1 = d ∧ j ≤ r+π/2)

theorem Path.angles (p : Path s γ θ d r j f)
    (hi : i ∈ s) (ha : θ < i) (hb : i ≤ j) :
    θ-γ i < π/2 ∧ γ i-d ≤ π ∧ d+r ≤ i+γ i := by
  obtain ⟨k,h0,hk,hx,he⟩ := p.developed i hi ha hb
  rcases p.span with ⟨hs,hn⟩ | ⟨ht,hd,hr,hψ,hj⟩
  · obtain ⟨h₁,h₂⟩ := f.contraction h0 hk
    rw [f.root,p.root,hx,he] at h₁ h₂
    exact ⟨by linarith,by linarith [p.near],by linarith⟩
  · rcases Nat.eq_or_lt_of_le (show 1 ≤ k from h0) with h | h
    · rw [h,he] at hψ
      rw [h,hx] at hr
      exact ⟨by linarith [pi_pos],by linarith [pi_pos],by linarith⟩
    obtain ⟨h₁,h₂⟩ := f.contraction h hk
    rw [hψ,hr,hx,he] at h₁ h₂
    exact ⟨by linarith,by linarith [pi_pos],by linarith⟩

theorem Path.width (p : Path s γ θ d r j f) (hi : i ∈ s) (ha : θ < i) :
    j-i ≤ π/2 := by
  rcases p.span with h | h
  · linarith [h.2]
  · linarith [h.2.2.2.2,(p.cone i hi).2.1]

theorem Path.frame (p : Path s γ θ d r j f) : Frame s γ θ d r j := by
  refine ⟨p.start,p.ref,p.near,p.edge,p.cone,p.before,fun _ => p.angles,?_⟩
  intro i hi ha hb z hz hc hd
  obtain ⟨k,_,hk,hx,he⟩ := p.developed i hi ha hb
  obtain ⟨m,_,hm,hy,hg⟩ := p.developed z hz hc hd
  rcases lt_trichotomy k m with h | h | h
  · linarith [(f.contraction h hm).1,p.width hi ha]
  · rw [h] at he
    linarith [pi_pos]
  · linarith [(f.contraction h hk).2,p.width hz hc]

theorem path_separator {h : ℝ} {g : ℝ → ℝ} (hh : 0 < h)
    (c : Cap s ℓ id) (p : Path s γ θ d r j f)
    (hm : proj d (Assembly.afterVertex s ℓ θ + frame θ (U h (-g θ)) 0)
      ≤ U h (-g 0) * cos d)
    (hb : proj d b < U h (-g 0) * cos d)
    (hrib : ∀ k ∈ s, θ < k → k ≤ j → ∃ q : ℝ,
      fanStart s ℓ id γ θ (U h (-g θ)) k = b + frame (γ k) (√(h^2+g k^2)) q) :
    ∃ φ, 0 < cos φ ∧ ∀ z ∈ lid s ℓ id (d+r) (U h (-g 0)),
      proj (-φ) b < proj (-φ) z ∧ ∀ y ∈ fanTriangle s ℓ id γ θ (U h (-g θ)) j b,
        proj (-φ) y ≤ proj (-φ) z := by
  apply separates c p.frame (offset_pos hh _).le hm hb
  intro k hk hl hr
  obtain ⟨q,hq⟩ := hrib k hk hl hr
  rw [hq,proj_plus,Assembly.proj_own]
  exact lt_add_of_pos_right _ (Real.sqrt_pos.mpr (by positivity))


end Prismatoid.TurnedFan
