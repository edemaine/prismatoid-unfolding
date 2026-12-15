import PrismatoidFanMotion

/-!
Input data for one polygon in a cyclic angular chart. The normal
angles are in (0,2π], with a possible edge at the seam listed last.
The vertex immediately after the seam is the origin. The body and
both incident vertices at every direction are constructed from the
edge vectors. Their support properties follow from the cyclic sum.
-/

noncomputable section

namespace Prismatoid.Polygon

open Set Real Petals Sectors ArcTest FanMotion Assembly

variable {s : Finset ℝ} {ℓ γ : ℝ → ℝ} {x y r : ℝ} {a b : Point}

structure Cycle (s : Finset ℝ) (ℓ : ℝ → ℝ) : Prop where
  cap : Cap s ℓ id
  strict : ∀ i ∈ s, 0 < i ∧ 0 < ℓ i

def before (s : Finset ℝ) (ℓ : ℝ → ℝ) := chain s ℓ id id
def body (s : Finset ℝ) (ℓ : ℝ → ℝ) := convexHull ℝ (range (before s ℓ))

theorem compact (s : Finset ℝ) (ℓ : ℝ → ℝ) : IsCompact (body s ℓ) := by
  apply Set.Finite.isCompact_convexHull
  let g (t : Finset ℝ) := ∑ i ∈ t, frame i 0 (ℓ i)
  apply ((Finset.finite_toSet s.powerset).image g).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨s.filter (· < x),Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
  simp [g,Finset.sum_filter,before,chain]

theorem convex (s : Finset ℝ) (ℓ : ℝ → ℝ) : Convex ℝ (body s ℓ) :=
  convex_convexHull _ _

theorem before_mem (s : Finset ℝ) (ℓ : ℝ → ℝ) (x : ℝ) :
    before s ℓ x ∈ body s ℓ :=
  subset_convexHull ℝ _ (mem_range_self x)

theorem Cycle.start (c : Cycle s ℓ) : afterVertex s ℓ 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact ite_eq_right (not_le.mpr (c.strict i hi).1)

theorem Cycle.finish (c : Cycle s ℓ) : afterVertex s ℓ (2*π) = 0 := by
  have he : afterVertex s ℓ (2*π) = ∑ i ∈ s, frame i 0 (ℓ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_left (c.cap.angle _ hi).2
  rw [he]
  have h₁ : ∑ i ∈ s, ℓ i * sin i = 0 := c.cap.closedX
  have h₂ : ∑ i ∈ s, ℓ i * cos i = 0 := c.cap.closedY
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,frame,Finset.sum_neg_distrib,h₁,h₂]

theorem chain_step (γ : ℝ → ℝ) (hx : x ∈ s) :
    (∑ i ∈ s, if i ≤ x then frame (γ i) 0 (ℓ i) else 0) =
      chain s ℓ id γ x + frame (γ x) 0 (ℓ x) := by
  have e : frame (γ x) 0 (ℓ x) =
      ∑ i ∈ s, if i = x then frame (γ i) 0 (ℓ i) else 0 := by simp [hx]
  rw [e,chain,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i x with h | h | h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']

theorem step (hx : x ∈ s) :
    afterVertex s ℓ x = before s ℓ x + frame x 0 (ℓ x) := chain_step id hx

theorem no_step (hx : x ∉ s) : afterVertex s ℓ x = before s ℓ x := by
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≠ x := fun e => hx (e ▸ hi)
  simp [le_iff_lt_or_eq,h]

theorem after_eq_before (ho : x < y) (hg : ∀ i ∈ s, i < y → i ≤ x) :
    afterVertex s ℓ x = before s ℓ y := same_vertex le_rfl ho hg

theorem right_interval (s : Finset ℝ) (hx : x < 2*π) :
    ∃ y ∈ Ioc x (2*π), y-x < π ∧ ∀ i ∈ s, i < y → i ≤ x := by
  let t := insert (2*π) (s.filter (x < ·))
  have hn : t.Nonempty := Finset.insert_nonempty _ _
  let m := t.min' hn
  have h₁ : x < m := by
    have hm : m ∈ t := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact hm.symm ▸ hx
    · exact (Finset.mem_filter.mp hm).2
  have h₂ : m ≤ 2*π := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨min m (x+π/2),⟨lt_min h₁ (by linarith [pi_pos]),
    (min_le_left _ _).trans h₂⟩,by linarith [min_le_right m (x+π/2),pi_pos],?_⟩
  intro i hi hy
  by_contra! he
  exact hy.not_ge ((min_le_left _ _).trans (show m ≤ i from
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi,he⟩))))

theorem left_interval (s : Finset ℝ) (hx : 0 < x) :
    ∃ y ∈ Ico 0 x, x-y < π ∧ ∀ i ∈ s, i < x → i < y := by
  let t := insert (0 : ℝ) (s.filter (· < x))
  have hn : t.Nonempty := Finset.insert_nonempty _ _
  let m := t.max' hn
  have h₁ : m < x := by
    have hm : m ∈ t := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact hm.symm ▸ hx
    · exact (Finset.mem_filter.mp hm).2
  have h₂ : 0 ≤ m := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  let y := max ((m+x)/2) (x-π/2)
  have h₃ : (m+x)/2 ≤ y := le_max_left _ _
  have h₄ : x-π/2 ≤ y := le_max_right _ _
  refine ⟨y,⟨by linarith,max_lt (by linarith) (by linarith [pi_pos])⟩,by linarith [pi_pos],?_⟩
  intro i hi hi'
  have hm : i ≤ m :=
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi,hi'⟩))
  linarith

/-- A prefix ending just before the edge with normal x maximizes
projection in direction x. For a long interval the closed edge sum
replaces the interval by the complementary one. -/
theorem Cycle.maximal (c : Cycle s ℓ) (hx : x ∈ Icc 0 (2*π)) (y : ℝ) :
    proj x (before s ℓ y) ≤ proj x (before s ℓ x) := by
  let f (i : ℝ) := ℓ i * sin (x-i)
  let F (z i : ℝ) := if i < z then f i else 0
  have hsum : ∑ i ∈ s, f i = 0 := c.cap.closedProjection x
  have hneg (i) (hi : i ∈ s) (ha : x ≤ i) (hb : i ≤ x+π) : f i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (c.strict _ hi).2.le
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  have hpos (i) (hi : i ∈ s) (ha : x-π ≤ i) (hb : i ≤ x) : 0 ≤ f i :=
    mul_nonneg (c.strict _ hi).2.le
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  simp only [before,proj_chain,id]
  have h₀ (r : ℝ) (hr : r ∉ Icc (0 : ℝ) (2*π)) : (∑ i ∈ s, F r i) = 0 := by
    rcases lt_or_ge r 0 with h | h
    · exact Finset.sum_eq_zero fun i hi => ite_eq_right
        (not_lt.mpr (h.trans (c.strict i hi).1).le)
    · have h' : 2*π < r := not_le.mp fun z => hr ⟨h,z⟩
      refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hsum
      exact ite_eq_left (lt_of_le_of_lt (show i ≤ 2*π from (c.cap.angle i hi).2) h')
  change ∑ i ∈ s, F y i ≤ ∑ i ∈ s, F x i
  suffices ∀ r ∈ Icc (0 : ℝ) (2*π), ∑ i ∈ s, F r i ≤ ∑ i ∈ s, F x i by
    by_cases hy : y ∈ Icc (0 : ℝ) (2*π)
    · exact this y hy
    have hzero : ∑ i ∈ s, F 0 i = 0 :=
      Finset.sum_eq_zero fun _ hi => ite_eq_right (not_lt.mpr (c.strict _ hi).1.le)
    rw [h₀ y hy,← hzero]
    exact this 0 ⟨le_rfl,by linarith [pi_pos]⟩
  intro r hr
  have hr₁ := hr.1
  have hr₂ := hr.2
  by_cases h : x+π < r
  · suffices ∑ i ∈ s, F r i ≤ (∑ i ∈ s, F x i) + ∑ i ∈ s, f i by simpa [hsum] using this
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hx' : i < x
    · have hp := hpos i hi (by linarith [(c.strict i hi).1]) hx'.le
      simp [F,hx',show i < r by linarith [pi_pos],hp]
    rw [show F x i = 0 by exact ite_eq_right hx',zero_add]
    unfold F
    split
    · exact le_rfl
    · next hi' =>
      have hi'' : i ≤ 2*π := (c.cap.angle i hi).2
      unfold f
      rw [← sin_add_two_pi]
      exact mul_nonneg (c.strict _ hi).2.le
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith))
  by_cases h' : r < x-π
  · suffices (∑ i ∈ s, F r i) + ∑ i ∈ s, f i ≤ ∑ i ∈ s, F x i by simpa [hsum] using this
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hi'' : i ≤ 2*π := (c.cap.angle i hi).2
    have hx' : π ≤ x := by linarith
    by_cases hy : i < r
    · have h₁ : f i ≤ 0 := by
        unfold f
        rw [← sin_sub_two_pi]
        exact mul_nonpos_of_nonneg_of_nonpos (c.strict _ hi).2.le
          (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2,(c.strict _ hi).1])
            (by linarith))
      simp [F,hy,show i < x by linarith [pi_pos],h₁]
    rw [show F r i = 0 by exact ite_eq_right hy,zero_add]
    unfold F
    split
    · exact le_rfl
    · next hnx => exact hneg i hi (le_of_not_gt hnx) (by linarith)
  apply Finset.sum_le_sum
  intro i hi
  unfold F
  split
  · next hy =>
    split
    · exact le_rfl
    · next hnx => exact hneg i hi (le_of_not_gt hnx) (by linarith)
  · next hy =>
    split
    · next hx' => exact hpos i hi (by linarith) hx'.le
    · exact le_rfl


theorem Cycle.exposed (c : Cycle s ℓ) (hx : x ∈ Icc 0 (2*π)) :
    Supports (body s ℓ) x (before s ℓ x) := by
  refine ⟨before_mem _ _ _,fun p hp => hull_le hp ?_⟩
  rintro _ ⟨y,rfl⟩
  exact c.maximal hx y

theorem Cycle.outgoing (c : Cycle s ℓ) (hx : x ∈ Ico 0 (2*π)) :
    Outgoing (body s ℓ) x (afterVertex s ℓ x) := by
  obtain ⟨y,hy,hw,hg⟩ := right_interval s hx.2
  have he : afterVertex s ℓ x = before s ℓ y := after_eq_before hy.1 hg
  have h₁ := c.exposed (show y ∈ Icc 0 (2*π) from ⟨hx.1.trans hy.1.le,hy.2⟩)
  have h₂ := c.exposed (show x ∈ Icc 0 (2*π) from ⟨hx.1,hx.2.le⟩)
  have hproj : proj x (afterVertex s ℓ x) = proj x (before s ℓ x) := by
    by_cases h : x ∈ s
    · rw [step h,proj_edge]
    · rw [no_step h]
  have h₃ : Supports (body s ℓ) x (afterVertex s ℓ x) :=
    ⟨he.symm ▸ h₁.1,fun p hp => (h₂.2 p hp).trans_eq hproj.symm⟩
  refine ⟨h₃,?_⟩
  intro p hp
  have hpx := le_antisymm (h₃.2 p hp.1) (hp.2 _ h₃.1)
  have hpy := h₁.2 p hp.1
  rw [← he,proj_rotate y x p,proj_rotate y x (afterVertex s ℓ x),hpx] at hpy
  exact le_of_mul_le_mul_right (le_of_add_le_add_left hpy)
    (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hy.1) hw)

theorem Cycle.incoming (c : Cycle s ℓ) (hx : x ∈ Ioc 0 (2*π)) :
    Incoming (body s ℓ) x (before s ℓ x) := by
  obtain ⟨y,hy,hw,hg⟩ := left_interval s hx.1
  have he : before s ℓ y = before s ℓ x := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : i < x ↔ i < y := ⟨hg i hi, fun h => h.trans hy.2⟩
    simp [h]
  have h₁ := c.exposed (show y ∈ Icc 0 (2*π) from ⟨hy.1,hy.2.le.trans hx.2⟩)
  have h₂ := c.exposed (show x ∈ Icc 0 (2*π) from ⟨hx.1.le,hx.2⟩)
  refine ⟨h₂,?_⟩
  intro p hp
  have hpx := le_antisymm (h₂.2 p hp.1) (hp.2 _ h₂.1)
  have hpy := h₁.2 p hp.1
  rw [he,proj_rotate y x p,proj_rotate y x (before s ℓ x),hpx] at hpy
  exact le_of_mul_le_mul_right
    (by linarith only [hpy] : tangent x (before s ℓ x) * -sin (y-x) ≤ tangent x p * -sin (y-x))
    (neg_pos.mpr (sin_neg_of_neg_of_neg_pi_lt (by linarith [hy.2]) (by linarith)))

theorem Cycle.incoming_seam (c : Cycle s ℓ) :
    Incoming (body s ℓ) 0 (before s ℓ (2*π)) := by
  have h := c.incoming (show 2*π ∈ Ioc 0 (2*π) from ⟨by linarith [pi_pos],le_rfl⟩)
  simpa [Incoming,Supports,tangent,proj,cos_add_pi_div_two,sin_add_pi_div_two] using h

theorem Cycle.outgoing_seam (c : Cycle s ℓ) :
    Outgoing (body s ℓ) (2*π) (afterVertex s ℓ (2*π)) := by
  rw [c.finish]
  have h := c.outgoing (show 0 ∈ Ico 0 (2*π) from ⟨le_rfl,by linarith [pi_pos]⟩)
  rw [c.start] at h
  simpa [Outgoing,Supports,tangent,proj,cos_add_pi_div_two,sin_add_pi_div_two] using h

theorem exposed_segment {A : Set Point} {p : Point} (hc : Convex ℝ A)
    (ha : Incoming A x a) (hb : Outgoing A x b) :
    Supports A x p ↔ p ∈ segment ℝ a b := by
  constructor
  · intro hp
    have hn := le_antisymm (ha.1.2 _ hb.1.1) (hb.1.2 _ ha.1.1)
    have hn' := le_antisymm (ha.1.2 _ hp.1) (hp.2 _ ha.1.1)
    have h₁ := ha.2 _ hp
    have h₂ := hb.2 _ hp
    rcases (h₁.trans h₂).eq_or_lt with he | he
    · have heq := point_equal hn' (le_antisymm (h₂.trans_eq he.symm) h₁)
      rw [heq]
      exact left_mem_segment ℝ a b
    let t := (tangent x p - tangent x a)/(tangent x b - tangent x a)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr he.le)
    have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr he)).mpr (by linarith)
    refine ⟨1-t,t,sub_nonneg.mpr ht',ht,by ring,point_equal (x := x) ?_ ?_⟩
    · rw [proj_linear,hn,hn']
      ring
    · rw [tangent_linear]
      linarith only [show t*(tangent x b-tangent x a) = tangent x p-tangent x a from
        div_mul_cancel₀ _ (sub_pos.mpr he).ne']
  · exact fun h => (support_convex hc x).segment_subset ha.1 hb.1 h

theorem Cycle.face (c : Cycle s ℓ) (hx : x ∈ Ioc 0 (2*π)) {p : Point} :
    Supports (body s ℓ) x p ↔ p ∈ segment ℝ (before s ℓ x) (afterVertex s ℓ x) := by
  apply exposed_segment (convex _ _) (c.incoming hx)
  rcases hx.2.eq_or_lt with he | he
  · exact he.symm ▸ c.outgoing_seam
  · exact c.outgoing ⟨hx.1.le,he⟩

theorem Cycle.unique (c : Cycle s ℓ) (hx : x ∈ Ioc 0 (2*π)) (hn : x ∉ s)
    (ha : Supports (body s ℓ) x a) :
    a = before s ℓ x := by
  rw [c.face hx,no_step hn,segment_same] at ha
  exact ha


end Prismatoid.Polygon
