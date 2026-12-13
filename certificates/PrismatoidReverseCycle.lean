import PrismatoidReversal

/-!
The reversed upper cap is again a closed cyclic list based at its
outgoing vertex. The shift parameter k is the tangential coordinate
of the original incoming vertex. In the unshared case k vanishes.
-/

noncomputable section

namespace Prismatoid.Reversal

open Set Real Petals Sectors ArcTest FanMotion Polygon Assembly

variable {s : Finset ℝ} {ℓ : ℝ → ℝ} {x y k : ℝ} {p : Point}

def turnBack (x : ℝ) := if x = 2*π then 2*π else back x
def rev (s : Finset ℝ) := s.image turnBack
def lengths (ℓ : ℝ → ℝ) (x : ℝ) := ℓ (turnBack x)
def shiftY (s : Finset ℝ) (ℓ : ℝ → ℝ) := (before s ℓ (2*π)).2

theorem turn_range (hx : x ∈ Ioc 0 (2*π)) : turnBack x ∈ Ioc 0 (2*π) := by
  unfold turnBack
  split
  · exact ⟨by linarith [pi_pos],le_rfl⟩
  · next h => exact ⟨sub_pos.mpr (hx.2.lt_of_ne h),sub_le_self _ hx.1.le⟩

theorem involution (hx : 0 < x) : turnBack (turnBack x) = x := by
  by_cases h : x = 2*π
  · simp [h,turnBack]
  · have he : back x ≠ 2*π := (sub_lt_self _ hx).ne
    simp [turnBack,h,he,back_back]

theorem full (c : Cycle s ℓ) (hi : x ∈ s) : x ∈ Ioc 0 (2*π) :=
  ⟨(c.strict _ hi).1,(c.cap.angle _ hi).2⟩

theorem inj (c : Cycle s ℓ) : Set.InjOn turnBack ↑s := by
  intro x hx y hy e
  simpa only [involution (full c hx).1,involution (full c hy).1] using congrArg turnBack e

theorem in_rev (c : Cycle s ℓ) (hx : 0 < x) : turnBack x ∈ rev s ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    have e : y = x := by
      simpa only [involution (full c hy).1,involution hx] using congrArg turnBack he
    exact e ▸ hy
  · exact fun h => Finset.mem_image_of_mem _ h

theorem in_rev_mid (c : Cycle s ℓ) (hx : x ∈ Ioo 0 (2*π)) :
    back x ∈ rev s ↔ x ∈ s := by
  simpa only [turnBack,ite_eq_right hx.2.ne] using in_rev c hx.1

theorem in_rev_end (c : Cycle s ℓ) : 2*π ∈ rev s ↔ 2*π ∈ s := by
  simpa only [turnBack,ite_true] using in_rev c (show 0 < 2*π by linarith [pi_pos])

theorem turn_sin (x : ℝ) : sin (turnBack x) = -sin x := by
  unfold turnBack
  split
  · next h => simp [h]
  · exact back_sin x

theorem turn_cos (x : ℝ) : cos (turnBack x) = cos x := by
  unfold turnBack
  split
  · next h => simp [h]
  · exact back_cos x

theorem reverse_cycle (c : Cycle s ℓ) : Cycle (rev s) (lengths ℓ) := by
  have hp (i) (hi : i ∈ rev s) : i ∈ Ioc 0 (2*π) ∧ 0 < lengths ℓ i := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    rw [lengths,involution (full c hx).1]
    exact ⟨turn_range (full c hx),(c.strict _ hx).2⟩
  refine ⟨⟨fun i hi => (hp i hi).2.le,fun i hi => ⟨(hp i hi).1.1.le,(hp i hi).1.2⟩,?_,?_⟩,
    fun i hi => ⟨(hp i hi).1.1,(hp i hi).2⟩⟩
  · rw [rev,Finset.sum_image (inj c),← neg_zero,← c.cap.closedX,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp [lengths,involution (full c hi).1,turn_sin]
  · rw [rev,Finset.sum_image (inj c),← c.cap.closedY]
    apply Finset.sum_congr rfl
    intro i hi
    simp [lengths,involution (full c hi).1,turn_cos]

theorem seam (c : Cycle s ℓ) :
    before s ℓ (2*π) = (0,shiftY s ℓ) := by
  have hs := c.incoming_seam.1
  have h₀ := Native.at_zero c
  have he := (hs.2 _ h₀.1).antisymm (h₀.2 _ hs.1)
  exact Prod.ext (by simpa [proj] using he.symm) rfl

theorem no_shift (c : Cycle s ℓ) (hu : 2*π ∉ s) : shiftY s ℓ = 0 := by
  rw [shiftY,← no_step hu,c.finish]
  rfl

theorem mirrored_seam (c : Cycle s ℓ) (a : Point) :
    mirror (shiftY s ℓ) a = mirror 0 (a - before s ℓ (2*π)) := by
  rw [seam c]
  ext <;> simp [mirror]

theorem mirror_sum (s : Finset ℝ) (f : ℝ → Point) :
    mirror 0 (∑ i ∈ s, f i) = ∑ i ∈ s, mirror 0 (f i) := by
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,mirror,Finset.sum_neg_distrib]

theorem mirror_edge (i v : ℝ) :
    frame (turnBack i) 0 v = mirror 0 (-frame i 0 v) := by
  ext <;> simp [frame,turn_cos,turn_sin,mirror]

theorem before_back (c : Cycle s ℓ) (hx : x ∈ Ico 0 (2*π)) :
    before (rev s) (lengths ℓ) (back x) = mirror (shiftY s ℓ) (afterVertex s ℓ x) := by
  rw [mirrored_seam c]
  simp only [before,afterVertex,chain]
  rw [rev,Finset.sum_image (inj c),
    ← Finset.sum_sub_distrib,mirror_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [id,lengths,involution (full c hi).1]
  rcases (full c hi).2.eq_or_lt with he | he
  · have hn : ¬2*π < back x := not_lt.mpr (sub_le_self _ hx.1)
    simp [he,turnBack,hn,hx.2.not_ge,mirror]
    rfl
  · rw [mirror_edge]
    simp only [show turnBack i = back i by simp [turnBack,he.ne],back_lt]
    rcases le_or_gt i x with h | h
    · simp [h,h.not_gt,he,mirror]
      rfl
    · simp [h,h.not_ge,he]

theorem after_back (c : Cycle s ℓ) (hx : x ∈ Ioc 0 (2*π)) :
    afterVertex (rev s) (lengths ℓ) (back x) = mirror (shiftY s ℓ) (before s ℓ x) := by
  rw [mirrored_seam c]
  simp only [before,afterVertex,chain]
  rw [rev,Finset.sum_image (inj c),
    ← Finset.sum_sub_distrib,mirror_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [id,lengths,involution (full c hi).1]
  rcases (full c hi).2.eq_or_lt with he | he
  · have hn : ¬2*π ≤ back x := (sub_lt_self _ hx.1).not_ge
    simp [he,turnBack,hn,hx.2.not_gt,mirror]
    rfl
  · rw [mirror_edge]
    simp only [show turnBack i = back i by simp [turnBack,he.ne],back_le]
    rcases lt_or_ge i x with h | h
    · simp [h,h.not_ge,he,mirror]
      rfl
    · simp [h,h.not_gt,he]

theorem trivial_prefix (c : Cycle s ℓ) (hx : x ∉ Ioc 0 (2*π)) : before s ℓ x = 0 := by
  rcases le_or_gt x 0 with h | h
  · apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (not_lt.mpr (h.trans (full c hi).1.le))
  · have he : 2*π < x := lt_of_not_ge (fun he => hx ⟨h,he⟩)
    rw [← c.finish]
    apply Finset.sum_congr rfl
    intro i hi
    simp [(full c hi).2,(full c hi).2.trans_lt he]

theorem after_mem (c : Cycle s ℓ) (hx : x ∈ Ico 0 (2*π)) :
    afterVertex s ℓ x ∈ body s ℓ := (c.outgoing hx).1.1

theorem back_range (hx : x ∈ Ioc 0 (2*π)) : back x ∈ Ico 0 (2*π) :=
  ⟨sub_nonneg.mpr hx.2,sub_lt_self _ hx.1⟩

theorem back_range' (hx : x ∈ Ico 0 (2*π)) : back x ∈ Ioc 0 (2*π) :=
  ⟨sub_pos.mpr hx.2,sub_le_self _ hx.1⟩

theorem body_image (c : Cycle s ℓ) :
    body (rev s) (lengths ℓ) = mirror (shiftY s ℓ) '' body s ℓ := by
  have hc := reverse_cycle c
  apply Subset.antisymm
  · apply convexHull_min _ (Reversal.convex (Polygon.convex _ _) _)
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ Ioc 0 (2*π)
    · refine ⟨_,after_mem c (back_range hx),?_⟩
      rw [← before_back c (back_range hx),back_back]
    · rw [trivial_prefix hc hx]
      exact ⟨_,before_mem s ℓ (2*π),by rw [seam c]; simp [mirror]⟩
  · apply image_subset_iff.mpr
    apply convexHull_min
    · rintro _ ⟨x,rfl⟩
      change mirror _ _ ∈ body _ _
      by_cases hx : x ∈ Ioc 0 (2*π)
      · rw [← after_back c hx]
        exact after_mem hc (back_range hx)
      · rw [trivial_prefix c hx,← c.start,← before_back c ⟨le_rfl,by linarith [pi_pos]⟩]
        exact before_mem _ _ _
    · intro a ha b hb u v hu hv he
      change mirror _ (u • a + v • b) ∈ body _ _
      rw [affine _ _ _ he]
      exact Polygon.convex _ _ ha hb hu hv he

theorem rev_reflect (k σ v : ℝ) (a : Point) (hs : k = 0 ∨ σ = 0) :
    reflect (-σ) v (mirror k a) = mirror k (reflect σ v a) := by
  rcases hs with rfl | rfl <;> ext <;> simp [mirror,reflect]
  all_goals ring

theorem lid_image (c : Cycle s ℓ) {σ : ℝ} (v : ℝ) (hs : 2*π ∉ s ∨ σ = 0) :
    lid (rev s) (lengths ℓ) id (-σ) v = mirror (shiftY s ℓ) '' lid s ℓ id σ v := by
  have he := hs.imp_left (no_shift c)
  rw [Reflection.lid_image,Reflection.lid_image,body_image c,image_image,image_image]
  exact congrArg (fun f => f '' body s ℓ) (funext (fun a => rev_reflect _ _ _ a he))

theorem reverse_endpoints (c : Cycle s ℓ) (hx : x ∈ Ioc 0 (2*π)) :
    before (rev s) (lengths ℓ) (turnBack x) = mirror (shiftY s ℓ) (afterVertex s ℓ x) ∧
    afterVertex (rev s) (lengths ℓ) (turnBack x) = mirror (shiftY s ℓ) (before s ℓ x) := by
  rcases hx.2.eq_or_lt with he | he
  · subst x
    have hb := before_back c (show 0 ∈ Ico 0 (2*π) from ⟨le_rfl,by linarith [pi_pos]⟩)
    have ha := after_back c (show 2*π ∈ Ioc 0 (2*π) from ⟨hx.1,le_rfl⟩)
    rw [back_zero,c.start] at hb
    rw [back_end,(reverse_cycle c).start] at ha
    rw [turnBack,ite_eq_left rfl,c.finish,(reverse_cycle c).finish]
    exact ⟨hb,ha⟩
  · rw [turnBack,ite_eq_right he.ne]
    exact ⟨before_back c ⟨hx.1.le,he⟩,after_back c hx⟩

theorem hinge_image (c : Cycle s ℓ) {σ : ℝ} (v : ℝ) (hs : 2*π ∉ s ∨ σ = 0)
    (hx : x ∈ Ioc 0 (2*π)) :
    Reflection.hinge (rev s) (lengths ℓ) (-σ) v (turnBack x) =
      mirror (shiftY s ℓ) '' Reflection.hinge s ℓ σ v x := by
  obtain ⟨h₁,h₂⟩ := reverse_endpoints c hx
  have he := hs.imp_left (no_shift c)
  rw [Reflection.hinge,Reflection.hinge,segment_image,h₁,h₂,
    rev_reflect _ _ _ _ he,rev_reflect _ _ _ _ he,segment_symm]

end Prismatoid.Reversal

