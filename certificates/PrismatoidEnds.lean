import PrismatoidJoint

/-!
The frontier of a finite union of planar convex bodies has
no isolated points. When identifying its constituent edges,
it suffices to account for all but finitely many points.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Disks Metric

variable {S T U : Set Point} {x y z : Point} {a b : Space}

theorem other_frontier (hs : Body S) (hx : x ∈ S) (hi : S ⊆ U) (hf : x ∈ frontier U)
    {d : ℝ} (hd : 0 < d) : ∃ z ∈ frontier U, z ≠ x ∧ z ∈ ball x d := by
  rw [frontier_eq_closure_inter_closure] at hf
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hf.2 _ isOpen_ball (mem_ball_self hd)
  obtain ⟨θ,hθ⟩ := Directions.same_projection x y
  obtain ⟨p,hp,hp',hp''⟩ := off_near hs hx hd θ
  obtain ⟨w,hw,hw'⟩ := crosses_frontier (hi hp) hy'
  refine ⟨w,hw',?_,(convex_ball _ _).segment_subset hp' hy hw⟩
  intro e
  subst w
  exact Set.disjoint_left.mp (miss_hinge (a := x) (b := x) rfl hθ.symm
    (by rw [segment_same]; exact fun h => hy' ((mem_singleton_iff.mp h).symm ▸ hi hx)) hp'')
      hw (left_mem_segment _ _ _)

theorem remove_finite {D : Set Point} (hd : D.Finite) (ht : IsClosed T)
    (hc : frontier U ⊆ T ∪ D)
    (hs : ∀ x ∈ frontier U, ∃ S, Body S ∧ x ∈ S ∧ S ⊆ U) : frontier U ⊆ T := by
  intro x hx
  by_contra hn
  have ho := (ht.union (hd.sdiff (t := {x})).isClosed).isOpen_compl
  have h : x ∈ (T ∪ (D \ {x}))ᶜ := by simp [hn]
  obtain ⟨d,hh,he⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h)
  obtain ⟨S,hs,hx',hi⟩ := hs x hx
  obtain ⟨z,hz,hne,hz'⟩ := other_frontier hs hx' hi hx hh
  exact he hz' ((hc hz).imp_right fun h₁ => ⟨h₁,hne⟩)

def ends (K : Set Space) :=
  {p ∈ K | ¬∃ a b, a ≠ b ∧ K = segment ℝ a b ∧ p ∈ openSegment ℝ a b}

theorem finite_ends (a b : Space) : (ends (segment ℝ a b)).Finite := by
  refine (Set.finite_singleton b |>.insert a).subset ?_
  intro p hp
  by_contra hn
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hn
  have he : a ≠ b := by
    rintro rfl
    have h := hp.1
    rw [segment_same,mem_singleton_iff] at h
    exact hn.1 h
  exact hp.2 ⟨a,b,he,rfl,mem_openSegment_of_ne_left_right (Ne.symm hn.1) (Ne.symm hn.2) hp.1⟩

end Prismatoid.Solid

