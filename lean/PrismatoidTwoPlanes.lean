import PrismatoidSpatialLayers

/-!
The vertex formulation includes full-dimensional hulls of two segments.
Convert that last case to a pyramid over a triangle.
-/

noncomputable section

namespace Prismatoid

open Set

namespace Geometry

variable {K B A : Set Spec.Space} {p q r s : Spec.Space}

theorem common_plane (p q r : Spec.Space) :
    ∃ (v : Spec.Space) (c : ℝ), v ≠ 0 ∧ ∀ x ∈ ({p,q,r} : Set Spec.Space), inner ℝ v x = c := by
  let S : Set Spec.Space := {q-p,r-p}
  have hs : S.Finite := (Set.finite_singleton _).insert _
  have ht : Submodule.span ℝ S < ⊤ := by
    apply span_lt_top_of_ncard_lt_finrank hs
    rw [finrank_euclideanSpace_fin]
    exact (ncard_insert_le _ _).trans_lt (by rw [ncard_singleton]; decide)
  have hn : (Submodule.span ℝ S)ᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp ht.ne
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have eq (x : Spec.Space) (hx : x-p ∈ S) : inner ℝ v x = inner ℝ v p := by
    have he := (Submodule.mem_orthogonal' _ _).mp hv _ (Submodule.subset_span hx)
    rwa [inner_sub_right,sub_eq_zero] at he
  refine ⟨v,inner ℝ v p,hn,?_⟩
  intro x hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · rfl
  · exact eq _ (by simp [S])
  · exact eq _ (by simp [S])

theorem three_flat (hi : (interior K).Nonempty)
    (he : K = convexHull ℝ (segment ℝ p q ∪ {r})) : False := by
  obtain ⟨v,c,hn,hc⟩ := common_plane p q r
  rw [he,← convexHull_pair,convexHull_convexHull_union_left,
    show ({p,q} : Set Spec.Space) ∪ {r} = {p,q,r} by ext; simp; tauto] at hi
  exact one_level_impossible hi hn (keep_level hc)

theorem single_apex (hp : Layers K B {s}) : HasNet K := by
  rcases hp.unfold_or_segment with h | ⟨p,q,he⟩
  · exact h
  exact (three_flat (p := p) (q := q) (r := s) hp.inside (by rw [hp.body,he])).elim

/-- Any three vertices of a solid tetrahedron form a pyramid base. -/
theorem tetra_layers (hi : (interior K).Nonempty)
    (he : K = convexHull ℝ (({p,q,r} : Set Spec.Space) ∪ {s})) :
    Layers K (convexHull ℝ ({p,q,r} : Set Spec.Space)) {s} := by
  obtain ⟨v,c,hn,hc⟩ := common_plane p q r
  have hne : c ≠ inner ℝ v s := by
    intro e
    rw [he] at hi
    apply one_level_impossible hi hn (c := c)
    apply keep_level
    rintro x (hx | hx)
    · exact hc _ hx
    · exact (mem_singleton_iff.mp hx).symm ▸ e.symm
  refine ⟨hi,by rw [convexHull_convexHull_union_left,← he],
    ⟨_,((finite_singleton _).insert _).insert _,rfl⟩,
    ⟨{s},finite_singleton _,(convexHull_singleton _).symm⟩,v,c,inner ℝ v s,hn,hne,
    keep_level hc,?_⟩
  intro x hx
  rw [mem_singleton_iff.mp hx]

/-- A solid which is a join of two segments is a pyramid over three
of their endpoints. Interior rules out coincidence or coplanarity. -/
theorem two_segments (hp : Layers K (segment ℝ p q) (segment ℝ r s)) : HasNet K := by
  have he : K = convexHull ℝ (({p,q,r} : Set Spec.Space) ∪ {s}) := by
    rw [hp.body,← convexHull_pair,← convexHull_pair,
      convexHull_convexHull_union_left,convexHull_convexHull_union_right]
    congr 1
    ext; simp; tauto
  exact single_apex (tetra_layers hp.inside he)

end Geometry

/-- Every full-dimensional convex polytope whose vertices lie on two
parallel planes has an edge unfolding. This includes the cases in which
one or both of the two sections are points or segments. -/
theorem two_planes {K : Set Spec.Space} (hp : Spec.OnTwoPlanes K) :
    ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts := by
  obtain ⟨B,A,h⟩ := Geometry.levels_of_vertices hp
  rcases h.unfold_or_segment with e | ⟨p,q,rfl⟩
  · exact e
  rcases h.swap.unfold_or_segment with e | ⟨r,s,rfl⟩
  · exact e
  exact Geometry.two_segments h

end Prismatoid

