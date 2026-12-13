import PrismatoidTwoRibs

/-!
Cyclically consecutive edges have matching endpoints. The initial
endpoints enumerate exactly the extreme points of the footprint.
-/

noncomputable section

namespace Prismatoid.Footprint

open Set Real Solid Petals Events Native Polygon Circular Directions

variable {A : Set Point} (P : Footprint A) {x y : ℝ}

theorem circular_end (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π)) (hn : x ≠ y)
    (hc : clear P.edges x y) : P.rightV x = P.leftV y := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact P.adjacent hx.1.le h hy.2 fun z hz hzy =>
      le_of_not_gt fun hxz => hc z hz (Or.inl ⟨hxz,hzy⟩)
  have h₁ : P.rightV x = P.rightV (2*π) := by
    rcases hx.2.eq_or_lt with e | h'
    · rw [e]
    have hh : ∀ z ∈ P.edges, z ≤ x :=
      fun z hz => le_of_not_gt fun hzx => hc z hz (Or.inr (Or.inr ⟨h,hzx⟩))
    have he : ¬Edge A (2*π) :=
      fun he => h'.not_ge (hh _ (P.mem_edges.mpr ⟨⟨two_pi_pos,le_rfl⟩,he⟩))
    rw [P.adjacent hx.1.le h' le_rfl (fun z hz _ => hh z hz),
      (P.only he _).mp (P.right_out _).1]
  rw [h₁,P.seam]
  exact P.adjacent le_rfl hy.1 hy.2 fun z hz hzy =>
    (hc z hz (Or.inr (Or.inl ⟨hzy,h⟩))).elim

theorem vertex_after (hx : x ∈ Ioc 0 (2*π)) :
    ∃ y ∈ P.edges, P.leftV y = P.leftV x := by
  by_cases he : Edge A x
  · exact ⟨x,P.mem_edges.mpr ⟨hx,he⟩,rfl⟩
  obtain ⟨y,hy,hm⟩ := P.edges.exists_min_image (wrap x) P.edges_nonempty
  have hn : x ≠ y := fun e => he (e.symm ▸ P.edge_at hy)
  have hc : clear P.edges x y := by
    intro z hz hm'
    have h := wrap_middle (a := x) hx (P.edge_range hz) (P.edge_range hy) hm'
    rw [wrap_root] at h
    have h₁ := (wrap_range (Ioc_subset_Icc_self hx) (P.edge_range hz)).2
    rcases h with h | h | h
    · exact h₁.not_gt h.1
    · exact (hm z hz).not_gt h.1
    · exact h₁.not_gt h.2
  exact ⟨y,hy,(P.circular_end hx (P.edge_range hy) hn hc).symm.trans
    ((P.only he _).mp (P.right_out x).1)⟩

theorem vertices_subset : A.extremePoints ℝ ⊆ P.leftV '' (P.edges : Set ℝ) := by
  let S := P.leftV '' (P.edges : Set ℝ)
  have hS : S.Finite := P.edges.finite_toSet.image _
  have he : A = convexHull ℝ S := by
    apply equal_supports P.convex P.compact.isClosed (convex_convexHull _ _)
      (hS.isCompact_convexHull _).isClosed
    intro x hx
    have hs := (P.left_in x).1
    refine ⟨_,hs,subset_convexHull ℝ S (P.vertex_after hx),fun _ h => hull_le h ?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact hs.2 _ (P.left_in y).1.1
  intro a ha
  rw [he] at ha
  exact extremePoints_convexHull_subset ha

theorem vertex_bijection :
    P.leftV '' (P.edges : Set ℝ) = A.extremePoints ℝ ∧
    Set.InjOn P.leftV (P.edges : Set ℝ) := by
  classical
  have h : P.rightV '' (P.edges : Set ℝ) ⊆ A.extremePoints ℝ := by
    rintro _ ⟨x,_,rfl⟩
    exact P.right_vertex x
  have hi : Set.InjOn P.rightV (P.edges : Set ℝ) :=
    fun _ hx _ hy => P.right_unique hx hy
  have hs : P.edges.image P.rightV ⊆ P.edges.image P.leftV := by
    rw [← Finset.coe_subset,Finset.coe_image,Finset.coe_image]
    exact h.trans P.vertices_subset
  have hq := Finset.card_image_of_injOn hi
  have he := Finset.eq_of_subset_of_card_le hs (Finset.card_image_le.trans_eq hq.symm)
  refine ⟨Set.Subset.antisymm ?_ P.vertices_subset,Finset.card_image_iff.mp (he.symm ▸ ?_)⟩
  · rw [← Finset.coe_image,← he,Finset.coe_image]
    exact h
  · exact hq

end Prismatoid.Footprint

