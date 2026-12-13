import PrismatoidEdgeList

/-!
Reconstruct the cyclic polygon from its exposed edges. The running
sum before a normal equals the incoming vertex relative to the
outgoing vertex at zero. Closing the cycle and recovering the
original convex hull are consequences, not input assumptions.
-/

noncomputable section

namespace Prismatoid.CapSet

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions Assembly

variable {A : Set Point} {x y : ℝ} (P : CapSet A)

theorem seam : P.rightV (2*π) = P.rightV 0 :=
  same_outgoing (outgoing_end.mp (P.right_out _)) (P.right_out _)

theorem sum_between (hx : 0 ≤ x) (ho : x < y) (hy : y ≤ 2*π) :
    before P.edges P.len y - afterVertex P.edges P.len x = P.leftV y - P.rightV x := by
  apply interval_induction P.edges (fun r t =>
    before P.edges P.len t - afterVertex P.edges P.len r = P.leftV t - P.rightV r) _ _ hx ho hy
  · intro i j hl ho hr hg
    rw [P.adjacent hl ho hr hg,after_eq_before ho hg,sub_self,sub_self]
  · intro i j k _ _ _ _ hj h₁ h₂
    rw [Polygon.step hj,P.step j] at h₂
    calc
      _ = before P.edges P.len k - (before P.edges P.len j + frame j 0 (P.len j)) +
          frame j 0 (P.len j) + (before P.edges P.len j - afterVertex P.edges P.len i) := by abel
      _ = _ := by rw [h₁,h₂]; abel

theorem vertex_sum (hx : x ∈ Ioc 0 (2*π)) :
    before P.edges P.len x = P.leftV x - P.rightV 0 := by
  have he : afterVertex P.edges P.len 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (not_le.mpr (P.edge_range hi).1)
  simpa only [he,sub_zero] using P.sum_between le_rfl hx.1 hx.2

theorem sum_zero : ∑ x ∈ P.edges, frame x 0 (P.len x) = 0 := by
  have he : afterVertex P.edges P.len (2*π) = ∑ x ∈ P.edges, frame x 0 (P.len x) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_left (P.edge_range hi).2
  rw [← he]
  have hp := P.vertex_sum (show 2*π ∈ Ioc 0 (2*π) from ⟨two_pi_pos,le_rfl⟩)
  by_cases hn : 2*π ∈ P.edges
  · rw [Polygon.step hn,hp,← P.seam,P.step (2*π)]
    abel
  · have hk : ¬Edge A (2*π) := fun h => hn (P.mem_edges.mpr ⟨⟨two_pi_pos,le_rfl⟩,h⟩)
    rw [no_step hn,hp,← P.seam,(P.only hk _).mp (P.right_out _).1,sub_self]

theorem cycle : Cycle P.edges P.len := by
  have ht (i : ℝ) (hi : i ∈ P.edges) := P.positive.mpr (P.edge_at hi)
  refine ⟨⟨fun i hi => (ht i hi).le,fun i hi =>
    ⟨(P.edge_range hi).1.le,(P.edge_range hi).2⟩,?_,?_⟩,
    fun i hi => ⟨(P.edge_range hi).1,ht i hi⟩⟩
  · simpa [Prod.fst_sum,frame,Finset.sum_neg_distrib] using congrArg Prod.fst P.sum_zero
  · simpa [Prod.snd_sum,frame] using congrArg Prod.snd P.sum_zero

theorem recovered : body P.edges P.len = relative A (P.rightV 0) := by
  apply equal_supports (Polygon.convex _ _) (Polygon.compact _ _).isClosed
    (rel_convex P.convex _) (rel_compact P.compact _).isClosed
  intro x hx
  refine ⟨_,(P.cycle.incoming hx).1,?_⟩
  rw [P.vertex_sum hx]
  exact rel_support _ (P.left_in x).1

end Prismatoid.CapSet

namespace Prismatoid.Footprint

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions Assembly

variable {A : Set Point} (P : Footprint A)

theorem recovered_full : Full (body P.edges P.len) := by
  rw [P.recovered]
  exact P.full.relative _

theorem as_base (he : 2*π ∈ P.edges) (a : Point) : Base (relative A a) (closed P.edges) := by
  have h := Base.of_cycle P.cycle P.recovered_full he (a - P.rightV 0)
  rw [P.recovered] at h
  have hs : relative (relative A (P.rightV 0)) (a - P.rightV 0) = relative A a := by
    ext p
    change P.rightV 0 + (a - P.rightV 0 + p) ∈ A ↔ a+p ∈ A
    rw [← add_assoc,add_sub_cancel]
  rwa [hs] at h

end Prismatoid.Footprint

