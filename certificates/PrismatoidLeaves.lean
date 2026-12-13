import PrismatoidAllocation

/-!
Every vertex of the prescribed base is a leaf of the primal cut
graph. We identify its unique cut physically, as a whole segment
ending at an extreme point of the other cap.
-/

noncomputable section

namespace Prismatoid.PetalSurface

open Set Real Solid Petals Events Native Polygon

variable {I : Type*} (P : PetalSurface I) {i : I} {E : Set Space} {p q : Space}

theorem cap_vertex (hi : P.valid i) (hp : p ∈ P.V i) (hv : p ∈ P.K.extremePoints ℝ) :
    p ∈ (P.V i).extremePoints ℝ :=
  inter_extremePoints_subset_extremePoints_of_subset (P.layout.subset hi) ⟨hp,hv⟩

theorem vertices_eq :
    P.K.extremePoints ℝ = (P.V P.r).extremePoints ℝ ∪ (P.V P.l).extremePoints ℝ := by
  ext p
  exact ⟨fun h => (P.levels h).imp (fun hp => P.cap_vertex P.vr hp h)
    (fun hp => P.cap_vertex P.vl hp h),fun h => h.elim
      (fun hx => (P.net.faces.facets P.vr).isExtreme.extremePoints_subset_extremePoints hx)
      (fun hx => (P.net.faces.facets P.vl).isExtreme.extremePoints_subset_extremePoints hx)⟩

theorem is_rib (hc : E ∈ P.C) (hp : p ∈ P.V P.r) (he : p ∈ E) : P.Rib E :=
  ⟨P.layout.cut_edge hc,P.layout.base_whole P.net.base_hinges hc,
    fun h => P.disjoint_caps hp (h he)⟩

theorem allocated_cut (h : P.Allocation i E) (hc : E ∈ P.C) : P.BaseEnd i E := by
  rcases h.2 with h | ⟨_,_,hr,rfl⟩
  · exact h.2
  exact (P.layout.retained hr hc).elim

theorem leaf_unique {D : Set Space} (hp : p ∈ P.V P.r)
    (hc : E ∈ P.C) (he : p ∈ E) (hd : D ∈ P.C) (hd' : p ∈ D) : E = D := by
  classical
  choose! Q hQ using P.allocate
  have hinj : Set.InjOn Q P.L := by
    intro i hi j hj h
    exact P.one_recipient hi hj (hQ i hi) (h.symm ▸ hQ j hj)
  have hall := fun {E} (h : P.Rib E) =>
    P.all_ribs Q (fun i hi => (hQ i hi).1) hinj h
  obtain ⟨i,hi,rfl⟩ := hall (P.is_rib hc hp he)
  obtain ⟨j,hj,rfl⟩ := hall (P.is_rib hd hp hd')
  rw [P.net.lower] at hp
  exact congrArg Q (P.base_end_unique hi hj (hQ i hi).1 (hQ j hj).1
    (P.allocated_cut (hQ i hi) hc) (P.allocated_cut (hQ j hj) hd)
    he hd' (layer_mem.mp hp).2)

theorem rib_vertices (hr : P.Rib E) :
    ∃ b ∈ (P.V P.r).extremePoints ℝ, ∃ a ∈ (P.V P.l).extremePoints ℝ,
      E = segment ℝ b a := by
  obtain ⟨b,hb,a,ha,rfl⟩ := P.rib_ends hr
  have ht := hr.1
  rw [segment_symm] at ht
  exact ⟨b,P.cap_vertex P.vr hb (P.layout.end_vertex hr.1),
    a,P.cap_vertex P.vl ha (P.layout.end_vertex ht),rfl⟩

theorem leaf (p : Space) (hp : p ∈ (P.V P.r).extremePoints ℝ) :
    ∃ a ∈ (P.V P.l).extremePoints ℝ, segment ℝ p a ∈ P.C := by
  obtain ⟨E,hc,hr,he⟩ := P.cut_rib hp.1
    ((P.net.faces.facets P.vr).isExtreme.extremePoints_subset_extremePoints hp)
  obtain ⟨b,hb,a,ha,rfl⟩ := P.rib_vertices hr
  have e := P.rib_inj hr he (left_mem_segment ℝ b a)
    (show p.2 = b.2 from (layer_mem.mp (P.net.lower ▸ hp.1)).2.trans
      (layer_mem.mp (P.net.lower ▸ hb.1)).2.symm)
  exact ⟨a,ha,e.symm ▸ hc⟩

theorem cut_decomposition :
    ∃ f : Space → Space, (∀ b ∈ (P.V P.r).extremePoints ℝ, f b ∈ (P.V P.l).extremePoints ℝ) ∧
      P.C = {E ∈ P.C | E ⊆ P.V P.l} ∪
        (fun b => segment ℝ b (f b)) '' (P.V P.r).extremePoints ℝ := by
  classical
  choose! f hf using P.leaf
  refine ⟨f,fun b hb => (hf b hb).1,Set.Subset.antisymm ?_ ?_⟩
  · intro E he
    by_cases h : E ⊆ P.V P.l
    · exact Or.inl ⟨he,h⟩
    have hr : P.Rib E := ⟨P.layout.cut_edge he,P.layout.base_whole P.net.base_hinges he,h⟩
    obtain ⟨b,hb,a,_,rfl⟩ := P.rib_vertices hr
    exact Or.inr ⟨b,hb,P.leaf_unique hb.1 (hf b hb).2 (left_mem_segment _ _ _)
      he (left_mem_segment _ _ _)⟩
  · rintro _ (h | ⟨b,hb,rfl⟩)
    · exact h.1
    · exact (hf b hb).2

end Prismatoid.PetalSurface

