import PrismatoidLeaves

/-!
The horizontal edges of the solid in the upper plane are
exactly the exposed edges of the lid. Exactly one is omitted
from the set of cuts, and it has a unique normal.
-/

noncomputable section

namespace Prismatoid.PetalSurface

open Set Real Solid Petals Events Native Polygon ArcTest Sectors

variable {I : Type*} (P : PetalSurface I) {E : Set Space} {x y : ℝ}

def rim (x : ℝ) := layer (exposed P.A x) P.h

theorem rim_pair (x : ℝ) :
    P.rim x = P.V P.l ∩ wall P.B P.A P.h x := by
  rw [P.net.upper,higher_edge P.hh (P.hb.left_in x).1]
  rfl

theorem rim_subset (x : ℝ) : P.rim x ⊆ P.V P.l := by
  rw [P.rim_pair x]
  exact inter_subset_left

theorem rim_edge (hx : x ∈ P.ha.edges) : Ridge P.K (P.rim x) := by
  have h := P.ha.edge_at hx
  have he : EdgeSegment (P.rim x) := exposed_edge P.ha.convex h _
  have hb := (P.hb.left_in x).1
  rw [P.rim_pair x] at he ⊢
  exact (P.net.faces.facets P.vl).ridge (wall_facet P.hh P.hb.full hb
    (P.ha.left_in x).1 (thick_wall_high P.hh h hb)) he

theorem rim_normal (hr : Ridge P.K E) (he : E ⊆ P.V P.l) :
    ∃ x ∈ P.ha.edges, P.rim x = E := by
  obtain ⟨j,hj,hn,heq⟩ := P.layout.mate P.vl hr he
  have hne : j ≠ P.r := by
    rintro rfl
    obtain ⟨p,q,_,h⟩ := hr.1
    have hp : p ∈ P.V P.l ∩ P.V P.r := by rw [heq,h]; exact left_mem_segment _ _ _
    exact P.disjoint_caps hp.2 hp.1
  obtain ⟨x,hx,hw⟩ := P.side (show j ∈ P.L from ⟨hj,hne,hn.symm⟩)
  have he' : P.rim x = E := by rw [P.rim_pair,← hw,heq]
  exact ⟨x,P.ha.mem_edges.mpr ⟨hx,P.ha.edge_of_layer (show EdgeSegment (P.rim x)
    from he'.symm ▸ hr.1)⟩,he'⟩

theorem rim_inj (hx : x ∈ P.ha.edges) (hy : y ∈ P.ha.edges)
    (he : P.rim x = P.rim y) : x = y := by
  obtain ⟨a,b⟩ := P.ha.edge_range hx
  obtain ⟨c,d⟩ := P.ha.edge_range hy
  refine normal_unique (edge_normal P.ha.full (P.ha.edge_at hx) ?_) (by linarith) (by linarith)
  intro p hp
  have hh : Solid.lift P.h p ∈ P.rim y := he ▸ show Solid.lift P.h p ∈ P.rim x from ⟨p,hp,rfl⟩
  exact (layer_mem.mp hh).1

theorem omitted :
    ∃ u ∈ P.ha.edges, ∀ E, E ∈ P.C ∧ E ⊆ P.V P.l ↔
      ∃ x ∈ P.ha.edges, x ≠ u ∧ P.rim x = E := by
  obtain ⟨D,⟨hd,hs,hn⟩,hu⟩ := P.layout.lid_one P.net.tree
  obtain ⟨u,he,rfl⟩ := P.rim_normal hd hs
  refine ⟨u,he,fun E => ⟨?_,?_⟩⟩
  · rintro ⟨hc,ht⟩
    obtain ⟨x,hx,rfl⟩ := P.rim_normal (P.layout.cut_edge hc) ht
    exact ⟨x,hx,fun e => hn (e ▸ hc),rfl⟩
  · rintro ⟨x,hx,hne,rfl⟩
    refine ⟨?_,P.rim_subset x⟩
    by_contra h
    exact hne (P.rim_inj hx he (hu _ ⟨P.rim_edge hx,P.rim_subset x,h⟩))

end Prismatoid.PetalSurface

