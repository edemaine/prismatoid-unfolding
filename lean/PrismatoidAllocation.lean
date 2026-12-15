import PrismatoidRibCount

/-!
Give each lateral facet a rib. The children of the root get a
cut at the terminal vertex of their base edge. Every other lateral
facet gets the retained rib joining it to its parent.
-/

noncomputable section

namespace Prismatoid

open Set Real Solid Petals Events Native Polygon

theorem Footprint.edge_of_layer {A : Set Point} (P : Footprint A) {x z : ℝ}
    (he : EdgeSegment (layer (exposed A x) z)) : Edge A x := by
  by_contra hn
  apply edge_not_subsingleton he
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [(P.only hn a).mp ha,(P.only hn b).mp hb]

namespace PetalSurface

variable {I : Type*} (P : PetalSurface I) {i j : I} {E : Set Space} {p q : Space}

theorem no_cycle (hr : P.R i j) : ¬ P.R j i :=
  fun h => lt_asymm ((P.net.tree.wellFounded.apply j).rank_lt_of_rel hr)
    ((P.net.tree.wellFounded.apply i).rank_lt_of_rel h)

theorem no_child (i : I) : ¬ P.R P.l i := by
  intro h
  obtain ⟨j,hj,_⟩ := P.net.tree.short
  have he := P.net.tree.one_hinge.unique (Or.inr h) (Or.inl hj)
  exact P.no_cycle hj (he ▸ h)

theorem rib_inj (hr : P.Rib E) (hp : p ∈ E) (hq : q ∈ E)
    (hz : p.2 = q.2) : p = q := by
  obtain ⟨b,hb,a,ha,rfl⟩ := P.rib_ends hr
  rw [P.net.lower] at hb
  rw [P.net.upper] at ha
  apply height_inj _ hp hq hz
  rw [(layer_mem.mp hb).2,(layer_mem.mp ha).2]
  exact P.hh.ne

theorem base_normal (hi : i ∈ P.L) (hr : P.R P.r i) :
    ∃ x ∈ P.hb.edges, P.V i = wall P.B P.A P.h x := by
  obtain ⟨x,hx,e⟩ := P.side hi
  have h := (P.net.base_hinges hi.1).mp hr
  rw [P.net.lower,e,lower_edge P.hh (P.ha.left_in x).1] at h
  exact ⟨x,P.hb.mem_edges.mpr ⟨hx,P.hb.edge_of_layer h⟩,e⟩

def BaseEnd (i : I) (E : Set Space) :=
    ∃ x ∈ P.hb.edges, P.V i = wall P.B P.A P.h x ∧ Solid.lift 0 (P.hb.rightV x) ∈ E

def Allocation (i : I) (E : Set Space) :=
  P.Rib E ∧ ((E ∈ P.C ∧ P.BaseEnd i E) ∨ ∃ j ∈ P.L, P.R j i ∧ E = P.V i ∩ P.V j)

theorem allocate (i : I) (hi : i ∈ P.L) : ∃ E, P.Allocation i E := by
  by_cases hr : P.R P.r i
  · obtain ⟨x,hx,he⟩ := P.base_normal hi hr
    have hv : Solid.lift 0 (P.hb.rightV x) ∈ (P.V P.r).extremePoints ℝ := by
      rw [P.net.lower,lift_vertices P.hb.convex]
      exact ⟨_,P.hb.right_vertex x,rfl⟩
    obtain ⟨E,hE,hr,hp⟩ := P.cut_rib hv.1
      ((P.net.faces.facets P.vr).isExtreme.extremePoints_subset_extremePoints hv)
    exact ⟨E,hr,Or.inl ⟨hE,x,hx,he,hp⟩⟩
  · obtain ⟨j,hj,_⟩ := P.net.tree.unique_parent hi.1 hi.2.1
    have hj' : j ∈ P.L := ⟨(P.net.tree.endpoints hj).1,fun e => hr (e ▸ hj),
      fun e => P.no_child i (e ▸ hj)⟩
    exact ⟨_,P.lateral_pair hi hj' (P.layout.tree.distinct hj) (P.net.whole_edges hj).1.1,
      Or.inr ⟨_,hj',hj,rfl⟩⟩

theorem base_end_unique {D : Set Space} (hi : i ∈ P.L) (hj : j ∈ P.L)
    (hE : P.Rib E) (hD : P.Rib D) (h₁ : P.BaseEnd i E) (h₂ : P.BaseEnd j D)
    (hp : p ∈ E) (hp' : p ∈ D) (hz : p.2 = 0) : i = j := by
  obtain ⟨x,hx,he,hm⟩ := h₁
  obtain ⟨y,hy,hf,hn⟩ := h₂
  have h := (P.rib_inj hE hp hm hz).symm.trans (P.rib_inj hD hp' hn hz)
  have e := P.hb.right_unique hx hy (congrArg Prod.fst h)
  by_contra hne
  exact P.layout.ne hi.1 hj.1 hne (by rw [he,hf,e])

theorem one_recipient (hi : i ∈ P.L) (hj : j ∈ P.L) (hE : P.Allocation i E)
    (hD : P.Allocation j E) : i = j := by
  rcases hE with ⟨h₁,⟨h₂,h₃⟩ | ⟨k,hk,hr,rfl⟩⟩
  · rcases hD.2 with ⟨_,h₄⟩ | ⟨k,_,hr,rfl⟩
    · obtain ⟨x,hx,he,hp⟩ := h₃
      exact P.base_end_unique hi hj h₁ hD.1 ⟨x,hx,he,hp⟩ h₄ hp hp rfl
    · exact (P.layout.retained hr h₂).elim
  · rcases hD.2 with ⟨h₂,_⟩ | ⟨l,hl,hs,he⟩
    · exact (P.layout.retained hr h₂).elim
    · rcases P.layout.unique_pair hi.1 hk.1 (P.layout.tree.distinct hr) h₁.1.1
        hj.1 hl.1 (P.layout.tree.distinct hs) he with h | ⟨rfl,rfl⟩
      · exact h.1
      · exact (P.no_cycle hr hs).elim

end PetalSurface

end Prismatoid

