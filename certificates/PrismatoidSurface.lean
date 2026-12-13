import PrismatoidVertices

/-!
The primal cut graph of a petal unfolding. All solid vertices lie
on the two caps, and a ridge of two lateral facets must join the caps.
This part applies to any embedded petal tree.
-/

noncomputable section

namespace Prismatoid

open Set Real Solid Petals Events Native Polygon

theorem IsPetal.layout {I : Type*} {K B A : Set Space} {valid : I → Prop}
    {V : I → Set Space} {R : I → I → Prop} {r l : I} {F : I → Space → Point}
    (hn : IsPetal K B A valid V R r l F)
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    Layout K valid V R r F :=
  ⟨hk,hc,hi,hn.tree.toTree,hn.faces,hn.boundary,hn.isometries,
    fun _ _ h => ⟨(hn.whole_edges h).1.1,(hn.whole_edges h).2⟩,hn.contact⟩

/-- Data of a petal net, with the two footprints and height available. -/
structure PetalSurface (I : Type*) where
  B : Set Point
  A : Set Point
  h : ℝ
  hb : Footprint B
  ha : Footprint A
  hh : 0 < h
  valid : I → Prop
  V : I → Set Space
  R : I → I → Prop
  r : I
  l : I
  F : I → Space → Point
  net : IsPetal (hull B A h) (layer B 0) (layer A h) valid V R r l F

theorem Footprint.all_directions {A : Set Point} (P : Footprint A) : directions A :=
  fun x _ => ⟨P.leftV x,P.rightV x,P.left_in x,P.right_out x⟩

theorem lift_vertices {A : Set Point} (hc : Convex ℝ A) (z : ℝ) :
    (layer A z).extremePoints ℝ = layer (A.extremePoints ℝ) z :=
  (lift_aff z).extreme_image hc fun _ _ _ _ he => congrArg Prod.fst he

namespace PetalSurface

variable {I : Type*} (P : PetalSurface I) {i j : I} {p q : Space} {E : Set Space}

abbrev K := hull P.B P.A P.h
abbrev C := cutSet P.valid P.V P.R
abbrev L := {i | P.valid i ∧ i ≠ P.r ∧ i ≠ P.l}

def Rib (E : Set Space) := Ridge P.K E ∧ ¬E ⊆ P.V P.r ∧ ¬E ⊆ P.V P.l

theorem layout : Layout P.K P.valid P.V P.R P.r P.F :=
  P.net.layout (hull_compact P.hb.compact P.ha.compact _)
    (hull_convex P.hb.convex P.ha.convex _)
    (hull_inside (Disks.full_inside P.hb.convex P.hb.full)
      (Disks.full_inside P.ha.convex P.ha.full) P.hh)

theorem vr : P.valid P.r := P.net.tree.root_valid
theorem vl : P.valid P.l := P.net.tree.lid_valid

theorem levels (hp : p ∈ P.K.extremePoints ℝ) : p ∈ P.V P.r ∨ p ∈ P.V P.l := by
  obtain ⟨a,ha,b,hb,hs⟩ := mem_hull.mp hp.1
  rcases segment_vertex_cases (in_low ha P.ha.nonempty P.h)
    (in_high P.hb.nonempty hb P.h) hp hs with rfl | rfl
  · rw [P.net.lower]
    exact Or.inl ⟨_,ha,rfl⟩
  · rw [P.net.upper]
    exact Or.inr ⟨_,hb,rfl⟩

theorem disjoint_caps (hp : p ∈ P.V P.r) (hp' : p ∈ P.V P.l) : False := by
  rw [P.net.lower] at hp
  rw [P.net.upper] at hp'
  exact P.hh.ne (((layer_mem.mp hp).2).symm.trans (layer_mem.mp hp').2)

theorem side (hi : i ∈ P.L) :
    ∃ x ∈ Ioc 0 (2*π), P.V i = wall P.B P.A P.h x := by
  rcases facet_cases P.hb.all_directions P.ha.all_directions P.hb.convex P.ha.convex
      (P.net.faces.facets hi.1) with e | e | e
  · exact (P.layout.ne hi.1 P.vr hi.2.1 (e.trans P.net.lower.symm)).elim
  · exact (P.layout.ne hi.1 P.vl hi.2.2 (e.trans P.net.upper.symm)).elim
  · exact e

theorem lateral_pair (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j)
    (hs : EdgeSegment (P.V i ∩ P.V j)) : P.Rib (P.V i ∩ P.V j) := by
  refine ⟨(P.net.faces.facets hi.1).ridge (P.net.faces.facets hj.1) hs,?_,?_⟩
  · intro h
    exact (P.layout.incidence hi.1 hj.1 P.vr hne hs h).elim hi.2.1 hj.2.1
  · intro h
    exact (P.layout.incidence hi.1 hj.1 P.vl hne hs h).elim hi.2.2 hj.2.2

theorem rib_pair (hr : P.Rib E) :
    ∃ i ∈ P.L, ∃ j ∈ P.L, i ≠ j ∧ P.V i ∩ P.V j = E := by
  obtain ⟨i,hi,hs⟩ := P.layout.incident hr.1
  obtain ⟨j,hj,hn,he⟩ := P.layout.mate hi hr.1 hs
  have h (k) (hk : P.valid k) (hs : E ⊆ P.V k) : k ∈ P.L :=
    ⟨hk,fun e => hr.2.1 (e ▸ hs),fun e => hr.2.2 (e ▸ hs)⟩
  exact ⟨i,h i hi hs,j,h j hj (he.symm.subset.trans inter_subset_right),hn,he⟩

theorem rib_ends (hr : P.Rib E) :
    ∃ b ∈ P.V P.r, ∃ a ∈ P.V P.l, E = segment ℝ b a := by
  obtain ⟨p,q,_,he⟩ := hr.1.1
  have hp : p ∈ P.K.extremePoints ℝ := P.layout.end_vertex (he ▸ hr.1)
  have hq : q ∈ P.K.extremePoints ℝ :=
    P.layout.end_vertex ((he.trans (segment_symm ℝ p q)) ▸ hr.1)
  rcases P.levels hp with hp' | hp' <;> rcases P.levels hq with hq' | hq'
  · exact (hr.2.1 (he.subset.trans
      (((P.net.faces.facets P.vr).convex P.layout.convex).segment_subset hp' hq'))).elim
  · exact ⟨p,hp',q,hq',he⟩
  · exact ⟨q,hq',p,hp',he.trans (segment_symm ℝ p q)⟩
  · exact (hr.2.2 (he.subset.trans
      (((P.net.faces.facets P.vl).convex P.layout.convex).segment_subset hp' hq'))).elim

theorem cut_rib (hb : p ∈ P.V P.r) (hp : p ∈ P.K.extremePoints ℝ) :
    ∃ E ∈ P.C, P.Rib E ∧ p ∈ E := by
  obtain ⟨E,hE,hp⟩ := P.layout.vertex_cut hp
  exact ⟨E,hE,⟨P.layout.cut_edge hE,P.layout.base_whole P.net.base_hinges hE,
    fun h => P.disjoint_caps hb (h hp)⟩,hp⟩

end PetalSurface

end Prismatoid

