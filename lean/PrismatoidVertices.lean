import PrismatoidRealize
import Mathlib.Analysis.Convex.Strict.Extreme

/-!
Vertices are the extreme points of the solid. Every cut segment has
vertices as endpoints, and every vertex belongs to a cut segment.
In fact every copy of an extreme point is on the net's perimeter.
-/

noncomputable section

namespace Prismatoid.Solid

open Set AffineMap

variable {D E : Type*} [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]
  {f : D → E} {S : Set D} {a b : D}

theorem Aff.extreme_image (hf : Aff f) (hc : Convex ℝ S) (hi : InjOn f S) :
    (f '' S).extremePoints ℝ = f '' S.extremePoints ℝ := by
  ext x
  rw [mem_extremePoints_iff_forall_segment]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,h⟩
    refine ⟨p,mem_extremePoints_iff_forall_segment.mpr ⟨hp,?_⟩,rfl⟩
    intro a ha b hb hs
    have he : f p ∈ _root_.segment ℝ (f a) (f b) := by rw [← hf.segment]; exact mem_image_of_mem _ hs
    exact (h _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) he).imp
      (hi ha hp) (hi hb hp)
  · rintro ⟨p,hp,rfl⟩
    refine ⟨mem_image_of_mem _ hp.1,?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hs
    rw [← hf.segment] at hs
    obtain ⟨q,hq,hq'⟩ := hs
    have he := hi (hc.segment_subset ha hb hq) hp.1 hq'
    exact ((mem_extremePoints_iff_forall_segment.mp hp).2 a ha b hb (he ▸ hq)).imp
      (congrArg f) (congrArg f)

theorem segment_vertex (a b : D) : a ∈ (segment ℝ a b).extremePoints ℝ := by
  by_cases hn : a = b
  · subst b
    rw [segment_same,extremePoints_singleton]
    exact mem_singleton _
  refine ⟨left_mem_segment _ _ _,?_⟩
  intro x hx y hy h
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  rw [openSegment_eq_image_lineMap] at h
  obtain ⟨u,hu,he⟩ := h
  rw [← (lineMap a b).apply_lineMap] at he
  have hz := lineMap_injective ℝ hn (he.trans (lineMap_apply_zero _ _).symm)
  rw [lineMap_apply_ring] at hz
  have hs' : s = 0 := by
    by_contra h'
    exact (add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hu.2) (hs.1.lt_of_ne (Ne.symm h')))
      (mul_nonneg hu.1.le ht.1)).ne' hz
  rw [hs',lineMap_apply_zero]

theorem segment_vertex_cases (h : a ∈ S) (h' : b ∈ S)
    {x : D} (hx : x ∈ S.extremePoints ℝ) (hp : x ∈ segment ℝ a b) :
    x = a ∨ x = b :=
  ((mem_extremePoints_iff_forall_segment.mp hx).2 a h b h' hp).imp Eq.symm Eq.symm

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)
variable {W : Set Space}

theorem SupportPlane.isExtreme {g : Space → ℝ} (h : SupportPlane K W g) : IsExtreme ℝ K W :=
  ⟨fun _ hp => (h.zero.mp hp).1,fun _ hp _ hq _ hz h' => (h.open_edge hp hq h' hz).1⟩

theorem Facet.isExtreme (h : Facet K W) : IsExtreme ℝ K W := by
  obtain ⟨g,hg⟩ := h.support
  exact hg.isExtreme

namespace Layout

include M

theorem end_vertex (he : Ridge K (segment ℝ p q)) : p ∈ K.extremePoints ℝ := by
  obtain ⟨_,hg⟩ := M.ridge_support he
  exact hg.isExtreme.extremePoints_subset_extremePoints (segment_vertex p q)

theorem vertex_frontier (hi : valid i) (hv : p ∈ K.extremePoints ℝ) (hp : p ∈ V i) :
    F i p ∈ frontier (net valid V F) := by
  refine ⟨subset_closure (part hi (mem_image_of_mem _ hp)),fun hx => ?_⟩
  rcases M.interior_iff.mp hx with ⟨j,hj,hz⟩ | ⟨j,k,h,a,b,hn,hs,z,hz,hz'⟩
  · obtain ⟨q,hq,e⟩ := interior_subset hz
    have h := ((M.embedded.exact_contact hj hi hq hp).mp e).1
    subst q
    have he : p ∈ (V j).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset (M.subset hj) ⟨hq,hv⟩
    apply Set.disjoint_left.mp (disjoint_interior_extremePoints _) hz
    rw [← e,placed,(M.panel hj).aff.extreme_image
      ((M.faces.facets hj).convex M.convex) (M.panel hj).rigid.inj]
    exact mem_image_of_mem _ he
  · have hk := (M.tree.endpoints h).2
    have ht : segment ℝ a b ⊆ V k := hs.symm.subset.trans inter_subset_left
    have h₁ := ht (openSegment_subset_segment ℝ _ _ hz)
    have e := ((M.embedded.exact_contact hk hi h₁ hp).mp hz').1
    subst z
    have h₂ := ht.trans (M.subset hk)
    obtain ⟨h₃,h₄⟩ := (mem_extremePoints.mp hv).2 _ (h₂ (left_mem_segment _ _ _))
      _ (h₂ (right_mem_segment _ _ _)) hz
    exact hn (h₃.trans h₄.symm)

theorem vertex_cut (hv : p ∈ K.extremePoints ℝ) : ∃ E ∈ cutSet valid V R, p ∈ E := by
  have hf : p ∈ frontier K :=
    ⟨subset_closure hv.1,fun hi => Set.disjoint_left.mp (disjoint_interior_extremePoints K) hi hv⟩
  rw [← M.boundary] at hf
  obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hf
  apply mem_sUnion.mp
  rw [← M.cuts_boundary]
  exact ⟨_,M.vertex_frontier hi hv hp,M.fold_on hi hp (part hi (mem_image_of_mem _ hp))⟩

end Layout

end Prismatoid.Solid

