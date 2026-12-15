import PrismatoidPaper

/-!
A single finite polygonal partition witnesses both the net
definition and the bijection with the original facets.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

theorem reindex {J D : Type*} {S : Set J} {n : ℕ} (e : Fin n ≃ ↥S) (A : J → Set D) :
    (⋃ i, A (e i).val) = ⋃ j ∈ S, A j := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨_,(e i).property,hi⟩
  · intro h
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp h
    obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
    exact mem_iUnion.mpr ⟨i,by rw [hi]; exact h⟩

theorem every_piece (hi : valid i) :
    (M.panel hi).intoSpace '' piece V F i = xyz '' V i := (M.panel hi).into_image

theorem whole : Spec.WholeFacets (xyz '' K) (paper valid V F) M.refold := by
  obtain ⟨n,⟨e⟩⟩ := numbering M.tree.finite
  refine ⟨n,fun i => piece V F (e i).val,fun i => (M.panel (e i).property).intoSpace,
    fun i => M.piece_polygon (e i).property,?_,?_,fun i => M.refold_piece (e i).property,?_,?_⟩
  · intro i j h
    exact M.piece_separate (e i).property (e j).property fun he => h (e.injective (Subtype.ext he))
  · rw [reindex e (piece V F),paper,net,region,image_iUnion₂]
    rfl
  · intro i
    rw [M.every_piece,facet_iff]
    exact M.faces.facets (e i).property
  · intro S hS
    obtain ⟨S,rfl⟩ := xyz_all S
    obtain ⟨i,⟨hi,hi'⟩,hu⟩ := M.faces.covers S (facet_iff.mp hS)
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    refine ⟨j,?_,?_⟩
    · refine (M.every_piece (e j).property).trans ?_
      rw [hj]
      exact congrArg (Set.image xyz) hi'
    · intro k hk
      rw [M.every_piece,image_eq_image xyz.injective] at hk
      apply e.injective
      rw [hj]
      exact Subtype.ext (hu _ ⟨(e k).property,hk⟩)

include M

theorem finite_boundary :
    ∃ n : ℕ, ∃ a b : Fin n → Spec.Plane,
      frontier (paper valid V F) = ⋃ i, segment ℝ (a i) (b i) := by
  obtain ⟨n,⟨e⟩⟩ := numbering M.finite_cuts
  have h (i : Fin n) : ∃ p q, xy '' edgeImage V F (e i).val = segment ℝ p q := by
    obtain ⟨a,b,_,he⟩ := M.cut_segment (e i).property
    exact ⟨xy a,xy b,by rw [he,xy_aff.segment]⟩
  choose a b hab using h
  refine ⟨n,a,b,?_⟩
  rw [paper,← xy.image_frontier,net,M.perimeter,← reindex e,image_iUnion]
  exact iUnion_congr hab

theorem is_net : Spec.IsNetOf (frontier (xyz '' K)) (paper valid V F) M.refold := by
  obtain ⟨n,P,G,hp,hd,hu,hg,_⟩ := M.whole
  exact ⟨M.paper_disk,M.refold_cont,M.refold_range,fun x hx y _ => M.refold_unique x y hx,
    ⟨n,P,hp,hd,hu,G,hg⟩,M.finite_boundary⟩

end Prismatoid.Solid.Layout

