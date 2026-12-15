import PrismatoidIncidence

/-!
Use a set of actual closed segments in space to specify the cuts,
removing all reference to the indexing of the facets.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)
variable {E : Set Space} {l : I}

def cutSet (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop) : Set (Set Space) :=
  (fun e : I × I => V e.1 ∩ V e.2) '' cuts valid V R

theorem pair_reverse {e : I × I} (h : e ∈ cuts valid V R) :
    (e.2,e.1) ∈ cuts valid V R := by
  obtain ⟨⟨h₁,h₂,hn⟩,ha,hb,hs⟩ := h
  exact ⟨⟨h₂,h₁,hn.symm⟩,hb,ha,by change EdgeSegment (V e.2 ∩ V e.1); rwa [inter_comm]⟩

namespace Layout

include M

theorem finite_set : (cutSet valid V R).Finite := M.finite_cuts.image _

theorem cut_edge (h : E ∈ cutSet valid V R) : Ridge K E := by
  obtain ⟨e,he,rfl⟩ := h
  exact (M.faces.facets he.1.1).ridge (M.faces.facets he.1.2.1) he.2.2.2

theorem on_cut (h : E ∈ cutSet valid V R) (hi : valid i) (hs : E ⊆ V i) :
    ∃ j, (i,j) ∈ cuts valid V R ∧ V i ∩ V j = E := by
  obtain ⟨⟨k,l⟩,he,rfl⟩ := h
  rcases M.incidence he.1.1 he.1.2.1 hi he.1.2.2 he.2.2.2 hs with e | e
  · exact ⟨l,e ▸ he,by rw [← e]⟩
  · exact ⟨k,e ▸ pair_reverse he,by rw [← e]; exact inter_comm _ _⟩

theorem retained (hr : R j i) : V i ∩ V j ∉ cutSet valid V R := by
  intro h
  obtain ⟨hj,hi⟩ := M.tree.endpoints hr
  obtain ⟨e,he,eq⟩ := h
  rcases M.unique_pair hi hj (M.tree.distinct hr) (M.embedded.uncut hr).1
    he.1.1 he.1.2.1 he.1.2.2 eq.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact he.2.2.1 hr
  · exact he.2.1 hr

omit M in
theorem cut_or_retained (hi : valid i) (hj : valid j) (hn : i ≠ j)
    (he : EdgeSegment (V i ∩ V j)) (h : V i ∩ V j ∉ cutSet valid V R) :
    R i j ∨ R j i := by
  by_contra! e
  exact h ⟨(i,j),⟨⟨hi,hj,hn⟩,e.1,e.2,he⟩,rfl⟩

theorem base_whole (hb : ∀ ⦃i⦄, valid i → (R r i ↔ EdgeSegment (V i ∩ V r)))
    (h : E ∈ cutSet valid V R) : ¬E ⊆ V r := by
  intro hs
  obtain ⟨j,he,_⟩ := M.on_cut h M.tree.root_valid hs
  exact he.2.1 ((hb he.1.2.1).mpr (pair_reverse he).2.2.2)

theorem lid_one (ht : CapTree valid R r l) :
    ∃! E, Ridge K E ∧ E ⊆ V l ∧ E ∉ cutSet valid V R := by
  obtain ⟨i,hi,_⟩ := ht.short
  refine ⟨V l ∩ V i,⟨(M.embedded.ridge M.tree M.faces hi).1,
    inter_subset_left,M.retained hi⟩,?_⟩
  rintro E ⟨he,hs,hn⟩
  obtain ⟨j,hj,hlj,rfl⟩ := M.mate ht.lid_valid he hs
  have h := cut_or_retained ht.lid_valid hj hlj he.1 hn
  rw [ht.one_hinge.unique h.symm (Or.inl hi)]

theorem cuts_boundary :
    M.fold '' {x | x.val ∈ frontier (net valid V F)} = ⋃₀ cutSet valid V R := by
  rw [M.boundary_range,cutSet,sUnion_image]

theorem two_copies (h : E ∈ cutSet valid V R) :
    ∃ a b, a ≠ b ∧ E = segment ℝ a b ∧ ∀ p ∈ openSegment ℝ a b,
      ∃ x y : ↥(net valid V F), x ≠ y ∧ x.val ∈ frontier (net valid V F) ∧
        y.val ∈ frontier (net valid V F) ∧ M.fold x = p ∧ M.fold y = p := by
  obtain ⟨⟨i,j⟩,he,rfl⟩ := h
  obtain ⟨⟨hi,hj,hn⟩,ha,hb,a,b,hne,hs⟩ := he
  change V i ∩ V j = _ at hs
  refine ⟨a,b,hne,hs,fun p hp => ?_⟩
  have hm : p ∈ V i ∩ V j := hs.symm ▸ openSegment_subset_segment ℝ _ _ hp
  have hx := part (V := V) (F := F) hi (mem_image_of_mem _ hm.1)
  have hy := part (V := V) (F := F) hj (mem_image_of_mem _ hm.2)
  exact ⟨⟨_,hx⟩,⟨_,hy⟩,fun e => M.cut_separated hi hj hn ha hb hne hs hp
    (congrArg Subtype.val e),M.cut_copy hi hj hn ha hb ⟨_,hm,rfl⟩,
    M.cut_copy hj hi hn.symm hb ha ⟨_,⟨hm.2,hm.1⟩,rfl⟩,
    M.fold_on hi hm.1 hx,M.fold_on hj hm.2 hy⟩

end Layout

end Prismatoid.Solid

