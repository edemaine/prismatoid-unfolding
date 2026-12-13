import PrismatoidEnds

/-!
The entire boundary of a developed disk is accounted for by
both copies of its cut ridges. In particular the boundary is a
finite union of nondegenerate, whole polyhedral edges.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Disks

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

def pairs (valid : I → Prop) : Set (I × I) :=
  {e | valid e.1 ∧ valid e.2 ∧ e.1 ≠ e.2}

def cuts (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop) : Set (I × I) :=
  {e ∈ pairs valid | (¬ R e.1 e.2) ∧ (¬ R e.2 e.1) ∧ EdgeSegment (V e.1 ∩ V e.2)}

def edgeImage (V : I → Set Space) (F : I → Space → Point) (e : I × I) :=
  F e.1 '' (V e.1 ∩ V e.2)

def corners (valid : I → Prop) (V : I → Set Space) (F : I → Space → Point) :=
  ⋃ e ∈ pairs valid, F e.1 '' ends (V e.1 ∩ V e.2)

namespace Layout

include M

theorem finite_pairs : (pairs valid).Finite :=
  (M.tree.finite.prod M.tree.finite).subset (fun _ h => ⟨h.1,h.2.1⟩)

theorem finite_cuts : (cuts valid V R).Finite :=
  M.finite_pairs.subset (fun _ h => h.1)

theorem finite_corners : (corners valid V F).Finite := by
  apply M.finite_pairs.biUnion
  rintro ⟨i,j⟩ ⟨hi,hj,hn⟩
  change (F i '' ends (V i ∩ V j)).Finite
  apply Set.Finite.image
  rcases Set.eq_empty_or_nonempty (V i ∩ V j) with h | h
  · rw [h]
    exact (Set.finite_empty).subset (fun _ hz => hz.1)
  obtain ⟨a,b,he⟩ := M.segment_of_meet hi hj hn h
  rw [he]
  exact finite_ends a b

theorem cut_segment {e : I × I} (h : e ∈ cuts valid V R) :
    ∃ a b, a ≠ b ∧ edgeImage V F e = segment ℝ a b := by
  obtain ⟨a,b,hn,he⟩ := h.2.2.2
  have ha : a ∈ V e.1 ∩ V e.2 := he.symm ▸ left_mem_segment ℝ _ _
  have hb : b ∈ V e.1 ∩ V e.2 := he.symm ▸ right_mem_segment ℝ _ _
  obtain ⟨hf,hr⟩ := M.embedded.rigid h.1.1
  exact ⟨_,_,fun e' => hn (hr.inj ha.1 hb.1 e'),by rw [edgeImage,he,hf.segment]⟩

theorem net_compact : IsCompact (region V F {i | valid i}) :=
  M.tree.finite.isCompact_biUnion fun _ hi => (M.body hi).compact

theorem touches (hx : x ∈ frontier (region V F {i | valid i})) :
    ∃ i, valid i ∧ ∃ p ∈ V i, F i p = x ∧ x ∈ frontier (placed V F i) := by
  have h := hx.1
  rw [M.net_compact.isClosed.closure_eq] at h
  obtain ⟨i,hi,p,hp,rfl⟩ := mem_iUnion₂.mp h
  exact ⟨i,hi,p,hp,rfl,subset_closure (mem_image_of_mem _ hp),
    fun h => hx.2 (interior_mono (part hi) h)⟩

theorem cut_of_frontier (hi : valid i) (hj : valid j) (hij : i ≠ j)
    (hn : p ≠ q) (he : V i ∩ V j = segment ℝ p q) (hz : z ∈ openSegment ℝ p q)
    (hx : F i z ∈ frontier (region V F {i | valid i})) : (i,j) ∈ cuts valid V R := by
  have hm : z ∈ V i ∩ V j := he.symm ▸ openSegment_subset_segment ℝ p q hz
  refine ⟨⟨hi,hj,hij⟩,fun h => hx.2 (M.regular_inside ?_),
    fun h => hx.2 (M.regular_inside ?_),p,q,hn,he⟩
  · exact Or.inr ⟨i,j,h,p,q,hn,(inter_comm _ _).trans he,
      z,hz,(M.embedded.uncut h).2 ⟨hm.2,hm.1⟩⟩
  · exact Or.inr ⟨j,i,h,p,q,hn,he,z,hz,rfl⟩

theorem perimeter :
    frontier (region V F {i | valid i}) = ⋃ e ∈ cuts valid V R, edgeImage V F e := by
  have hc : IsClosed (⋃ e ∈ cuts valid V R, edgeImage V F e) := by
    apply M.finite_cuts.isClosed_biUnion
    intro e he
    obtain ⟨a,b,_,h⟩ := M.cut_segment he
    exact h.symm ▸ (compact_seg a b).isClosed
  apply Set.Subset.antisymm
  · refine remove_finite M.finite_corners hc ?_ ?_
    · intro x hx
      obtain ⟨i,hi,p,hp,rfl,hf⟩ := M.touches hx
      obtain ⟨j,hj,hij,hp'⟩ := M.piece_frontier hi hp hf
      by_cases h : p ∈ ends (V i ∩ V j)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(i,j),⟨hi,hj,hij⟩,_,h,rfl⟩)
      have he := not_not.mp (fun hn => h ⟨⟨hp,hp'⟩,hn⟩)
      obtain ⟨a,b,hn,h₁,h₂⟩ := he
      exact Or.inl (mem_iUnion₂.mpr
        ⟨(i,j),M.cut_of_frontier hi hj hij hn h₁ h₂ hx,p,⟨hp,hp'⟩,rfl⟩)
    · intro x hx
      obtain ⟨i,hi,p,hp,rfl,_⟩ := M.touches hx
      exact ⟨_,M.body hi,mem_image_of_mem _ hp,part hi⟩
  · intro x hx
    obtain ⟨e,h,hx⟩ := mem_iUnion₂.mp hx
    exact M.cut_copy h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2.1 hx

end Layout

end Prismatoid.Solid

