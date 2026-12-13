import PrismatoidFolding

/-!
An exposed nondegenerate segment belongs to exactly two facets,
and it is their whole intersection. Thus the combinatorial rule of
keeping the base adjacencies retains every exposed edge of the base.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)
variable {E S : Set Space}

theorem Ridge.subset (h : Ridge K E) : E ⊆ K := by
  obtain ⟨_,f,_,rfl⟩ := h
  exact peak_subset _ _

theorem SupportPlane.whole_segment {g : Space → ℝ} (h : SupportPlane K S g) {a b : Space}
    (hs : segment ℝ p q ⊆ K) (hn : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (ha' : a ∈ segment ℝ p q) (hb' : b ∈ segment ℝ p q) : segment ℝ p q ⊆ S := by
  rw [segment_eq_image_lineMap] at ha' hb'
  obtain ⟨u,_,rfl⟩ := ha'
  obtain ⟨v,_,rfl⟩ := hb'
  have h₁ := (h.zero.mp ha).2
  have h₂ := (h.zero.mp hb).2
  have hne : u ≠ v := fun e => hn (congrArg (AffineMap.lineMap p q) e)
  simp only [AffineMap.lineMap_apply_module,h.aff _ _ _ _ (sub_add_cancel ..),smul_eq_mul] at h₁ h₂
  have he := (mul_eq_zero.mp (show (u-v)*(g q-g p) = 0 by
    linarith only [h₁,h₂])).resolve_left (sub_ne_zero.mpr hne)
  rw [sub_eq_zero.mp he] at h₁
  have hz : g p = 0 := by linarith only [h₁]
  rintro z h₃
  refine h.zero.mpr ⟨hs h₃,?_⟩
  obtain ⟨s,t,_,_,e,rfl⟩ := h₃
  rw [h.aff _ _ _ _ e,sub_eq_zero.mp he,hz,smul_zero,smul_zero,zero_add]

namespace Layout

include M

theorem ridge_support (h : Ridge K E) : ∃ g, SupportPlane K E g := by
  obtain ⟨he,f,hf,rfl⟩ := h
  have hn : peak K f ≠ K := by
    intro e
    obtain ⟨p,q,_,hs⟩ := he
    apply (M.faces.facets M.tree.root_valid).1
    exact ⟨p,q,(M.subset M.tree.root_valid).trans ((e.symm.trans hs).subset)⟩
  obtain ⟨p,_,_,he⟩ := he
  exact support_of_peak hf (p := p) (by rw [he]; exact left_mem_segment ℝ _ _) hn

theorem incident (h : Ridge K E) : ∃ i, valid i ∧ E ⊆ V i := by
  obtain ⟨g,hg⟩ := M.ridge_support h
  obtain ⟨a,b,_,he⟩ := h.1
  let z := midpoint ℝ a b
  have hz : z ∈ E := he.symm ▸ midpoint_mem_segment _ _
  have hz' : z ∈ frontier K :=
    ⟨subset_closure (h.subset hz),fun hi => (hg.positive hi).ne' (hg.zero.mp hz).2⟩
  rw [← M.boundary] at hz'
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp hz'
  have hs : segment ℝ a b ⊆ K := he ▸ h.subset
  obtain ⟨ha,hb⟩ := (M.panel hi).side.open_edge (hs (left_mem_segment _ _ _))
    (hs (right_mem_segment _ _ _)) (midpoint_mem_openSegment _ _) hz'
  exact ⟨i,hi,he ▸ ((M.faces.facets hi).convex M.convex).segment_subset ha hb⟩

theorem mate (hi : valid i) (h : Ridge K E) (hs : E ⊆ V i) :
    ∃ j, valid j ∧ i ≠ j ∧ V i ∩ V j = E := by
  obtain ⟨g,hg⟩ := M.ridge_support h
  obtain ⟨a,b,hn,he⟩ := h.1
  let z := midpoint ℝ a b
  have hz : z ∈ E := he.symm ▸ midpoint_mem_segment _ _
  have hf : F i z ∈ frontier (placed V F i) := by
    refine ⟨subset_closure (mem_image_of_mem _ (hs hz)),fun hx => ?_⟩
    exact (M.faces.facets hi).1 ⟨a,b,((M.panel hi).active hg (hs hz) hx hz).trans he.subset⟩
  obtain ⟨j,hj,hij,hz'⟩ := M.piece_frontier hi (hs hz) hf
  obtain ⟨p,q,hm⟩ := M.segment_of_meet hi hj hij ⟨z,hs hz,hz'⟩
  have ha : a ∈ E := he.symm ▸ left_mem_segment ℝ _ _
  have hb : b ∈ E := he.symm ▸ right_mem_segment ℝ _ _
  obtain ⟨ha',hb'⟩ := (M.panel hj).side.open_edge
    (h.subset ha) (h.subset hb) (midpoint_mem_openSegment _ _) hz'
  have hl : E ⊆ V i ∩ V j :=
    subset_inter hs (he.subset.trans (((M.faces.facets hj).convex M.convex).segment_subset ha' hb'))
  have hr : segment ℝ p q ⊆ K := hm.symm.subset.trans (inter_subset_left.trans (M.subset hi))
  exact ⟨j,hj,hij,Set.Subset.antisymm
    (hm.subset.trans (hg.whole_segment hr hn ha hb (hm.subset (hl ha)) (hm.subset (hl hb)))) hl⟩

theorem incidence (hi : valid i) (hj : valid j) (hk : valid k) (hne : i ≠ j)
    (he : EdgeSegment (V i ∩ V j)) (hs : V i ∩ V j ⊆ V k) : i = k ∨ j = k := by
  by_contra! h
  exact edge_not_subsingleton he (fun _ hp _ hq =>
    M.triple hi hj hk hne h.1 h.2 ⟨hp,hs hp⟩ ⟨hq,hs hq⟩)

theorem unique_pair (hi : valid i) (hj : valid j) (hne : i ≠ j) (he : EdgeSegment (V i ∩ V j))
    {l : I} (hk : valid k) (hl : valid l) (hkl : k ≠ l) (h : V i ∩ V j = V k ∩ V l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have h₁ := M.incidence hi hj hk hne he (h.subset.trans inter_subset_left)
  have h₂ := M.incidence hi hj hl hne he (h.subset.trans inter_subset_right)
  rcases h₁ with e | e <;> rcases h₂ with e' | e'
  · exact (hkl (e.symm.trans e')).elim
  · exact Or.inl ⟨e,e'⟩
  · exact Or.inr ⟨e',e⟩
  · exact (hkl (e.symm.trans e')).elim

end Layout

end Prismatoid.Solid

