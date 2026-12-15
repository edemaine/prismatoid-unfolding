import PrismatoidIntersection

/-!
The hull is the intersection of its finitely many facet halfspaces.
Pulling them back by the inverse of each development gives a finite
halfplane description of each planar polygon.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

/-- A closed segment from a point of S to one outside S meets ∂S. -/
theorem crosses_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {p q : E} (hp : p ∈ S) (hq : q ∉ S) :
    ∃ w ∈ segment ℝ p q, w ∈ frontier S := by
  have h : segment ℝ p q ⊆ closure S ∪ (interior S)ᶜ :=
    fun _ _ => or_iff_not_imp_left.mpr fun hn hi => hn (subset_closure (interior_subset hi))
  obtain ⟨w,hw,h₁,h₂⟩ := isPreconnected_closed_iff.mp (convex_segment p q).isPreconnected
    _ _ isClosed_closure isOpen_interior.isClosed_compl h
    ⟨_,left_mem_segment _ _ _,subset_closure hp⟩
    ⟨_,right_mem_segment _ _ _,fun hi => hq (interior_subset hi)⟩
  exact ⟨w,hw,h₁,h₂⟩

structure Layout {I : Type*} (K : Set Space) (valid : I → Prop) (V : I → Set Space)
    (R : I → I → Prop) (r : I) (F : I → Space → Point) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  inside : (interior K).Nonempty
  tree : Tree valid R r
  faces : Catalog K valid V
  boundary : (⋃ i ∈ {i | valid i}, V i) = frontier K
  embedded : Embedded valid V R F

namespace Layout

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

def panel (hi : valid i) : Panel K (V i) (F i) :=
  Classical.choice ((M.faces.facets hi).panel M.compact M.convex
    (M.embedded.rigid hi).1 (M.embedded.rigid hi).2)

include M

theorem ne (hi : valid i) (hj : valid j) (hn : i ≠ j) : V i ≠ V j :=
  fun e => hn ((M.faces.covers (V j) (M.faces.facets hj)).unique ⟨hi,e⟩ ⟨hj,rfl⟩)

theorem subset (hi : valid i) : V i ⊆ K := fun _ hp => ((M.panel hi).side.zero.mp hp).1

theorem body (hi : valid i) : Disks.Body (placed V F i) := (M.panel hi).body

omit M in
theorem part (hi : valid i) : placed V F i ⊆ region V F {i | valid i} :=
  fun _ h => mem_iUnion₂.mpr ⟨i,hi,h⟩

theorem segment_of_meet (hi : valid i) (hj : valid j) (hn : i ≠ j)
    (hm : (V i ∩ V j).Nonempty) : ∃ a b : Space, V i ∩ V j = segment ℝ a b :=
  (M.panel hi).inter_segment (M.panel hj) M.compact M.convex (M.ne hi hj hn) hm

theorem triple (hi : valid i) (hj : valid j) (hk : valid k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (V i ∩ V j ∩ V k).Subsingleton :=
  (M.panel hi).triple (M.panel hj) (M.panel hk)
    (M.ne hi hj hij) (M.ne hi hk hik) (M.ne hj hk hjk)

theorem edge_pair (hi : valid i) (hj : valid j) (hk : valid k) (hij : i ≠ j)
    (hn : p ≠ q) (hp : p ∈ V i ∩ V j) (hq : q ∈ V i ∩ V j)
    (hz : z ∈ openSegment ℝ p q) (h : z ∈ V k) : i = k ∨ j = k := by
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := (M.panel hk).side.open_edge (M.subset hi hp.1) (M.subset hi hq.1) hz h
  exact hn (M.triple hi hj hk hij hh.1 hh.2 ⟨hp,h₁⟩ ⟨hq,h₂⟩)

theorem one (hi : valid i) (hj : valid j) (hp : p ∈ V i) (hp' : p ∈ V j)
    (h : F i p ∈ interior (placed V F i)) : i = j := by
  by_contra hn
  exact M.ne hi hj hn ((M.panel hi).only (M.panel hj) hp h hp')

theorem no_overlap (hi : valid i) (hj : valid j) (hn : i ≠ j) :
    Disjoint (interior (placed V F i)) (placed V F j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp,rfl⟩ := interior_subset hx
  obtain ⟨q,hq,e⟩ := hy
  obtain ⟨rfl,_⟩ := (M.embedded.exact_contact hi hj hp hq).mp e.symm
  exact hn (M.one hi hj hp hq hx)

theorem halfspaces : K = {p | ∀ i : Subtype valid, 0 ≤ (M.panel i.property).g p} := by
  ext p
  refine ⟨fun hp i => (M.panel i.property).side.nn hp,fun hp => ?_⟩
  by_contra hn
  obtain ⟨q,hq⟩ := M.inside
  obtain ⟨z,hz,hf⟩ := crosses_frontier (interior_subset hq) hn
  rw [← M.boundary] at hf
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp hf
  have h := (M.panel hi).side
  have he := (h.zero.mp hz').2
  obtain ⟨u,v,hu,hv,e,rfl⟩ := hz
  rw [h.aff _ _ _ _ e,smul_eq_mul,smul_eq_mul] at he
  have h₀ : u = 0 := by
    by_contra h'
    exact (add_pos_of_pos_of_nonneg (mul_pos (hu.lt_of_ne (Ne.symm h')) (h.positive hq))
      (mul_nonneg hv (hp ⟨i,hi⟩))).ne' he
  rw [h₀,show v = 1 by linarith,zero_smul,one_smul,zero_add] at hz'
  exact hn (M.subset hi hz')

theorem halfplanes (hi : valid i) :
    placed V F i =
      {x | ∀ j : Subtype valid, 0 ≤ (M.panel j.property).g ((M.panel hi).back x)} := by
  change F i '' V i = _
  rw [(M.panel hi).preimage]
  ext x
  exact Set.ext_iff.mp M.halfspaces ((M.panel hi).back x)

end Layout

end Prismatoid.Solid

