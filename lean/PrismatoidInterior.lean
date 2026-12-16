import PrismatoidOpenHinge
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Convex.PathConnected

/-!
The interior of the net is exactly the union of the face interiors
and the open retained edges. The induction also covers a vertex
where several leaves meet.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Disks

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

theorem interior_when_alone {S T : Set Point} (ht : IsClosed T)
    (h : x ∈ interior (S ∪ T)) (hn : x ∉ T) : x ∈ interior S := by
  have hs : interior (S ∪ T) ∩ Tᶜ ⊆ S :=
    fun _ hy => (interior_subset hy.1).resolve_right hy.2
  exact interior_maximal hs (isOpen_interior.inter ht.isOpen_compl) ⟨h,hn⟩

theorem leaf_interior {S T U : Set Point} {a b : Point} (hs : Body S) (ht : Body T)
    (hu : IsClosed U) (ht' : T ⊆ U) (hne : a ≠ b) (he : S ∩ T = segment ℝ a b)
    (he' : S ∩ U ⊆ T) (h : x ∈ interior (S ∪ U)) :
    x ∈ interior S ∨ x ∈ interior U ∨ x ∈ openSegment ℝ a b := by
  by_cases h₁ : x ∈ S
  · by_cases h₂ : x ∈ U
    · right; right
      have hl := end_exposed hs ht hu ht' hne he he'
      have hr := end_exposed hs ht hu ht' hne.symm (he.trans (segment_symm ℝ a b)) he'
      exact mem_openSegment_of_ne_left_right (fun e => hl (e.symm ▸ h))
        (fun e => hr (e.symm ▸ h)) (he ▸ (show x ∈ S ∩ T from ⟨h₁,he' ⟨h₁,h₂⟩⟩))
    · exact Or.inl (interior_when_alone hu h h₂)
  · rw [union_comm] at h
    exact Or.inr (Or.inl (interior_when_alone hs.compact.isClosed h h₁))

theorem Aff.open_image {f : Space → Point} (hf : Aff f) (a b : Space) :
    f '' openSegment ℝ a b = openSegment ℝ (f a) (f b) := by
  ext x
  constructor
  · rintro ⟨_,⟨u,v,hu,hv,he,rfl⟩,rfl⟩
    exact ⟨u,v,hu,hv,he,(hf _ _ _ _ he).symm⟩
  · rintro ⟨u,v,hu,hv,he,rfl⟩
    exact ⟨_,⟨u,v,hu,hv,he,rfl⟩,hf _ _ _ _ he⟩

theorem Tree.distinct (ht : Tree valid R r) (h : R j i) : i ≠ j := by
  intro e
  subst j
  exact lt_irrefl _ ((ht.wellFounded.apply i).rank_lt_of_rel h)

def regular (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop)
    (F : I → Space → Point) (x : Point) : Prop :=
  (∃ i, valid i ∧ x ∈ interior (placed V F i)) ∨
  ∃ j i, R j i ∧ ∃ p q, p ≠ q ∧ V i ∩ V j = segment ℝ p q ∧ x ∈ F i '' openSegment ℝ p q

namespace Layout

include M

theorem hinge_shape (h : R j i) (hn : p ≠ q) (he : V i ∩ V j = segment ℝ p q) :
    F i p ≠ F i q ∧ placed V F i ∩ placed V F j = segment ℝ (F i p) (F i q) := by
  obtain ⟨hj,hi⟩ := M.tree.endpoints h
  obtain ⟨hf,hr⟩ := M.embedded.rigid hi
  have hp : p ∈ V i ∩ V j := he.symm ▸ left_mem_segment ℝ _ _
  have hq : q ∈ V i ∩ V j := he.symm ▸ right_mem_segment ℝ _ _
  rw [hinge_image M.embedded h hi hj,he,hf.segment]
  exact ⟨fun e => hn (hr.inj hp.1 hq.1 e),rfl⟩

theorem regular_inside (h : regular valid V R F x) : x ∈ interior (region V F {i | valid i}) := by
  rcases h with ⟨i,hi,hx⟩ | ⟨j,i,h,p,q,hn,he,hx⟩
  · exact interior_mono (part hi) hx
  · obtain ⟨hj,hi⟩ := M.tree.endpoints h
    obtain ⟨hn',he'⟩ := M.hinge_shape h hn he
    rw [(M.panel hi).aff.open_image] at hx
    exact interior_mono (union_subset (part hi) (part hj))
      (inside_hinge (M.body hi) (M.body hj) hn' he' hx)

theorem inside_part (s : Finset I) (hs : hereditary R s) (hv : ∀ i ∈ s, valid i) (hr : r ∈ s)
    (hx : x ∈ interior (region V F s)) : regular valid V R F x := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : (s.erase r).Nonempty
    · obtain ⟨i,hi,hi',hmax⟩ := M.tree.deepest hn
      obtain ⟨j,hj,_⟩ := M.tree.unique_parent (hv i hi) hi'
      have hs' : hereditary R (s.erase i : Finset I) := by
        intro k l hk h
        have hm := (Finset.mem_erase.mp hk).2
        exact Finset.mem_erase.mpr ⟨fun e => hmax _ hm (e ▸ h),hs hm h⟩
      have hv' (k) (hk : k ∈ s.erase i) : valid k := hv _ (Finset.mem_erase.mp hk).2
      have hr' := Finset.mem_erase.mpr ⟨hi'.symm,hr⟩
      have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨fun e => hmax i hi (e ▸ hj),hs hi hj⟩
      have hu : IsCompact (region V F (s.erase i)) :=
        (s.erase i).isCompact_biUnion (fun k hk => (M.body (hv' _ hk)).compact)
      have hin : placed V F j ⊆ region V F (s.erase i) :=
        fun _ hp => mem_iUnion₂.mpr ⟨j,hj',hp⟩
      obtain ⟨p,q,hn',he⟩ := (M.embedded.uncut hj).1
      obtain ⟨hne,hmeet⟩ := M.hinge_shape hj hn' he
      have hleaf := M.tree.leaf_contact M.embedded hs' hv' (Finset.notMem_erase i s) hj
      rw [region_erase V F hi] at hx
      rcases leaf_interior (M.body (hv _ hi)) (M.body (hv' _ hj')) hu.isClosed hin hne hmeet
        hleaf hx with h | h | h
      · exact Or.inl ⟨_,hv _ hi,h⟩
      · exact ih _ (Finset.erase_ssubset hi) hs' hv' hr' h
      · exact Or.inr ⟨_,_,hj,p,q,hn',he,by rwa [(M.panel (hv _ hi)).aff.open_image]⟩
    · have h : s = {r} := by
        ext i
        rw [Finset.mem_singleton]
        exact ⟨fun hi => Classical.byContradiction fun h => hn ⟨i,Finset.mem_erase.mpr ⟨h,hi⟩⟩,
          fun e => e.symm ▸ hr⟩
      rw [h] at hx
      exact Or.inl ⟨r,M.tree.root_valid,by simpa [region] using hx⟩

theorem interior_iff : x ∈ interior (region V F {i | valid i}) ↔ regular valid V R F x := by
  refine ⟨fun hx => ?_,M.regular_inside⟩
  have hs : hereditary R {i | valid i} := fun _ _ _ h => (M.tree.endpoints h).1
  have hm := M.tree.finite
  have h₀ : (hm.toFinset : Set I) = {i | valid i} := hm.coe_toFinset
  exact M.inside_part hm.toFinset (by rwa [h₀]) (fun _ h => hm.mem_toFinset.mp h)
    (hm.mem_toFinset.mpr M.tree.root_valid) (by rwa [h₀])

/-- Paths can cross each retained hinge through its open segment. -/
theorem interior_pathConnected : IsPathConnected (interior (region V F {i | valid i})) := by
  let U := interior (region V F {i | valid i})
  obtain ⟨o,ho⟩ := (M.body M.tree.root_valid).inside
  have join {i : I} (hi : valid i) {x y : Point}
      (hx : x ∈ interior (placed V F i)) (hy : y ∈ placed V F i) (hyU : y ∈ U) :
      JoinedIn U x y := by
    have seg : segment ℝ x y ⊆ U := by
      rw [← insert_endpoints_openSegment]
      exact insert_subset_iff.mpr ⟨interior_mono (part hi) hx,
        insert_subset_iff.mpr ⟨hyU,((M.body hi).convex.openSegment_interior_self_subset_interior
          hx hy).trans (interior_mono (part hi))⟩⟩
    have hl := left_mem_segment ℝ x y
    have hr := right_mem_segment ℝ x y
    exact (((convex_segment x y).isPathConnected ⟨x,hl⟩).joinedIn x hl y hr).mono seg
  have reach (i : I) (hi : valid i) :
      ∀ x ∈ interior (placed V F i), JoinedIn U o x := by
    have path := M.tree.reaches hi
    clear hi
    induction path with
    | refl =>
      intro x hx
      exact join M.tree.root_valid ho (interior_subset hx) (interior_mono (part M.tree.root_valid) hx)
    | @tail j i _ edge ih =>
      intro x hx
      obtain ⟨hj,hi⟩ := M.tree.endpoints edge
      obtain ⟨a,b,hn,he⟩ := M.tree.hinge_segment M.embedded edge
      let z := midpoint ℝ a b
      have hz : z ∈ openSegment ℝ a b := midpoint_mem_openSegment a b
      have hzU : z ∈ U := interior_mono (union_subset (part hj) (part hi))
        (inside_hinge (M.body hj) (M.body hi) hn he hz)
      have hzPieces : z ∈ placed V F j ∩ placed V F i :=
        he.symm ▸ openSegment_subset_segment ℝ a b hz
      obtain ⟨y,hy⟩ := (M.body hj).inside
      exact (ih y hy).trans ((join hj hy hzPieces.1 hzU).trans (join hi hx hzPieces.2 hzU).symm)
  refine ⟨o,interior_mono (part M.tree.root_valid) ho,?_⟩
  intro x hx
  rcases M.interior_iff.mp hx with ⟨i,hi,hx⟩ | ⟨j,i,edge,p,q,hn,he,hx'⟩
  · exact reach i hi x hx
  · have hi := (M.tree.endpoints edge).2
    obtain ⟨y,hy⟩ := (M.body hi).inside
    have hinge : openSegment ℝ p q ⊆ V i := by
      apply (openSegment_subset_segment ℝ p q).trans
      rw [← he]
      exact inter_subset_left
    have hxPiece : x ∈ placed V F i := image_mono hinge hx'
    exact (reach i hi y hy).trans (join hi hy hxPiece hx)

end Layout

end Prismatoid.Solid

