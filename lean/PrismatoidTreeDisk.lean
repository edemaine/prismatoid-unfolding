import PrismatoidAncestry
import Mathlib.SetTheory.Ordinal.Rank

/-!
An embedded tree of compact convex faces is homeomorphic to a
closed disk. Remove a maximal nonroot face and apply the local
homeomorphism relative to the remaining collection.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Disks

variable {I : Type*} {i j k r : I} {valid : I → Prop} {R : I → I → Prop}
  {V : I → Set Space} {F : I → Space → Point} {s : Finset I} {K : Set Space}

theorem region_erase [DecidableEq I] (V : I → Set Space) (F : I → Space → Point) (hi : i ∈ s) :
    region V F s = placed V F i ∪ region V F (s.erase i) := by
  ext p
  constructor
  · intro hp
    obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp hp
    rcases eq_or_ne j i with e | e
    · exact Or.inl (e ▸ hp)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨e,hj⟩,hp⟩)
  · rintro (hp | hp)
    · exact mem_iUnion₂.mpr ⟨_,hi,hp⟩
    · obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion₂.mpr ⟨j,(Finset.mem_erase.mp hj).2,hp⟩

theorem Tree.deepest [DecidableEq I] (ht : Tree valid R r) (h : (s.erase r).Nonempty) :
    ∃ i ∈ s, i ≠ r ∧ ∀ j ∈ s, ¬R i j := by
  let rank (i : I) := (ht.wellFounded.apply i).rank
  obtain ⟨i,hi,hm⟩ := (s.erase r).exists_max_image rank h
  obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
  refine ⟨i,hi,hn,?_⟩
  intro j hj hr
  have hj' : j ≠ r := fun e => ht.root_free i (e ▸ hr)
  have he : rank i < rank j := (ht.wellFounded.apply j).rank_lt_of_rel hr
  exact he.not_ge (hm _ (Finset.mem_erase.mpr ⟨hj',hj⟩))

theorem Tree.disk_part (ht : Tree valid R r) (he : Embedded valid V R F)
    (hb : ∀ i, valid i → Body (placed V F i)) (s : Finset I)
    (hs : hereditary R s) (hv : ∀ i ∈ s, valid i) (hr : r ∈ s) :
    Disk (region V F s) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : (s.erase r).Nonempty
    · obtain ⟨i,hi,hi',hmax⟩ := ht.deepest hn
      obtain ⟨j,hj,_⟩ := ht.unique_parent (hv i hi) hi'
      have hs' : hereditary R (s.erase i : Finset I) := by
        intro k l hk h
        have hm := (Finset.mem_erase.mp hk).2
        exact Finset.mem_erase.mpr ⟨fun e => hmax _ hm (e ▸ h),hs hm h⟩
      have hv' (k) (hk : k ∈ s.erase i) : valid k := hv _ (Finset.mem_erase.mp hk).2
      have hr' := Finset.mem_erase.mpr ⟨hi'.symm,hr⟩
      have hd := ih _ (Finset.erase_ssubset hi) hs' hv' hr'
      have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨fun e => hmax i hi (e ▸ hj),hs hi hj⟩
      have hu : IsCompact (region V F (s.erase i)) :=
        (s.erase i).isCompact_biUnion (fun k hk => (hb k (hv' _ hk)).compact)
      have hin : placed V F j ⊆ region V F (s.erase i) :=
        fun _ hp => mem_iUnion₂.mpr ⟨j,hj',hp⟩
      obtain ⟨a,b,hne,hmeet⟩ := ht.hinge_segment he hj
      have hleaf := ht.leaf_contact he hs' hv' (Finset.notMem_erase i s) hj
      rw [region_erase V F hi]
      exact hd.pull (leaf (hb _ (hv' _ hj')) (hb _ (hv _ hi)) hu hin hne hmeet hleaf)
    · have h : s = {r} := by
        ext i
        rw [Finset.mem_singleton]
        exact ⟨fun hi => Classical.byContradiction fun h => hn ⟨i,Finset.mem_erase.mpr ⟨h,hi⟩⟩,
          fun e => e.symm ▸ hr⟩
      rw [h]
      simpa [region] using (hb _ ht.root_valid).disk

theorem Tree.disk (ht : Tree valid R r) (he : Embedded valid V R F)
    (hf : Catalog K valid V) (hc : IsCompact K) (hv : Convex ℝ K) :
    Disk (region V F {i | valid i}) := by
  classical
  have hb (i) (hi : valid i) : Body (placed V F i) :=
    (hf.facets hi).image_body hc hv (he.rigid hi).1 (he.rigid hi).2
  have hs : hereditary R {i | valid i} := fun _ _ _ h => (ht.endpoints h).1
  have hm := ht.finite
  have h₀ : (hm.toFinset : Set I) = {i | valid i} := hm.coe_toFinset
  rw [← h₀]
  exact ht.disk_part he hb hm.toFinset (h₀.symm ▸ hs)
    (fun _ hi => hm.mem_toFinset.mp hi) (hm.mem_toFinset.mpr ht.root_valid)

end Prismatoid.Solid

