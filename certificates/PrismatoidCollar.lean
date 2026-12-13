import PrismatoidTransverse

/-!
Attaching a convex leaf along a full segment preserves the disk
type. The surrounding disk need not be convex. We first shrink
the leaf to its part of a convex neighborhood, then shrink that
neighborhood to its part in the old parent.
-/

noncomputable section

namespace Prismatoid.Disks

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {S T U C : Set Point} {a b : Point}

theorem bridge (hs : Body S) (ht : Body T) (hne : a ≠ b) (he : S ∩ T = segment ℝ a b) :
    ∃ C, Body C ∧ Body (C ∩ S) ∧ Body (C ∩ T) ∧ S ∩ T ⊆ C ∧ C ⊆ S ∪ T := by
  obtain ⟨x,hx⟩ := Directions.same_projection a b
  obtain ⟨p,hp,q,hq,hp',hq',hu⟩ := transverse hs ht hne hx he.symm.subset
  let C := convexJoin ℝ (segment ℝ a b) (segment ℝ p q)
  have hc : Convex ℝ C := (convex_segment a b).convexJoin (convex_segment p q)
  have hk : IsCompact C := compact_join (compact_seg _ _) (compact_seg _ _)
  have ha := left_mem_segment ℝ a b
  have hb := right_mem_segment ℝ a b
  have h₁ : segment ℝ a b ⊆ C := subset_convexJoin_left ⟨_,left_mem_segment _ _ _⟩
  have h₂ : segment ℝ p q ⊆ C := subset_convexJoin_right ⟨_,ha⟩
  have hl : Body (C ∩ S) :=
    ⟨hc.inter hs.convex,hk.inter_right hs.closed,
      noncollinear (hc.inter hs.convex) ⟨h₁ ha,(he.symm.subset ha).1⟩
        ⟨h₁ hb,(he.symm.subset hb).1⟩ ⟨h₂ (left_mem_segment _ _ _),hp⟩ hne hx hp'⟩
  have hr : Body (C ∩ T) :=
    ⟨hc.inter ht.convex,hk.inter_right ht.closed,
      noncollinear (hc.inter ht.convex) ⟨h₁ ha,(he.symm.subset ha).2⟩
        ⟨h₁ hb,(he.symm.subset hb).2⟩ ⟨h₂ (right_mem_segment _ _ _),hq⟩ hne hx hq'⟩
  refine ⟨C,⟨hc,hk,hl.inside.mono (interior_mono inter_subset_left)⟩,
    hl,hr,he.subset.trans h₁,?_⟩
  intro z hz
  obtain ⟨d,hd,e,h₃,hz⟩ := mem_convexJoin.mp hz
  rcases hu h₃ with h | h
  · exact Or.inl (hs.convex.segment_subset (he.symm.subset hd).1 h hz)
  · exact Or.inr (ht.convex.segment_subset (he.symm.subset hd).2 h hz)

theorem shrink_crossing (hc : Body C) (hl : Body (C ∩ S)) (hu : IsCompact U)
    (hs : S ⊆ U) (h : C ⊆ S ∪ T) (ht : T ∩ U ⊆ S) :
    Nonempty ((((C ∩ T) ∪ U) : Set Point) ≃ₜ U) := by
  let R := U \ interior C
  have hr : IsCompact R := hu.inter_right isOpen_interior.isClosed_compl
  have hm : C ∩ U ⊆ S := by
    rintro x ⟨hx,hx'⟩
    exact (h hx).elim id (fun e => ht ⟨e,hx'⟩)
  have hp : C ∩ R ⊆ frontier C ∩ (C ∩ S) := by
    rintro x ⟨h₁,h₂,h₃⟩
    exact ⟨⟨subset_closure h₁,h₃⟩,h₁,hm ⟨h₁,h₂⟩⟩
  have he := paste hc hl inter_subset_left hr hp
  have he₁ : C ∪ R = (C ∩ T) ∪ U := by
    unfold R
    have hi : interior C ⊆ C := interior_subset
    grind
  have he₂ : (C ∩ S) ∪ R = U := by
    unfold R
    have hi : interior C ⊆ C := interior_subset
    grind
  rwa [he₁,he₂] at he

theorem leaf (hs : Body S) (ht : Body T) (hu : IsCompact U) (hsu : S ⊆ U)
    (hne : a ≠ b) (he : S ∩ T = segment ℝ a b) (hm : T ∩ U ⊆ S) :
    Nonempty ((T ∪ U : Set Point) ≃ₜ U) := by
  obtain ⟨C,hc,hl,hr,hi,h⟩ := bridge hs ht hne he
  have h₀ : T ∩ S ⊆ frontier T := thin_meet hs (by rw [inter_comm,he])
  have hp : T ∩ U ⊆ frontier T ∩ (C ∩ T) := by
    intro x hx
    exact ⟨h₀ ⟨hx.1,hm hx⟩,hi ⟨hm hx,hx.1⟩,hx.1⟩
  obtain ⟨e⟩ := paste ht hr inter_subset_right hu hp
  obtain ⟨f⟩ := shrink_crossing hc hl hu hsu h hm
  exact ⟨e.trans f⟩

end Prismatoid.Disks

