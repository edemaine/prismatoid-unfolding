import PrismatoidBody

/-!
The planar image of a new leaf meets any earlier parent-closed
collection only on the hinge to its parent. A contact may have
arrived through a path of several hinges at a common vertex.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Disks

variable {I : Type*} {i j k r : I} {valid : I → Prop} {R : I → I → Prop}
  {V : I → Set Space} {F : I → Space → Point} {p : Space} {s : Set I}

def stepAt (V : I → Set Space) (R : I → I → Prop) (p : Space) (i j : I) :=
  R j i ∧ p ∈ V i ∩ V j

def hereditary (R : I → I → Prop) (s : Set I) := ∀ ⦃i j⦄, i ∈ s → R j i → j ∈ s

def placed (V : I → Set Space) (F : I → Space → Point) (i : I) := F i '' V i
def region (V : I → Set Space) (F : I → Space → Point) (s : Set I) := ⋃ i ∈ s, placed V F i

theorem Tree.same_parent (ht : Tree valid R r) (h₁ : R j i) (h₂ : R k i) : j = k := by
  have hn : i ≠ r := by intro e; subst i; exact ht.root_free _ h₁
  exact (ht.unique_parent (ht.endpoints h₁).2 hn).unique h₁ h₂

theorem Tree.common (ht : Tree valid R r) (h : Linked V R p i j) :
    Relation.Join (Relation.ReflTransGen (stepAt V R p)) i j := by
  have he : Equivalence (Relation.Join (Relation.ReflTransGen (stepAt V R p))) := by
    apply Relation.equivalence_join_reflTransGen
    intro a b c h₁ h₂
    have hb := ht.same_parent h₁.1 h₂.1
    subst c
    exact ⟨b,.refl,.refl⟩
  induction h with
  | rel a b e => exact ⟨b,.single e,.refl⟩
  | refl a => exact he.refl a
  | symm _ _ _ h => exact he.symm h
  | trans _ _ _ _ _ h k => exact he.trans h k

theorem hereditary.ascend (hs : hereditary R s)
    (h : Relation.ReflTransGen (stepAt V R p) i j) (hi : i ∈ s) : j ∈ s := by
  induction h with
  | refl => exact hi
  | tail _ e ih => exact hs ih e.1

theorem Tree.leave (ht : Tree valid R r) (hs : hereditary R s) (hi : i ∉ s)
    (hj : j ∈ s) (hk : R k i) (h : Linked V R p i j) : p ∈ V i ∩ V k := by
  obtain ⟨a,h₁,h₂⟩ := ht.common h
  have ha := hs.ascend h₂ hj
  rcases h₁.cases_head with e | ⟨b,hb,_⟩
  · exact (hi (e.symm ▸ ha)).elim
  rw [← ht.same_parent hb.1 hk]
  exact hb.2

theorem hinge_image (he : Embedded valid V R F) (h : R j i) (hi : valid i) (hj : valid j) :
    placed V F i ∩ placed V F j = F i '' (V i ∩ V j) := by
  obtain ⟨_,ha⟩ := he.uncut h
  ext z
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,⟨q,hq,hq'⟩⟩
    have e := ((he.exact_contact hi hj hp hq).mp hq'.symm).1
    subst q
    exact ⟨_,⟨hp,hq⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨_,hp.1,rfl⟩,⟨_,hp.2,(ha hp).symm⟩⟩

theorem Tree.hinge_segment (ht : Tree valid R r) (he : Embedded valid V R F) (h : R j i) :
    ∃ a b : Point, a ≠ b ∧ placed V F j ∩ placed V F i = segment ℝ a b := by
  obtain ⟨hj,hi⟩ := ht.endpoints h
  obtain ⟨hf,hr⟩ := he.rigid hi
  obtain ⟨p,q,hn,hs⟩ := (he.uncut h).1
  have hp : p ∈ V i ∩ V j := hs.symm ▸ left_mem_segment ℝ _ _
  have hq : q ∈ V i ∩ V j := hs.symm ▸ right_mem_segment ℝ _ _
  refine ⟨F i p,F i q,fun e => hn (hr.inj hp.1 hq.1 e),?_⟩
  rw [inter_comm,hinge_image he h hi hj,hs,hf.segment]

theorem Tree.leaf_contact (ht : Tree valid R r) (he : Embedded valid V R F)
    (hs : hereditary R s) (hv : ∀ j ∈ s, valid j) (hi : i ∉ s) (hk : R k i) :
    placed V F i ∩ region V F s ⊆ placed V F k := by
  rintro _ ⟨⟨p,hp,rfl⟩,h⟩
  obtain ⟨j,hj,⟨q,hq,hq'⟩⟩ := mem_iUnion₂.mp h
  have hl := ((he.exact_contact (ht.endpoints hk).2 (hv _ hj) hp hq).mp hq'.symm).2
  have h₁ := ht.leave hs hi hj hk hl
  exact ⟨_,h₁.2,((he.uncut hk).2 h₁).symm⟩

end Prismatoid.Solid

