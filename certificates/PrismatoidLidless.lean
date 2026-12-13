import PrismatoidCapTree

/-!
Remove the lid leaf and its hinge. All contacts of the remaining
faces are still explained by chains of retained edges.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

variable {c : Chart} {w : Plan c} {i j : FaceId} {p q : Space} {h : ℝ}

def sideLabel (c : Chart) (i : FaceId) : Prop := c.valid i ∧ i ≠ .lid

def sideParent (w : Plan c) (j i : FaceId) : Prop := w.parent j i ∧ i ≠ .lid

theorem parent_ne_top (h : w.parent j i) : j ≠ .lid := by
  obtain ⟨_,h⟩ := h
  exact h.not_lid

theorem side_reaches (h : Relation.ReflTransGen w.parent .base i) (hi : i ≠ .lid) :
    Relation.ReflTransGen w.sideParent .base i := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail (ih (parent_ne_top step)) ⟨step,hi⟩

theorem side_tree (w : Plan c) : Tree (sideLabel c) w.sideParent .base := by
  refine ⟨w.tree.finite.subset (fun _ hi => hi.1),⟨trivial,by intro e; cases e⟩,?_,
    fun j he => w.root_no_parent j he.1,?_,
    fun _ hi => side_reaches (w.reaches hi.1) hi.2,?_⟩
  · intro j i h
    have hv := w.tree.endpoints h.1
    exact ⟨⟨hv.1,parent_ne_top h.1⟩,hv.2,h.2⟩
  · intro i hi hn
    obtain ⟨j,hj,hu⟩ := w.unique_parent hi.1 hn
    exact ⟨j,⟨hj,hi.2⟩,fun _ he => hu _ he.1⟩
  · exact Subrelation.wf (fun he => he.1) w.wellFounded

/-- Contract the extra leaf onto its unique neighbor in every
identification chain. -/
def away (w : Plan c) (i : FaceId) :=
  match i with
  | .lid => w.socket
  | _ => i

theorem away_fixed (w : Plan c) (hi : i ≠ .lid) : w.away i = i := by
  cases i <;> first | rfl | contradiction

theorem side_connection (hl : Linked (c.source h) w.parent p i j) :
    Linked (c.source h) w.sideParent p (w.away i) (w.away j) := by
  induction hl with
  | rel i j e =>
    rw [w.away_fixed (parent_ne_top e.1)]
    by_cases hi : i = .lid
    · subst i
      have hj := w.one_cap_hinge.unique (Or.inl e.1)
        (Or.inl (show w.parent w.socket .lid from ⟨_,.cap⟩))
      rw [hj]
      exact .refl _
    rw [w.away_fixed hi]
    exact .rel i j ⟨⟨e.1,hi⟩,e.2⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij

theorem side_embedded (w : Plan c) (hh : 0 < h) :
    Embedded (sideLabel c) (c.source h) w.sideParent (w.placeMap h) := by
  have hu : ∀ ⦃j i⦄, w.sideParent j i → EdgeSegment (c.source h i ∩ c.source h j) ∧
      EqOn (w.placeMap h i) (w.placeMap h j) (c.source h i ∩ c.source h j) := by
    rintro j i ⟨⟨_,e⟩,hi⟩
    exact ⟨(e.incidence hh).1 (Or.inl hi),(e.incidence hh).2.1⟩
  refine ⟨fun i hi => ⟨(w.develops hh hi.1).1,(w.develops hh hi.1).2.1⟩,hu,?_⟩
  intro i j hi hj p q hp hq
  constructor
  · intro he
    obtain ⟨rfl,hl⟩ := exact_identification (w := w) hh hi.1 hj.1 hp hq he
    have e := side_connection hl
    rw [w.away_fixed hi.2,w.away_fixed hj.2] at e
    exact ⟨rfl,e⟩
  · rintro ⟨rfl,hl⟩
    exact linked_agree (V := c.source h) (F := w.placeMap h) (R := w.sideParent)
      (fun _ _ e => (hu e).2) hl

end Prismatoid.Plan

