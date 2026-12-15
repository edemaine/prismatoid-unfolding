import PrismatoidSupporting
import PrismatoidWhole
import PrismatoidGraphTree

/-!
The labels in the construction correspond one-to-one to the
actual two-dimensional supporting sections of the solid.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid Geometry

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r l i j : I} {K : Set Space}
  (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)

/-- Convert from the product space used in the construction and
return to the original position of the polyhedron. -/
def restore : Space ≃ₜ Spec.Space := xyz.trans g.toHomeomorph

theorem restore_image (S : Set Space) : restore g '' S = g '' (xyz '' S) := by
  rw [image_image]
  rfl

theorem restore_facet (S : Set Space) :
    Spec.Facet (restore g '' K) (restore g '' S) ↔ Facet K S := by
  rw [restore_image,restore_image,shift_facet_iff,facet_iff]

theorem restore_segment (p q : Space) :
    restore g '' segment ℝ p q = segment ℝ (restore g p) (restore g q) := by
  rw [restore_image,xyz_segment,shift_segment]
  rfl

theorem restore_dim {S : Set Space} (he : EdgeSegment S) :
    affineDimension (restore g '' S) = 1 := by
  obtain ⟨p,q,hn,rfl⟩ := he
  rw [restore_segment]
  exact dimension_segment (fun e => hn ((restore g).injective e))

include M

theorem corner_dim (hi : valid i) (hj : valid j) :
    (affineSpan ℝ (restore g '' V i ∩ restore g '' V j)).finDim = 1 ↔
      EdgeSegment (V i ∩ V j) := by
  rw [finDim_eq_one,← image_inter (restore g).injective]
  refine ⟨fun hd => ?_,restore_dim g⟩
  have hl : ¬(V i ∩ V j).Subsingleton := by
    intro h
    rw [dimension_small (h.image _)] at hd
    contradiction
  by_cases e : i = j
  · subst j
    have hh := dimension_plane (M.piece_polygon hi).2.1 (M.panel hi).intoSpace
    rw [M.every_piece] at hh
    rw [inter_self,restore_image,dimension_motion,hh] at hd
    contradiction
  obtain ⟨p,q,he⟩ := M.segment_of_meet hi hj e (by
    by_contra h
    exact hl (fun _ hp => (h ⟨_,hp⟩).elim))
  refine ⟨p,q,?_,he⟩
  rintro rfl
  rw [segment_same] at he
  exact hl (he.symm ▸ subsingleton_singleton)

theorem original_face (hi : valid i) :
    Spec.SupportingFace (restore g '' K) (restore g '' V i) := by
  apply to_support ((restore_facet g _).mpr (M.faces.facets hi))
  rw [restore_image,dimension_motion,← M.every_piece hi]
  exact dimension_plane (M.piece_polygon hi).2.1 _


def faceMap (i : Subtype valid) : Spec.Faces (restore g '' K) :=
  ⟨restore g '' V i.val,M.original_face g i.property⟩

theorem faceMap_bijective : Function.Bijective (M.faceMap g) := by
  constructor
  · intro i j he
    have e : restore g '' V i.val = restore g '' V j.val := congrArg Subtype.val he
    exact Subtype.ext (not_not.mp fun h => M.ne i.property j.property h
      ((image_eq_image (restore g).injective).mp e))
  · rintro ⟨S,hS⟩
    have h := of_support hS (by rw [← (restore g).image_interior]; exact M.inside.image _)
    obtain ⟨S,rfl⟩ : ∃ T, restore g '' T = S := ⟨_,(restore g).image_preimage S⟩
    obtain ⟨i,⟨hi,he⟩,_⟩ := M.faces.covers S ((restore_facet g _).mp h)
    exact ⟨⟨i,hi⟩,Subtype.ext (congrArg (Set.image (restore g)) he)⟩

def index : Spec.Faces (restore g '' K) ≃ Subtype valid :=
  (Equiv.ofBijective (M.faceMap g) (M.faceMap_bijective g)).symm

theorem index_set (S : Spec.Faces (restore g '' K)) :
    restore g '' V (M.index g S).val = S.val :=
  congrArg Subtype.val ((M.index g).symm_apply_apply S)

theorem index_inv (i : Subtype valid) :
    ((M.index g).symm i).val = restore g '' V i.val := rfl

end Prismatoid.Solid.Layout

