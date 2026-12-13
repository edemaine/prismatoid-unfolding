import PrismatoidGraphFolds

/-!
Identify all contacts using only the actual graph and its edge
incidences. No labels of the construction occur in the result.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j : I} {K : Set Space} {p : Space}
  (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)

/-- Send a chain of identified points through the bijection with
supporting sections. Every endpoint of a tree edge is a valid label. -/
theorem pass_chain (h : Linked V R p i j) (hi : valid i) (hj : valid j) :
    Relation.EqvGen (fun a b : Spec.Faces (restore g '' K) =>
      (M.graphNet g).hinges.Adj a b ∧ restore g p ∈ a.val ∩ b.val)
      ((M.index g).symm ⟨i,hi⟩) ((M.index g).symm ⟨j,hj⟩) := by
  classical
  let toFace (k : I) := (M.index g).symm (if hk : valid k then ⟨k,hk⟩ else ⟨r,M.tree.root_valid⟩)
  have tag (k : I) (hk : valid k) : toFace k = (M.index g).symm ⟨k,hk⟩ := by
    simp only [toFace,dite_eq_left hk]
  rw [← tag i hi,← tag j hj]
  clear hi hj
  induction h with
  | rel i j e =>
    obtain ⟨hj,hi⟩ := M.tree.endpoints e.1
    rw [tag i hi,tag j hj]
    refine .rel _ _ ⟨(M.joined_vertices g _ _).mpr (Or.inr e.1),?_⟩
    rw [M.index_inv,M.index_inv]
    exact ⟨mem_image_of_mem _ e.2.1,mem_image_of_mem _ e.2.2⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij

theorem exact_contacts : (M.graphNet g).NoExtraContacts := by
  intro u v x hx y hy
  constructor
  · intro he
    have e := (M.embedded.exact_contact (M.index g u).property (M.index g v).property
      (M.present g hx) (M.present g hy)).mp (xy.injective he)
    refine ⟨(restore g).symm.injective e.1,?_⟩
    have hl := M.pass_chain g e.2 (M.index g u).property (M.index g v).property
    rw [Subtype.coe_eta,Subtype.coe_eta,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
      Homeomorph.apply_symm_apply] at hl
    exact hl
  · rintro ⟨rfl,hl⟩
    clear hx hy
    induction hl with
    | rel _ _ h => exact (M.graphNet g).joined _ _ h.1 _ h.2
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij

end Prismatoid.Solid.Layout

