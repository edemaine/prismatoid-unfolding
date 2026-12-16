import PrismatoidScale

/-!
Represent all face placements, the net and its folding in the
ordinary Euclidean spaces of the independent statement.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Euclid

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

theorem numbering {J : Type*} {S : Set J} (h : S.Finite) :
    ∃ n : ℕ, Nonempty (Fin n ≃ ↥S) := by
  let : Fintype S := h.fintype
  exact ⟨_,⟨(Fintype.equivFin S).symm⟩⟩

namespace Panel

variable {W : Set Space} {f : Space → Point} (P : Panel K W f)

def intoSpace : Spec.Plane →ᵃⁱ[ℝ] Spec.Space where
  toAffineMap := (xyz_aff.comp (P.back_aff.comp plane_aff)).map
  norm_map := by
    intro v
    change ‖xyz (P.back (xy.symm v))-xyz (P.back (xy.symm 0))‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [xyz_sub,xyz_sq,P.congruent,← xy_sq,← xy_sub,xy.apply_symm_apply,xy.apply_symm_apply,sub_zero]

theorem into_image : P.intoSpace '' (xy '' (f '' W)) = xyz '' W := by
  rw [image_image,image_image]
  apply Set.image_congr
  intro p hp
  change xyz (P.back (xy.symm (xy (f p)))) = xyz p
  rw [xy.symm_apply_apply,P.back_on hp]

end Panel

namespace Layout

def piece (V : I → Set Space) (F : I → Space → Point) (i : I) : Set Spec.Plane :=
  xy '' placed V F i

abbrev paper (valid : I → Prop) (V : I → Set Space) (F : I → Space → Point) : Set Spec.Plane :=
  xy '' net valid V F

def refold : ↥(paper valid V F) → Spec.Space :=
  xyz ∘ M.fold ∘ (xy.image (net valid V F)).symm

theorem refold_xy (x : ↥(net valid V F)) :
    M.refold ((xy.image (net valid V F)) x) = xyz (M.fold x) := by
  simp only [refold,Function.comp_apply,Homeomorph.symm_apply_apply]

theorem refold_cont : Continuous M.refold :=
  xyz.continuous.comp (M.continuous_fold.comp (xy.image _).symm.continuous)

theorem refold_range : Set.range M.refold = frontier (xyz '' K) := by
  unfold refold
  rw [Set.range_comp,Set.range_comp,(xy.image (net valid V F)).symm.surjective.range_eq,Set.image_univ,M.fold_range,
    xyz.image_frontier]

theorem refold_unique (u v : ↥(paper valid V F)) (hu : u.val ∈ interior (paper valid V F))
    (he : M.refold u = M.refold v) : u = v := by
  obtain ⟨u,rfl⟩ := (xy.image (net valid V F)).surjective u
  obtain ⟨v,rfl⟩ := (xy.image (net valid V F)).surjective v
  rw [M.refold_xy,M.refold_xy] at he
  have h : u.val ∈ interior (net valid V F) :=
    (mem_xy _ _).mp (show xy u.val ∈ xy '' interior (net valid V F) by
      rw [xy.image_interior]; exact hu)
  rw [M.single_copy h (xyz.injective he)]

theorem refold_piece (hi : valid i) (v : ↥(piece V F i)) :
    ∃ hv : v.val ∈ paper valid V F, M.refold ⟨v.val,hv⟩ = (M.panel hi).intoSpace v.val := by
  obtain ⟨_,x,hx,rfl⟩ := v
  let u : ↥(net valid V F) := ⟨x,part hi hx⟩
  refine ⟨mem_image_of_mem xy u.property,?_⟩
  change M.refold ((xy.image (net valid V F)) u) = xyz ((M.panel hi).back (xy.symm (xy x)))
  rw [M.refold_xy,xy.symm_apply_apply]
  exact congrArg xyz (M.fold_piece hi hx u.property)

include M

theorem piece_polygon (hi : valid i) : Spec.Polygon (piece V F i) := by
  have h := M.body hi
  obtain ⟨n,⟨e⟩⟩ := numbering M.tree.finite
  refine ⟨h.compact.image xy.continuous,?_,n,fun j =>
    ((M.panel (e j).property).side.aff.comp ((M.panel hi).back_aff.comp plane_aff)).map,?_⟩
  · rw [piece,← xy.image_interior]
    exact h.inside.image _
  · ext x
    obtain ⟨x,rfl⟩ := xy.surjective x
    rw [piece,mem_xy,M.halfplanes hi]
    constructor
    · intro h j
      exact h (e j)
    · intro h j
      obtain ⟨j,rfl⟩ := e.surjective j
      exact h j

theorem piece_separate (hi : valid i) (hj : valid j) (hn : i ≠ j) :
    Disjoint (interior (piece V F i)) (interior (piece V F j)) := by
  rw [piece,piece,← xy.image_interior,← xy.image_interior]
  exact Set.disjoint_image_of_injective xy.injective ((M.no_overlap hi hj hn).mono_right interior_subset)

theorem paper_disk : Nonempty (↥(paper valid V F) ≃ₜ Metric.closedBall (0 : Spec.Plane) 1) :=
  is_disk (M.tree.disk M.embedded M.faces M.compact M.convex)

theorem paper_connected : IsPathConnected (interior (paper valid V F)) := by
  rw [paper,← xy.image_interior]
  exact M.interior_pathConnected.image xy.continuous

end Layout

end Prismatoid.Solid

