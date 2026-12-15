import PrismatoidGraphFaces

/-!
Use the supporting sections themselves as the graph vertices.
Distances and the two-dimensional interiors are Euclidean.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid Geometry

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r l i j : I} {K : Set Space}
  (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)

def originalHinges : SimpleGraph (Spec.Faces (restore g '' K)) :=
  SimpleGraph.comap (M.index g) M.tree.graph

theorem hinge_iff {i j : Spec.Faces (restore g '' K)} :
    (M.originalHinges g).Adj i j ↔
      R (M.index g i).val (M.index g j).val ∨ R (M.index g j).val (M.index g i).val := Iff.rfl

def originalPlace (i : Spec.Faces (restore g '' K)) (x : Spec.Space) : Spec.Plane :=
  xy (F (M.index g i).val ((restore g).symm x))

theorem present {i : Spec.Faces (restore g '' K)} {x : Spec.Space} (h : x ∈ i.val) :
    (restore g).symm x ∈ V (M.index g i).val := by
  rw [← M.index_set g i] at h
  obtain ⟨x,hx,rfl⟩ := h
  rwa [(restore g).symm_apply_apply]

theorem present_image (i : Spec.Faces (restore g '' K)) :
    M.originalPlace g i '' i.val = piece V F (M.index g i).val := by
  rw [← M.index_set g i,image_image,piece,placed,image_image]
  apply image_congr
  intro p _
  simp only [originalPlace,Homeomorph.symm_apply_apply]

theorem pivot_dim (i j : Spec.Faces (restore g '' K)) :
    (affineSpan ℝ (i.val ∩ j.val)).finDim = 1 ↔
      EdgeSegment (V (M.index g i).val ∩ V (M.index g j).val) := by
  rw [← M.corner_dim g (M.index g i).property (M.index g j).property,
    M.index_set g i,M.index_set g j]

def graphNet : Spec.EdgeUnfolding (restore g '' K) where
  place := M.originalPlace g
  hinges := M.originalHinges g
  tree := (SimpleGraph.Iso.comap (M.index g) M.tree.graph).isTree_iff.mpr M.tree.is_tree
  original_edges i j h := by
    apply (M.pivot_dim g i j).mpr
    rcases (M.hinge_iff g).mp h with h | h
    · rw [inter_comm]
      exact (M.embedded.uncut h).1
    · exact (M.embedded.uncut h).1
  rigid i p hp q hq := by
    have h := (M.embedded.rigid (M.index g i).property).2 _ (M.present g hp) _ (M.present g hq)
    have hd (x y : Space) : dist (restore g x) (restore g y) = dist (xyz x) (xyz y) :=
      g.dist_map _ _
    have eq : dist p q = dist (xyz ((restore g).symm p)) (xyz ((restore g).symm q)) := by
      rw [← hd,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    rw [eq,dist_eq_norm,dist_eq_norm,originalPlace,originalPlace]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [xy_sub,xyz_sub,xy_sq,xyz_sq,h]
  joined i j h x hx := by
    have hp := M.present g hx.1
    have hq := M.present g hx.2
    apply congrArg xy
    rcases (M.hinge_iff g).mp h with h | h
    · exact ((M.embedded.uncut h).2 ⟨hq,hp⟩).symm
    · exact (M.embedded.uncut h).2 ⟨hp,hq⟩
  nonoverlap i j h := by
    rw [M.present_image g,M.present_image g]
    exact M.piece_separate (M.index g i).property (M.index g j).property
      (fun e => h ((M.index g).injective (Subtype.ext e)))

end Prismatoid.Solid.Layout

