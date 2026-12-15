import PrismatoidGraphNet

/-!
The ordinary graph unfolding has the prescribed petal hinges.
Its own planar union folds continuously onto the boundary.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid Geometry

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r l i j : I} {K : Set Space}
  (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)

theorem joined_vertices (i j : Subtype valid) :
    (M.graphNet g).hinges.Adj ((M.index g).symm i) ((M.index g).symm j) ↔
      R i.val j.val ∨ R j.val i.val := by
  change (M.originalHinges g).Adj _ _ ↔ _
  rw [M.hinge_iff g,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem choice (ht : CapTree valid R r l)
    (hb : ∀ ⦃i⦄, valid i → (R r i ↔ EdgeSegment (V i ∩ V r))) :
    (M.graphNet g).PetalChoice (restore g '' V r) (restore g '' V l) := by
  let b : Subtype valid := ⟨r,M.tree.root_valid⟩
  let a : Subtype valid := ⟨l,ht.lid_valid⟩
  obtain ⟨i,hi,hpath⟩ := ht.short
  let s : Subtype valid := ⟨i,(M.tree.endpoints hi).1⟩
  have link := (M.joined_vertices g s a).mpr (Or.inl hi)
  refine ⟨(M.index g).symm b,(M.index g).symm a,rfl,rfl,?_,⟨_,link,?_⟩,_,link,?_⟩
  · intro j
    obtain ⟨j,rfl⟩ := (M.index g).symm.surjective j
    rw [M.joined_vertices,M.index_inv,M.corner_dim g (M.tree.root_valid) j.property,inter_comm]
    change (R r j.val ∨ R j.val r) ↔ _
    rw [or_iff_left (M.tree.root_free _),hb j.property]
  · intro j hj
    obtain ⟨j,rfl⟩ := (M.index g).symm.surjective j
    exact congrArg (M.index g).symm
      (Subtype.ext (ht.one_hinge.unique ((M.joined_vertices g j a).mp hj) (Or.inl hi)))
  · rcases hpath with e | ⟨j,e,f⟩
    · exact Or.inl ((M.joined_vertices g b s).mpr (Or.inl e))
    · let t : Subtype valid := ⟨j,(M.tree.endpoints e).2⟩
      exact Or.inr ⟨_,(M.joined_vertices g b t).mpr (Or.inl e),
        (M.joined_vertices g t s).mpr (Or.inl f)⟩

theorem refold_motion :
    Spec.IsNetOf (frontier (restore g '' K)) (paper valid V F) (g ∘ M.refold) := by
  obtain ⟨d,hc,hr,hi,⟨n,P,hP,hs,hu,G,hG⟩,hf⟩ := M.is_net
  refine ⟨d,g.continuous.comp hc,?_,fun x hx y hy e => hi hx hy (g.injective e),
    ⟨n,P,hP,hs,hu,fun i => g.toAffineIsometry.comp (G i),?_⟩,hf⟩
  · rw [range_comp,hr,restore_image]
    exact g.toHomeomorph.image_frontier _
  · intro i x
    obtain ⟨h,e⟩ := hG i x
    exact ⟨h,congrArg g e⟩

/-- Moving the solid by g preserves the correspondence between the
polygons in the net and the facets of the solid. -/
theorem whole_motion :
    Spec.WholeFacets (restore g '' K) (paper valid V F) (g ∘ M.refold) := by
  obtain ⟨n,P,G,hP,hs,hu,hG,faces,all⟩ := M.whole
  have moved (i : Fin n) : (g ∘ G i) '' P i = g '' (G i '' P i) :=
    (image_image g (G i) (P i)).symm
  rw [restore_image]
  refine ⟨n,P,fun i => g.toAffineIsometry.comp (G i),hP,hs,hu,?_,?_,?_⟩
  · intro i x
    obtain ⟨h,e⟩ := hG i x
    exact ⟨h,congrArg g e⟩
  · intro i
    change Spec.Facet _ ((g ∘ G i) '' P i)
    rw [moved]
    exact shift_facet g (faces i)
  · intro S hS
    obtain ⟨S,rfl⟩ : ∃ T, g '' T = S := ⟨_,g.toHomeomorph.image_preimage S⟩
    change ∃! i, (g ∘ G i) '' P i = g '' S
    simp only [moved, image_eq_image g.injective]
    exact all S ((shift_facet_iff g).mp hS)

theorem folds : (M.graphNet g).Folds := by
  refine ⟨paper valid V F,g ∘ M.refold,M.refold_motion g,M.whole_motion g,?_,?_⟩
  · change paper valid V F = ⋃ i, M.originalPlace g i '' i.val
    simp only [M.present_image]
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨j,e⟩ := (M.index g).surjective ⟨i,hi⟩
      refine mem_iUnion.mpr ⟨j,?_⟩
      rw [e]
      exact mem_image_of_mem xy hz
    · intro h
      obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp h
      exact mem_image_of_mem _ (part (M.index g i).property hz)
  · intro i x hx
    let j := M.index g i
    let p := (restore g).symm x
    have hp : p ∈ V j.val := M.present g hx
    let z : ↥(net valid V F) := ⟨F j.val p,part j.property (mem_image_of_mem _ hp)⟩
    refine ⟨(xy.image _ z).property,?_⟩
    change g (M.refold (xy.image _ z)) = x
    rw [M.refold_xy]
    have e : M.fold z = p := M.fold_on j.property hp _
    rw [e]
    exact (restore g).apply_symm_apply x

end Prismatoid.Solid.Layout

