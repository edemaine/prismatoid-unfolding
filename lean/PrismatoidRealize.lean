import PrismatoidWhole

/-!
Conclude all the Euclidean assertions about the individual
uncut cap edges, the cut set and the net.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

theorem boundary_xy (x : ↥(net valid V F)) :
    ((xy.image (net valid V F)) x).val ∈ frontier (paper valid V F) ↔
      x.val ∈ frontier (net valid V F) := by
  rw [paper,← xy.image_frontier]
  exact mem_xy _ _

theorem refold_boundary :
    M.refold '' {x | x.val ∈ frontier (paper valid V F)} =
      ⋃₀ ((fun E => xyz '' E) '' cutSet valid V R) := by
  rw [← image_sUnion,← M.cuts_boundary]
  ext p
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,rfl⟩ := (xy.image (net valid V F)).surjective u
    exact ⟨_,⟨x,(boundary_xy x).mp hu,rfl⟩,(M.refold_xy x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,(boundary_xy x).mpr hx,M.refold_xy x⟩

theorem refold_split {E : Set Space} (h : E ∈ cutSet valid V R) :
    ∃ p q : Spec.Space, p ≠ q ∧ xyz '' E = segment ℝ p q ∧
      ∀ z ∈ openSegment ℝ p q, ∃ x y : ↥(paper valid V F), x ≠ y ∧
        x.val ∈ frontier (paper valid V F) ∧ y.val ∈ frontier (paper valid V F) ∧
        M.refold x = z ∧ M.refold y = z := by
  obtain ⟨p,q,hn,he,hs⟩ := M.two_copies h
  refine ⟨xyz p,xyz q,fun e => hn (xyz.injective e),by rw [he,xyz_segment],?_⟩
  rw [← xyz_open]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,y,hn,hx,hy,he,hf⟩ := hs z hz
  exact ⟨(xy.image _) x,(xy.image _) y,fun e => hn ((xy.image _).injective e),
    (boundary_xy x).mpr hx,(boundary_xy y).mpr hy,
    (M.refold_xy x).trans (congrArg xyz he),(M.refold_xy y).trans (congrArg xyz hf)⟩

theorem to_spec {l : I} (ht : CapTree valid R r l)
    (hb : ∀ ⦃i⦄, valid i → (R r i ↔ EdgeSegment (V i ∩ V r))) :
    Spec.Petal (xyz '' K) (xyz '' V r) (xyz '' V l)
      ((fun E => xyz '' E) '' cutSet valid V R) (paper valid V F) M.refold := by
  refine ⟨M.is_net,M.paper_connected,M.refold_unique,M.whole,?_,M.refold_boundary,?_,?_,?_⟩
  · rintro _ ⟨S,hs,rfl⟩
    exact edge_iff.mpr (M.cut_edge hs)
  · rintro _ ⟨S,hs,rfl⟩
    exact M.refold_split hs
  · rintro _ ⟨S,hs,rfl⟩ h
    exact M.base_whole hb hs ((image_subset_image_iff xyz.injective).mp h)
  · obtain ⟨E,⟨he,hs,hc⟩,hu⟩ := M.lid_one ht
    refine ⟨xyz '' E,⟨edge_iff.mpr he,image_mono hs,mt (set_member _ _).mp hc⟩,?_⟩
    rintro T ⟨h₁,h₂,h₃⟩
    obtain ⟨T,rfl⟩ := xyz_all T
    exact congrArg (Set.image xyz) (hu T ⟨edge_iff.mp h₁,
      (image_subset_image_iff xyz.injective).mp h₂,mt (set_member _ _).mpr h₃⟩)

end Prismatoid.Solid.Layout

