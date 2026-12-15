import PrismatoidRidge

/-!
Main statement. The input consists of two finite sets of real
coordinate pairs with full-dimensional convex hulls. The lower
cap is the prescribed base. The set of labels used, the facets
at unit height and the entire hinge tree precede ∀ h > 0.
Only the planar placement is allowed to depend on the height.

Each facet is a proper exposed face not contained in a segment.
Each ridge is an entire nondegenerate exposed segment. The cut
surface is the quotient of separate closed face copies along just
the retained ridges. The placement identifies exactly the points
of that quotient and has image homeomorphic to a closed disk.
-/

noncomputable section

namespace Prismatoid

open Set Solid Disks

/-- A planar edge unfolding of all of ∂K, with the indicated
prescribed base and lid. R parent child means the hinge is kept. -/
structure IsPetal {I : Type*} (K B A : Set Space) (valid : I → Prop)
    (V : I → Set Space) (R : I → I → Prop) (base lid : I)
    (F : I → Space → Point) : Prop where
  tree : CapTree valid R base lid
  faces : Catalog K valid V
  boundary : (⋃ i ∈ {i | valid i}, V i) = frontier K
  lower : V base = B
  upper : V lid = A
  base_hinges : ∀ ⦃i⦄, valid i → (R base i ↔ EdgeSegment (V i ∩ V base))
  whole_edges : ∀ ⦃j i⦄, R j i → Ridge K (V i ∩ V j) ∧ EqOn (F i) (F j) (V i ∩ V j)
  isometries : ∀ ⦃i⦄, valid i → Aff (F i) ∧ Rigid (F i) (V i)
  contact : ∀ ⦃i j⦄, valid i → valid j → ∀ ⦃p q⦄, p ∈ V i → q ∈ V j →
    (F i p = F j q ↔ p = q ∧ Linked V R p i j)
  embedding : Unfolds valid V R F
  disk : Disk (region V F {i | valid i})
  surface_disk : Nonempty (Cut valid V R ≃ₜ roundDisk)

theorem Solid.PetalNet.realizes {I : Type*} {valid : I → Prop} {V : I → Set Space}
    {R : I → I → Prop} {F : I → Space → Point} {i j : I} {B A : Set Point} {h : ℝ}
    (hn : PetalNet B A h valid V R i j F) (ht : CapTree valid R i j)
    (hb : Footprint B) (ha : Footprint A) (hh : 0 < h) :
    IsPetal (hull B A h) (layer B 0) (layer A h) valid V R i j F := by
  have he := hn.embedded
  have hu := he.unfolds ht.toTree hn.catalog (hull_compact hb.compact ha.compact h)
  have hd := hn.disk ht hb ha
  refine ⟨ht,hn.catalog,hn.catalog.boundary hb ha hh,hn.lower,hn.upper,hn.kept,
    fun _ _ => he.ridge ht.toTree hn.catalog,he.rigid,he.exact_contact,hu,hd,?_⟩
  obtain ⟨e,_⟩ := hu
  obtain ⟨d⟩ := hd
  exact ⟨e.trans d⟩

/-- One edge unfolding for every positive height, for every
pair of convex polygons. The same physical hinges work at all
heights. In particular no restriction on their overlap is needed. -/
theorem edge_unfolding (b a : Finset Point)
    (hb : (interior (convexHull ℝ (b : Set Point))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Point))).Nonempty) :
    ∃ (valid : FaceId → Prop) (V : FaceId → Set Space) (R : FaceId → FaceId → Prop),
      CapTree valid R .base .lid ∧
      ∀ h : ℝ, 0 < h → ∃ F : FaceId → Space → Point,
        IsPetal (convexHull ℝ (layer (b : Set Point) 0 ∪ layer (a : Set Point) h))
          (layer (convexHull ℝ (b : Set Point)) 0) (layer (convexHull ℝ (a : Set Point)) h)
          valid (fun i => stretch h '' V i) R .base .lid F := by
  have hB := Footprint.of_interior b hb
  have hA := Footprint.of_interior a ha
  obtain ⟨valid,V,R,ht,hw⟩ := uniform_petal hB hA
  refine ⟨valid,V,R,ht,fun h hh => ?_⟩
  obtain ⟨F,hn⟩ := hw h hh
  rw [← hull_points (convexHull_nonempty_iff.mp hB.nonempty)
    (convexHull_nonempty_iff.mp hA.nonempty) h]
  exact ⟨F,hn.realizes ht hB hA hh⟩

end Prismatoid

