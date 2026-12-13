import PrismatoidGraphExact
import PrismatoidFrame
import PrismatoidAbstract

/-!
Edge unfolding in arbitrary parallel planes, with the actual two-dimensional
supporting sections as the vertices of the dual tree.
-/

noncomputable section

namespace Prismatoid

open Set Solid Euclid

/-- A prismatoid in any spatial orientation has an edge unfolding.
All hinges on the first polygon are retained, the second has just one,
and the very same planar layout is a disk folding onto the boundary.
Contacts are exactly the required hinge identifications.
Applying this to hp.swap prescribes the opposite base. -/
theorem parallel_planes {K B A : Set Spec.Space} (hp : Spec.IsPrismatoid K B A) :
    ∃ D : Spec.EdgeUnfolding K, D.PetalChoice B A ∧ D.Folds ∧ D.NoExtraContacts := by
  obtain ⟨g,b,a,h,hb,ha,hh,rfl,rfl,rfl⟩ := Geometry.frame hp
  obtain ⟨s,hs,hs'⟩ := points_of_euclidean b hb
  obtain ⟨t,ht,ht'⟩ := points_of_euclidean a ha
  have hB := Footprint.of_interior s hs'
  have hA := Footprint.of_interior t ht'
  obtain ⟨valid,V,R,tree,hnet⟩ := edge_unfolding s t hs' ht'
  obtain ⟨F,hn⟩ := hnet h hh
  have he := hull_points (convexHull_nonempty_iff.mp hB.nonempty)
    (convexHull_nonempty_iff.mp hA.nonempty) h
  rw [← he] at hn
  let P : PetalSurface FaceId := ⟨_,_,_,hB,hA,hh,_,_,_,_,_,_,hn⟩
  have e : ∃ D : Spec.EdgeUnfolding (Layout.restore g '' P.K),
      D.PetalChoice (Layout.restore g '' (P.V P.r)) (Layout.restore g '' (P.V P.l)) ∧ D.Folds ∧ D.NoExtraContacts :=
    ⟨P.layout.graphNet g,P.layout.choice g tree hn.base_hinges,P.layout.folds g,P.layout.exact_contacts g⟩
  dsimp only [P,PetalSurface.K] at e
  rw [hn.lower,hn.upper,Layout.restore_image,Layout.restore_image,Layout.restore_image,
    xyz_layer,xyz_layer,xy_aff.convex_hull,xy_aff.convex_hull,hs,ht] at e
  have hk : xyz '' hull (convexHull ℝ (s : Set Point)) (convexHull ℝ (t : Set Point)) h =
      Spec.prism b a h := by
    rw [he,xyz_aff.convex_hull,image_union,xyz_layer,xyz_layer,hs,ht]
    rfl
  rw [hk] at e
  exact e

end Prismatoid

