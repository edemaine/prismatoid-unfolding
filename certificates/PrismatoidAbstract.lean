import PrismatoidCaterpillar

/-!
The prismatoid theorem in the independent Euclidean formulation
from PrismatoidSpec. The set C consists of actual edges at height 1,
specified as closed subsets of Euclidean three-space.
-/

noncomputable section

namespace Prismatoid

open Set Solid Euclid

theorem points_of_euclidean (b : Finset Spec.Plane)
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty) :
    ∃ s : Finset Point, xy '' (s : Set Point) = (b : Set Spec.Plane) ∧
      (interior (convexHull ℝ (s : Set Point))).Nonempty := by
  have hf : (xy.symm '' (b : Set Spec.Plane)).Finite := (Finset.finite_toSet b).image _
  have he : xy '' (hf.toFinset : Set Point) = (b : Set Spec.Plane) := by
    rw [hf.coe_toFinset,image_image]
    simp
  refine ⟨hf.toFinset,he,?_⟩
  rw [← he,← xy_aff.convex_hull,← xy.image_interior] at hb
  exact image_nonempty.mp hb

/-- The same cut tree, a spanning caterpillar of physical edges,
gives a prescribed-base petal net at every positive height. -/
theorem caterpillar_unfolding (b a : Finset Spec.Plane)
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty) :
    Spec.UniformCaterpillar b a := by
  obtain ⟨s,hs,hs'⟩ := points_of_euclidean b hb
  obtain ⟨t,ht,ht'⟩ := points_of_euclidean a ha
  have hB := Footprint.of_interior s hs'
  have hA := Footprint.of_interior t ht'
  obtain ⟨valid,V,R,tree,hnet⟩ := edge_unfolding s t hs' ht'
  have hc : (cuts valid V R).Finite :=
    (tree.finite.prod tree.finite).subset (fun _ h => ⟨h.1.1,h.1.2.1⟩)
  have hC : (cutSet valid V R).Finite := hc.image _
  refine ⟨(fun E => xyz '' E) '' cutSet valid V R,hC.image _,fun h hh => ?_⟩
  obtain ⟨F,hn⟩ := hnet h hh
  have he := hull_points (convexHull_nonempty_iff.mp hB.nonempty)
    (convexHull_nonempty_iff.mp hA.nonempty) h
  rw [← he] at hn
  let P : PetalSurface FaceId := ⟨_,_,_,hB,hA,hh,_,_,_,_,_,_,hn⟩
  have e := And.intro P.caterpillar (P.layout.to_spec tree hn.base_hinges)
  dsimp only [P,PetalSurface.K,PetalSurface.C] at e
  rw [hn.lower,hn.upper,xyz_cuts hh,xyz_layer,xyz_layer,xy_aff.convex_hull,xy_aff.convex_hull,
    hs,ht] at e
  have hk : xyz '' hull (convexHull ℝ (s : Set Point)) (convexHull ℝ (t : Set Point)) h =
      Spec.prism b a h := by
    rw [he,xyz_aff.convex_hull,image_union,xyz_layer,xyz_layer,hs,ht]
    rfl
  rw [← hk]
  exact ⟨e.1,_,_,e.2⟩

/-- Every convex prismatoid has an edge unfolding. The lower cap is
prescribed, the other one retains exactly one hinge, and the same
physical cuts suffice simultaneously at every positive height. -/
theorem all_prismatoids (b a : Finset Spec.Plane)
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty) :
    Spec.UniformPetal b a :=
  (caterpillar_unfolding b a hb ha).petal

/-- The usual net conclusion for a specified height. -/
theorem prismatoid_net (b a : Finset Spec.Plane)
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty) (h : ℝ) (hh : 0 < h) :
    ∃ U : Set Spec.Plane, ∃ fold : U → Spec.Space,
      Spec.IsNetOf (frontier (Spec.prism b a h)) U fold :=
  (all_prismatoids b a hb ha).net hh

end Prismatoid

