import PrismatoidSpine
import PrismatoidCutSpec

/-!
Transfer the description of the primal cuts directly to
Euclidean three-space.
-/

noncomputable section

namespace Prismatoid.PetalSurface

open Set Real Solid Petals Events Native Polygon Euclid

variable {I : Type*} (P : PetalSurface I)

theorem caterpillar :
    Spec.Caterpillar (xyz '' P.K) (xyz '' P.V P.r) (xyz '' P.V P.l)
      ((fun E => xyz '' E) '' P.C) := by
  have hb := xyz_aff.extreme_image ((P.net.faces.facets P.vr).convex P.layout.convex)
    xyz.injective.injOn
  have ha := xyz_aff.extreme_image ((P.net.faces.facets P.vl).convex P.layout.convex)
    xyz.injective.injOn
  constructor
  · apply Set.disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ h
    exact P.disjoint_caps hp ((mem_xyz _ _).mp h)
  · rw [hb,ha,xyz_aff.extreme_image P.layout.convex xyz.injective.injOn,
      P.vertices_eq,image_union]
  · obtain ⟨n,path,hp,hr,hs⟩ := P.spine
    obtain ⟨f,hf,hc⟩ := P.cut_decomposition
    rw [hb,ha]
    refine ⟨n,xyz ∘ path,xyz.injective.comp hp,by rw [range_comp,hr],
      xyz ∘ f ∘ xyz.symm,?_,?_⟩
    · rintro _ ⟨p,he,rfl⟩
      simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
      exact mem_image_of_mem _ (hf p he)
    · rw [hc,hs,image_union,← range_comp,image_image,image_image]
      simp only [Function.comp_def,xyz_segment,Homeomorph.symm_apply_apply]

end Prismatoid.PetalSurface

