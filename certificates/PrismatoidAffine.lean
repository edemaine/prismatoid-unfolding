import PrismatoidTheorem

/-!
Conversions between the barycentric and bundled notions of affine
map. A nonempty open set determines an affine map.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

open scoped Topology

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
  {f : E → D}

theorem Aff.translate (hf : Aff f) (p q : E) : f (p+q) = f p + f q - f 0 := by
  have h := hf p q (1/2) (1/2) (by norm_num)
  rw [← smul_add] at h
  have ht := hf (p+q) 0 (1/2) (1/2) (by norm_num)
  rw [smul_zero,add_zero,h] at ht
  have he := congrArg (fun a => (2 : ℝ) • a) ht
  simp only [smul_add,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] at he
  exact eq_sub_of_add_eq he.symm

def Aff.map (hf : Aff f) : E →ᵃ[ℝ] D where
  toFun := f
  linear := {
    toFun := fun x => f x - f 0
    map_add' := fun x y => by rw [hf.translate]; abel
    map_smul' := by
      intro t x
      have h := hf x 0 t (1-t) (by ring)
      rw [smul_zero,add_zero] at h
      simp only [RingHom.id_apply,h,sub_smul,one_smul,smul_sub]
      abel }
  map_vadd' := by
    intro p v
    change f (v+p) = f v - f 0 + f p
    rw [hf.translate]
    abel

theorem Aff.step (hf : Aff f) (p q : E) (t : ℝ) :
    f (p+t • (q-p)) = f p+t • (f q-f p) := by
  have h := hf p q (1-t) t (sub_add_cancel ..)
  rw [sub_smul,one_smul,sub_smul,one_smul] at h
  simpa only [smul_sub,← add_sub_assoc,add_sub_right_comm p,add_sub_right_comm (f p)] using h

theorem Aff.bijective [FiniteDimensional ℝ E] {g : E → E} (hg : Aff g)
    (hs : Function.Surjective g) : Function.Bijective g :=
  ⟨hg.map.linear_injective_iff.mp
    (LinearMap.injective_iff_surjective.mpr (hg.map.linear_surjective_iff.mpr hs)),hs⟩

theorem Aff.small {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {o : X} (ho : o ∈ interior S) (x y : X) :
    ∃ t : ℝ, 0 < t ∧ o+t • (x-o) ∈ S ∧ o+t • (y-o) ∈ S := by
  have h (p : X) : {t : ℝ | o+t • (p-o) ∈ S} ∈ 𝓝 (0 : ℝ) := by
    have hc : Continuous fun t : ℝ => o+t • (p-o) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (by simpa using ho))
  obtain ⟨t,ht,h₁,h₂⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))
      (nhdsWithin_le_nhds (Filter.inter_mem (h x) (h y))))
  exact ⟨t,ht.1,h₁,h₂⟩

theorem Aff.unique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {F G : X → D} (hf : Aff F) (hg : Aff G) (hi : (interior S).Nonempty)
    (he : EqOn F G S) : F = G := by
  have h : hf.map = hg.map := AffineMap.ext_on
    (affineSpan_eq_top_of_nonempty_interior
      (hi.mono (interior_mono (subset_convexHull ℝ S)))) he
  exact congrArg (fun a : X →ᵃ[ℝ] D => ⇑a) h

end Prismatoid.Solid

