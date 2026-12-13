import PrismatoidSpec
import PrismatoidCutSet
import Mathlib.Tactic.FinCases

/-!
Coordinate changes from the real products used for calculations to
Mathlib's Euclidean spaces. The product topology is the right one,
and the Euclidean squared distances are exactly the sums used in the
development.
-/

noncomputable section

namespace Prismatoid.Euclid

open Set Solid

def read2 (v : Spec.Plane) : Point := (v 0,v 1)
def read3 (v : Spec.Space) : Space := ((v 0,v 1),v 2)

theorem read2_aff : Aff read2 := fun _ _ _ _ _ => rfl
theorem read3_aff : Aff read3 := fun _ _ _ _ _ => rfl

def write2 (p : Point) : Spec.Plane := !₂[p.1,p.2]
def write3 (p : Space) : Spec.Space := !₂[p.1.1,p.1.2,p.2]

theorem inverse2 : Function.LeftInverse write2 read2 := by
  intro v
  ext i
  fin_cases i <;> rfl

theorem inverse3 : Function.LeftInverse write3 read3 := by
  intro v
  ext i
  fin_cases i <;> rfl

def xy : Point ≃ₜ Spec.Plane where
  toFun := write2
  invFun := read2
  left_inv := fun _ => rfl
  right_inv := inverse2
  continuous_toFun := (read2_aff.inverse inverse2 (fun _ => rfl)).map.continuous_of_finiteDimensional
  continuous_invFun := read2_aff.map.continuous_of_finiteDimensional

def xyz : Space ≃ₜ Spec.Space where
  toFun := write3
  invFun := read3
  left_inv := fun _ => rfl
  right_inv := inverse3
  continuous_toFun := (read3_aff.inverse inverse3 (fun _ => rfl)).map.continuous_of_finiteDimensional
  continuous_invFun := read3_aff.map.continuous_of_finiteDimensional

theorem xy_aff : Aff xy := read2_aff.inverse inverse2 (fun _ => rfl)
theorem xyz_aff : Aff xyz := read3_aff.inverse inverse3 (fun _ => rfl)
theorem plane_aff : Aff xy.symm := read2_aff
theorem space_aff : Aff xyz.symm := read3_aff

theorem xy_sq (p : Point) : ‖xy p‖^2 = FanMotion.sq p := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

theorem xyz_sq (p : Space) : ‖xyz p‖^2 = square p := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,Fin.sum_univ_two,← add_assoc]
  rfl

theorem xy_sub (p q : Point) : xy p-xy q = xy (p-q) := by
  apply xy.symm.injective
  rfl

theorem xyz_sub (p q : Space) : xyz p-xyz q = xyz (p-q) := by
  apply xyz.symm.injective
  rfl

theorem xy_disk : xy '' Disks.roundDisk = Metric.closedBall (0 : Spec.Plane) 1 := by
  ext y
  obtain ⟨p,rfl⟩ := xy.surjective y
  have he : xy p ∈ xy '' Disks.roundDisk ↔ p ∈ Disks.roundDisk :=
    Set.ext_iff.mp (preimage_image_eq Disks.roundDisk xy.injective) p
  rw [he,Metric.mem_closedBall,dist_zero_right]
  change FanMotion.sq p ≤ 1 ↔ _
  rw [← xy_sq]
  simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg (xy p)) zero_le_one)

theorem is_disk {S : Set Point} (hs : Disks.Disk S) :
    Nonempty (↥(xy '' S) ≃ₜ Metric.closedBall (0 : Spec.Plane) 1) := by
  obtain ⟨d⟩ := hs
  exact ⟨(((xy.image S).symm.trans d).trans
    (xy.image Disks.roundDisk)).trans (Homeomorph.setCongr xy_disk)⟩

theorem xyz_lift (z : ℝ) (p : Point) : xyz (Solid.lift z p) = Spec.level z (xy p) := rfl

theorem xyz_scale (h : ℝ) (p : Space) : xyz (stretch h p) = Spec.stretch h (xyz p) := rfl

theorem xyz_layer (S : Set Point) (z : ℝ) :
    xyz '' layer S z = Spec.level z '' (xy '' S) := by
  rw [layer,image_image,image_image]
  rfl

theorem xyz_segment (p q : Space) : xyz '' segment ℝ p q = segment ℝ (xyz p) (xyz q) :=
  xyz_aff.segment p q

theorem xyz_open (p q : Space) :
    xyz '' openSegment ℝ p q = openSegment ℝ (xyz p) (xyz q) := by
  ext x
  constructor
  · rintro ⟨_,⟨u,v,hu,hv,he,rfl⟩,rfl⟩
    exact ⟨u,v,hu,hv,he,(xyz_aff _ _ _ _ he).symm⟩
  · rintro ⟨u,v,hu,hv,he,rfl⟩
    exact ⟨_,⟨u,v,hu,hv,he,rfl⟩,xyz_aff _ _ _ _ he⟩

end Prismatoid.Euclid

