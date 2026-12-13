import PrismatoidTreeDisk

/-!
Petal nets as actual closed disks in the plane. The target disk in
Disks.Disk is the Euclidean unit disk { (x,y) | x² + y² ≤ 1 }.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Disks

namespace Solid

variable {I : Type*} {i j : I} {valid : I → Prop} {R : I → I → Prop} {V : I → Set Space}
  {B A : Set Point} {h : ℝ} {F : I → Space → Point}

theorem PetalNet.disk (hn : PetalNet B A h valid V R i j F) (ht : CapTree valid R i j)
    (hb : Footprint B) (ha : Footprint A) :
    Disk (region V F {i | valid i}) :=
  ht.toTree.disk hn.embedded hn.catalog (hull_compact hb.compact ha.compact h)
    (hull_convex hb.convex ha.convex h)

def DiskNet (B A : Set Point) : Prop :=
  ∃ (valid : FaceId → Prop) (V : FaceId → Set Space) (R : FaceId → FaceId → Prop),
    CapTree valid R .base .lid ∧
    ∀ h : ℝ, 0 < h → ∃ F : FaceId → Space → Point,
      PetalNet B A h valid (fun i => stretch h '' V i) R .base .lid F ∧
      Disk (region (fun i => stretch h '' V i) F {i | valid i})

theorem UniformNet.disk (hn : UniformNet B A) (hb : Footprint B) (ha : Footprint A) :
    DiskNet B A := by
  obtain ⟨valid,V,R,ht,he⟩ := hn
  refine ⟨valid,V,R,ht,fun h hh => ?_⟩
  obtain ⟨F,hf⟩ := he h hh
  exact ⟨F,hf,hf.disk ht hb ha⟩

end Solid

theorem disk_net {B A : Set Point} (hb : Footprint B) (ha : Footprint A) :
    DiskNet B A := (uniform_petal hb ha).disk hb ha

theorem prescribed_disk (b a : Finset Point)
    (hb : (interior (convexHull ℝ (b : Set Point))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Point))).Nonempty) :
    DiskNet (convexHull ℝ (b : Set Point)) (convexHull ℝ (a : Set Point)) :=
  disk_net (Footprint.of_interior b hb) (Footprint.of_interior a ha)

end Prismatoid

