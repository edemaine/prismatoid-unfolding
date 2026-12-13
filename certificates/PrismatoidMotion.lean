import PrismatoidSeamMark

/-!
Changes of coordinates in the horizontal plane, extended to space
by leaving the height fixed. The motions may reverse orientation.
No analytic assumption on the inverse is needed.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

namespace Solid

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  {f : E → F} {g : F → E}

theorem Aff.convex_image (hf : Aff f) {A : Set E} (h : Convex ℝ A) :
    Convex ℝ (f '' A) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv he
  exact ⟨_,h ha hb hu hv he,hf _ _ _ _ he⟩

theorem Aff.convex_preimage (hf : Aff f) {A : Set F} (h : Convex ℝ A) :
    Convex ℝ (f ⁻¹' A) := by
  intro a ha b hb u v hu hv he
  rw [mem_preimage,hf _ _ _ _ he]
  exact h ha hb hu hv he

theorem Aff.convex_hull (hf : Aff f) (A : Set E) :
    f '' convexHull ℝ A = convexHull ℝ (f '' A) := by
  apply Set.Subset.antisymm
  · apply image_subset_iff.mpr
    apply convexHull_min _ (hf.convex_preimage (convex_convexHull _ _))
    exact fun p hp => subset_convexHull ℝ _ (mem_image_of_mem _ hp)
  · exact convexHull_min (image_mono (subset_convexHull _ _))
      (hf.convex_image (convex_convexHull _ _))

theorem Aff.inverse (hf : Aff f) (hl : Function.LeftInverse g f)
    (hr : Function.RightInverse g f) : Aff g := by
  intro a b u v he
  apply hl.injective
  rw [hf _ _ _ _ he,hr _,hr _,hr _]

end Solid

structure Motion where
  f : Point → Point
  onto : Function.Surjective f
  aff : Aff f
  rigid : ∀ a b, FanMotion.sq (f a-f b) = FanMotion.sq (a-b)

namespace Motion

variable (m : Motion) {h x y : ℝ} {B A : Set Point}

theorem inj : Function.Injective m.f := by
  intro a b he
  apply sub_eq_zero.mp
  rw [← sq_zero,← m.rigid,he,sub_self,sq_zero]

def comp (n : Motion) : Motion where
  f := m.f ∘ n.f
  onto := m.onto.comp n.onto
  aff := m.aff.comp n.aff
  rigid := by
    intro a b
    rw [Function.comp_apply,Function.comp_apply,m.rigid,n.rigid]

def shift (o : Point) : Motion where
  f a := a - o
  onto := fun b => ⟨b+o,add_sub_cancel_right _ _⟩
  aff := by
    intro p q u v he
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
  rigid := fun _ _ => by rw [sub_sub_sub_cancel_right]

def reverseY (k : ℝ) : Motion where
  f := mirror k
  onto := fun b => ⟨mirror k b,twice _ _⟩
  aff := fun _ _ _ _ he => Reversal.affine _ _ _ he
  rigid := mirror_sq k

def spin (a : ℝ) : Motion where
  f p := (proj a p,tangent a p)
  onto := by
    intro b
    exact ⟨frame a b.1 b.2,by simp [frame_proj,tangent_frame]⟩
  aff := by
    intro p q u v _
    exact Prod.ext (proj_linear _ _ _ _ _) (tangent_linear _ _ _ _ _)
  rigid := by
    intro p q
    change (proj a p-proj a q)^2+(tangent a p-tangent a q)^2 = _
    rw [← proj_sub,← tangent_sub,← sq_frame a,point_frame]

theorem shift_image (A : Set Point) (o : Point) : (shift o).f '' A = relative A o :=
  (relative_eq _ _).symm

def over (p : Space) : Space := (m.f p.1,p.2)

theorem over_lift (h : ℝ) (a : Point) : m.over (Solid.lift h a) = Solid.lift h (m.f a) := rfl

theorem over_aff : Aff m.over := fun p q u v e => Prod.ext (m.aff p.1 q.1 u v e) rfl

theorem over_sq (p q : Space) : square (m.over p-m.over q) = square (p-q) := by
  simp only [square,over,Prod.fst_sub,Prod.snd_sub,m.rigid]

theorem over_inj : Function.Injective m.over :=
  fun _ _ he => Prod.ext (m.inj (congrArg Prod.fst he)) (by have h := congrArg Prod.snd he; exact h)

theorem over_onto : Function.Surjective m.over := by
  intro p
  obtain ⟨a,ha⟩ := m.onto p.1
  exact ⟨(a,p.2),Prod.ext ha rfl⟩

theorem layer_image (A : Set Point) (h : ℝ) : m.over '' layer A h = layer (m.f '' A) h := by
  rw [layer,layer,image_image,image_image]; rfl

theorem hull_image (B A : Set Point) (h : ℝ) :
    m.over '' hull B A h = hull (m.f '' B) (m.f '' A) h := by
  rw [hull,hull,m.over_aff.join,m.layer_image,m.layer_image]

theorem hull_preimage (B A : Set Point) (h : ℝ) :
    m.over ⁻¹' hull (m.f '' B) (m.f '' A) h = hull B A h := by
  rw [← m.hull_image,preimage_image_eq _ m.over_inj]

theorem layer_preimage (A : Set Point) (h : ℝ) :
    m.over ⁻¹' layer (m.f '' A) h = layer A h := by
  rw [← m.layer_image,preimage_image_eq _ m.over_inj]

end Motion

end Prismatoid

