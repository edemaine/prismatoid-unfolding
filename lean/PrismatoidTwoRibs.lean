import PrismatoidSurface

/-!
Classify the rib shared by two walls. The sign of the sine
between the two supporting directions selects the same end of
both horizontal support faces, including singleton faces. This
gives a two-element bound without assuming a generic normal fan.
-/

noncomputable section

namespace Prismatoid

open Set Real Solid Petals Events Native Polygon Sectors ArcTest

variable {B : Set Point} {x y : ℝ} {p q : Point}

theorem share_side (hx : Supports B x p) (hy : Supports B y p) (hq : Supports B x q) :
    tangent x q * sin (y-x) ≤ tangent x p * sin (y-x) := by
  have h := hy.2 _ hq.1
  have he := (hx.2 _ hq.1).antisymm (hq.2 _ hx.1)
  rwa [proj_rotate y x q,proj_rotate y x p,he,add_le_add_iff_left] at h

theorem share_out (hx : Supports B x p) (hy : Supports B y p) (hs : 0 < sin (y-x)) :
    Outgoing B x p :=
  ⟨hx,fun _ hq => le_of_mul_le_mul_right (share_side hx hy hq) hs⟩

theorem share_in (hx : Supports B x p) (hy : Supports B y p) (hs : sin (y-x) < 0) :
    Incoming B x p := by
  refine ⟨hx,fun q hq => ?_⟩
  have h := share_side hx hy hq
  exact le_of_mul_le_mul_right (by rw [mul_neg,mul_neg,neg_le_neg_iff]; exact h)
    (neg_pos.mpr hs)

theorem share_flat (hx : Supports B x p) (hy : Supports B y p) (hs : sin (y-x) = 0)
    (hq : Supports B x q) : Supports B y q := by
  have he := (hx.2 _ hq.1).antisymm (hq.2 _ hx.1)
  have ht : proj y p = proj y q := by rw [proj_rotate y x p,proj_rotate y x q,he,hs,mul_zero,mul_zero]
  exact ⟨hq.1,fun _ h => (hy.2 _ h).trans_eq ht⟩

namespace Footprint

theorem endpoints_ne (P : Footprint B) (h : Edge B x) : P.leftV x ≠ P.rightV x := by
  intro e
  have ht := P.positive.mpr h
  rw [CapSet.len,e,sub_self] at ht
  exact lt_irrefl _ ht

theorem right_vertex (P : Footprint B) (x : ℝ) : P.rightV x ∈ B.extremePoints ℝ := by
  have he : IsExtreme ℝ B (exposed B x) := by
    refine ⟨fun _ h => h.1,?_⟩
    rintro a ha b hb _ hp ⟨u,v,hu,hv,e,rfl⟩
    have h₁ := hp.2 a ha
    have h₂ := hp.2 b hb
    have h₃ : proj x (u • a+v • b) = proj x a := by
      refine h₁.antisymm' ?_
      have h := mul_le_mul_of_nonneg_left h₂ hv.le
      apply le_of_mul_le_mul_left _ hu
      linarith only [h,proj_linear x u v a b,congrArg (fun t => t*proj x (u • a+v • b)) e]
    exact ⟨ha,fun _ h => (hp.2 _ h).trans_eq h₃⟩
  apply he.extremePoints_subset_extremePoints
  rw [P.exposed_eq,segment_symm]
  exact segment_vertex _ _

theorem right_unique (P : Footprint B) (hx : x ∈ P.edges) (hy : y ∈ P.edges)
    (he : P.rightV x = P.rightV y) : x = y := by
  have h₁ := (P.right_out x).1
  have h₂ := (P.right_out y).1
  rw [← he] at h₂
  rcases lt_trichotomy (sin (y-x)) 0 with hs | hs | hs
  · exact (P.endpoints_ne (P.edge_at hx) (same_incoming (P.left_in x) (share_in h₁ h₂ hs))).elim
  · obtain ⟨a,b⟩ := P.edge_range hx
    obtain ⟨c,d⟩ := P.edge_range hy
    exact normal_unique (edge_normal P.full (P.edge_at hx) (fun _ => share_flat h₁ h₂ hs))
      (by linarith) (by linarith)
  · have h : sin (x-y) < 0 := by rw [← neg_sub y x,sin_neg]; exact neg_lt_zero.mpr hs
    exact (P.endpoints_ne (P.edge_at hy)
      ((same_incoming (P.left_in y) (share_in h₂ h₁ h)).trans he)).elim

end Footprint

namespace PetalSurface

variable {I : Type*} (P : PetalSurface I) {i j : I} {E : Set Space}

def leftRib (x : ℝ) := segment ℝ (Solid.lift 0 (P.hb.leftV x)) (Solid.lift P.h (P.ha.leftV x))
def rightRib (x : ℝ) := segment ℝ (Solid.lift 0 (P.hb.rightV x)) (Solid.lift P.h (P.ha.rightV x))

theorem common_side (hi : i ∈ P.L) (hj : j ∈ P.L) (hn : i ≠ j)
    (hx : P.V i = wall P.B P.A P.h x) (hy : P.V j = wall P.B P.A P.h y)
    (hr : P.Rib (P.V i ∩ P.V j)) :
    P.V i ∩ P.V j = P.leftRib x ∨ P.V i ∩ P.V j = P.rightRib x := by
  obtain ⟨b,hb,a,ha,he⟩ := P.rib_ends hr
  have hb' : b ∈ P.V i ∩ P.V j := he.symm ▸ left_mem_segment ℝ _ _
  have ha' : a ∈ P.V i ∩ P.V j := he.symm ▸ right_mem_segment ℝ _ _
  rw [P.net.lower] at hb
  rw [P.net.upper] at ha
  rw [hx,hy] at hb' ha'
  have h₁ := wall_base P.hh hb'.1 (layer_mem.mp hb).2
  have h₂ := wall_base P.hh hb'.2 (layer_mem.mp hb).2
  have h₃ := wall_top P.hh ha'.1 (layer_mem.mp ha).2
  have h₄ := wall_top P.hh ha'.2 (layer_mem.mp ha).2
  rcases lt_trichotomy (sin (y-x)) 0 with hs | hs | hs
  · have e₁ := same_incoming (P.hb.left_in x) (share_in h₁ h₂ hs)
    have e₂ := same_incoming (P.ha.left_in x) (share_in h₃ h₄ hs)
    left
    rw [he,leftRib,e₁,e₂,show Solid.lift 0 b.1 = b from Prod.ext rfl (layer_mem.mp hb).2.symm,
      show Solid.lift P.h a.1 = a from Prod.ext rfl (layer_mem.mp ha).2.symm]
  · exfalso
    apply P.layout.ne hi.1 hj.1 hn
    apply (P.layout.panel hi.1).maximal (P.layout.panel hj.1)
    rw [hx,hy]
    intro p hp
    obtain ⟨b,a,hb,ha,hp⟩ := mem_wall.mp hp
    exact mem_wall.mpr ⟨b,a,share_flat h₁ h₂ hs hb,share_flat h₃ h₄ hs ha,hp⟩
  · have e₁ := same_outgoing (P.hb.right_out x) (share_out h₁ h₂ hs)
    have e₂ := same_outgoing (P.ha.right_out x) (share_out h₃ h₄ hs)
    right
    rw [he,rightRib,e₁,e₂,show Solid.lift 0 b.1 = b from Prod.ext rfl (layer_mem.mp hb).2.symm,
      show Solid.lift P.h a.1 = a from Prod.ext rfl (layer_mem.mp ha).2.symm]

theorem only_two (hi : i ∈ P.L) :
    ∃ S T : Set Space, ∀ E, P.Rib E → E ⊆ P.V i → E = S ∨ E = T := by
  obtain ⟨x,_,hx⟩ := P.side hi
  refine ⟨P.leftRib x,P.rightRib x,?_⟩
  intro E hr hs
  obtain ⟨j,hj,hn,he⟩ := P.layout.mate hi.1 hr.1 hs
  have hj' : j ∈ P.L := by
    have h := he.symm.subset.trans inter_subset_right
    exact ⟨hj,fun e => hr.2.1 (e ▸ h),fun e => hr.2.2 (e ▸ h)⟩
  obtain ⟨_,_,hy⟩ := P.side hj'
  subst E
  exact P.common_side hi hj' hn hx hy hr

end PetalSurface

end Prismatoid

