import PrismatoidEmbedded
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.LocallyConvex.Separation

/-!
Conversion between Cartesian vectors and angular supports.
Support equality in one complete turn determines the polygon.
A set with nonempty interior has positive width in every direction.
-/

noncomputable section

namespace Prismatoid.Directions

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Topology

variable {B A : Set Point} {x y : ℝ} {a b : Point}

def dot (a b : Point) := a.1*b.1 + a.2*b.2

theorem dot_proj (x r : ℝ) (a : Point) : dot (frame x r 0) a = r * proj x a := by
  simp [dot,frame,proj]
  ring

theorem polar_exists (ha : a ≠ 0) : ∃ x ∈ Ioc 0 (2*π), Polar x a := by
  let z : ℂ := ⟨a.1,a.2⟩
  have hz : z ≠ 0 := by
    intro he
    exact ha (Prod.ext (congrArg Complex.re he) (congrArg Complex.im he))
  have he : a = frame z.arg ‖z‖ 0 := by
    ext <;> simp only [frame,zero_mul,sub_zero,add_zero,Complex.norm_mul_cos_arg,
      Complex.norm_mul_sin_arg] <;> rfl
  rcases lt_or_ge 0 z.arg with h | h
  · exact ⟨z.arg,⟨h,by linarith [Complex.arg_le_pi z,pi_pos]⟩,‖z‖,norm_pos_iff.mpr hz,he⟩
  · refine ⟨z.arg+2*π,⟨by linarith [Complex.neg_pi_lt_arg z,pi_pos],by linarith⟩,
      ‖z‖,norm_pos_iff.mpr hz,?_⟩
    simpa only [frame,cos_add_two_pi,sin_add_two_pi] using he

theorem polar_unique (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π))
    (ha : Polar x a) (hb : Polar y a) : x = y :=
  ha.unique hb (by linarith [hy.2,hx.1]) (by linarith [hy.1,hx.2])

theorem same_projection (a b : Point) : ∃ x : ℝ, proj x a = proj x b := by
  by_cases he : a = b
  · exact ⟨0,he ▸ rfl⟩
  obtain ⟨x,_,hp⟩ := polar_exists (sub_ne_zero.mpr he)
  have hh := hp.radial.2
  rw [tangent_sub] at hh
  exact ⟨x+π/2,sub_eq_zero.mp hh⟩

theorem dual_form (f : StrongDual ℝ Point) :
    ∃ n : Point, ∀ a, f a = dot n a := by
  refine ⟨(f (1,0),f (0,1)),fun a => ?_⟩
  have he : a.1 • ((1,0) : Point) + a.2 • ((0,1) : Point) = a := by ext <;> simp
  calc
    f a = f (a.1 • ((1,0) : Point) + a.2 • ((0,1) : Point)) := congrArg _ he.symm
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul,dot,mul_comm]

theorem support_subset (hb : Convex ℝ B) (hc : IsClosed B)
    (he : ∀ x ∈ Ioc 0 (2*π), ∃ b ∈ B, ∀ a ∈ A, proj x a ≤ proj x b) : A ⊆ B := by
  intro a ha
  by_contra hn
  obtain ⟨f,t,hf,ht⟩ := geometric_hahn_banach_closed_point hb hc hn
  obtain ⟨n,hn⟩ := dual_form f
  have hu : n ≠ 0 := by
    intro hz
    obtain ⟨b,hb,_⟩ := he (2*π) ⟨two_pi_pos,le_rfl⟩
    have hl := (hf b hb).trans ht
    simp [hn,hz,dot] at hl
  obtain ⟨x,hx,r,hr,rfl⟩ := polar_exists hu
  obtain ⟨b,hb,hm⟩ := he x hx
  have hw := (hf b hb).trans ht
  rw [hn,hn,dot_proj,dot_proj] at hw
  exact (mul_le_mul_of_nonneg_left (hm a ha) hr.le).not_gt hw

theorem equal_supports (ha : Convex ℝ A) (ha' : IsClosed A) (hb : Convex ℝ B) (hb' : IsClosed B)
    (he : ∀ x ∈ Ioc 0 (2*π), ∃ a, Supports A x a ∧ Supports B x a) : A = B := by
  apply Set.Subset.antisymm
  · apply support_subset hb hb'
    intro x hx
    obtain ⟨a,h₁,h₂⟩ := he x hx
    exact ⟨a,h₂.1,h₁.2⟩
  · apply support_subset ha ha'
    intro x hx
    obtain ⟨a,h₁,h₂⟩ := he x hx
    exact ⟨a,h₁.1,h₂.2⟩

theorem full_of_interior (ha : (interior A).Nonempty) : Full A := by
  intro x
  obtain ⟨a,ha⟩ := ha
  let f (t : ℝ) := a + frame x t 0
  have hc : Continuous f := by unfold f frame; fun_prop
  have he : f 0 = a := by ext <;> simp [f,frame]
  have hm : f ⁻¹' A ∈ nhds (0 : ℝ) := hc.continuousAt.preimage_mem_nhds
    (by rw [he]; exact mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨t,ht,hp⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (show f ⁻¹' A ∈ nhdsWithin (0 : ℝ) (Ioi 0) from nhdsWithin_le_nhds hm)
      self_mem_nhdsWithin)
  refine ⟨a,interior_subset ha,f t,ht,?_⟩
  change 0 < t at hp
  unfold f
  rw [proj_plus,proj_frame,sub_self,cos_zero,mul_one]
  exact lt_add_of_pos_right _ hp

end Prismatoid.Directions

