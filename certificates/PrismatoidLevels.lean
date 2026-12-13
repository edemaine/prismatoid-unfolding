import PrismatoidGraphSpec
import Mathlib.Analysis.Convex.KreinMilman

/-!
Linear height functions and two finite convex hulls. The input test
on the extreme points is enough, even with redundant generators.
-/

noncomputable section

namespace Prismatoid.Geometry

open Set Topology

variable {K B A : Set Spec.Space} {v : Spec.Space} {c d : ℝ}

def HasNet (K : Set Spec.Space) := ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts

def finiteHull (K : Set Spec.Space) :=
  ∃ S : Set Spec.Space, S.Finite ∧ K = convexHull ℝ S

structure Layers (K B A : Set Spec.Space) : Prop where
  inside : (interior K).Nonempty
  body : K = convexHull ℝ (B ∪ A)
  bottom : finiteHull B
  top : finiteHull A
  planes : ∃ (v : Spec.Space) (c d : ℝ), v ≠ 0 ∧ c ≠ d ∧
    (∀ x ∈ B, inner ℝ v x = c) ∧ (∀ x ∈ A, inner ℝ v x = d)

theorem Layers.swap (hp : Layers K B A) : Layers K A B := by
  obtain ⟨v,c,d,hn,hl,hc,hd⟩ := hp.planes
  exact ⟨hp.inside,by rw [union_comm,hp.body],hp.top,hp.bottom,v,d,c,hn,hl.symm,hd,hc⟩

theorem Layers.orient (hp : Layers K B A) :
    ∃ (v : Spec.Space) (c d : ℝ), v ≠ 0 ∧ c < d ∧
      (∀ x ∈ B, inner ℝ v x = c) ∧ (∀ x ∈ A, inner ℝ v x = d) := by
  obtain ⟨v,c,d,hn,hl,hc,hd⟩ := hp.planes
  rcases hl.lt_or_gt with h | h
  · exact ⟨_,_,_,hn,h,hc,hd⟩
  exact ⟨-v,-c,-d,neg_ne_zero.mpr hn,neg_lt_neg h,
    fun p he => by rw [inner_neg_left,hc _ he],fun p he => by rw [inner_neg_left,hd _ he]⟩

theorem keep_level (h : ∀ x ∈ B, inner ℝ v x = c) :
    ∀ x ∈ convexHull ℝ B, inner ℝ v x = c := by
  suffices convexHull ℝ B ⊆ {x | inner ℝ v x = c} from fun _ hx => this hx
  apply convexHull_min (fun p hp => h p hp)
  intro x hx y hy a b _ _ e
  change inner ℝ v x = c at hx
  change inner ℝ v y = c at hy
  change inner ℝ v (a • x + b • y) = c
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hx,hy,← add_mul,e,one_mul]

theorem one_level_impossible (hi : (interior K).Nonempty) (hn : v ≠ 0)
    (h : ∀ x ∈ K, inner ℝ v x = c) : False := by
  obtain ⟨x,hx⟩ := hi
  let f (t : ℝ) := x + t • v
  have hc : Continuous f := by unfold f; fun_prop
  have hm : f ⁻¹' K ∈ nhds 0 := hc.continuousAt.preimage_mem_nhds
    (by simpa [f] using mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t,ht,hp⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (show f ⁻¹' K ∈ nhdsWithin (0 : ℝ) (Ioi 0) from nhdsWithin_le_nhds hm)
      self_mem_nhdsWithin)
  have he := h (x + t • v) ht
  rw [inner_add_right,real_inner_smul_right,h _ (interior_subset hx)] at he
  exact (lt_add_of_pos_right c (mul_pos (show 0 < t from hp)
    (real_inner_self_pos.mpr hn))).ne he.symm

theorem Layers.nonempty (hp : Layers K B A) : B.Nonempty := by
  obtain ⟨v,c,d,hn,_,_,hd⟩ := hp.planes
  by_contra h
  have he := hp.body
  rw [not_nonempty_iff_eq_empty.mp h,empty_union] at he
  exact one_level_impossible (he ▸ hp.inside) hn (keep_level hd)

theorem levels_of_vertices (hp : Spec.OnTwoPlanes K) :
    ∃ B A : Set Spec.Space, Layers K B A := by
  obtain ⟨hi,⟨f,rfl⟩,v,c,d,hn,hl,hv⟩ := hp
  let S := convexHull ℝ (f : Set Spec.Space)
  let T := S.extremePoints ℝ
  have hf : T.Finite := f.finite_toSet.subset extremePoints_convexHull_subset
  have e : convexHull ℝ T = S := by
    have h := closure_convexHull_extremePoints (f.finite_toSet.isCompact_convexHull ℝ)
      (convex_convexHull ℝ _)
    exact (hf.isCompact_convexHull ℝ).isClosed.closure_eq.symm.trans h
  let U := {p ∈ T | inner ℝ v p = c}
  let V := {p ∈ T | inner ℝ v p = d}
  have he : U ∪ V = T := by
    ext p
    exact ⟨fun h => h.elim And.left And.left,
      fun h => (hv _ h).imp (fun hc => ⟨h,hc⟩) (fun hd => ⟨h,hd⟩)⟩
  refine ⟨convexHull ℝ U,convexHull ℝ V,hi,?_,⟨U,hf.subset (fun _ h => h.1),rfl⟩,
    ⟨V,hf.subset (fun _ h => h.1),rfl⟩,v,c,d,hn,hl.ne,keep_level (fun _ h => h.2),
    keep_level (fun _ h => h.2)⟩
  rw [convexHull_convexHull_union_left,convexHull_convexHull_union_right,he,e]

end Prismatoid.Geometry

