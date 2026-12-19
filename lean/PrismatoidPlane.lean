import PrismatoidPaste
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
Elementary facts about planar convex sets. A segment has empty
interior, while a convex set containing two distinct points and a
third off their line is full dimensional.
-/

noncomputable section

namespace Prismatoid.Disks

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions

variable {S T U : Set Point} {a b c p q : Point} {x r : ℝ}

theorem compact_join {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set E} (hs : IsCompact S) (ht : IsCompact T) :
    IsCompact (convexJoin ℝ S T) := by
  let f (p : ℝ × E × E) := (1-p.1) • p.2.1 + p.1 • p.2.2
  have he : convexJoin ℝ S T = f '' (Icc (0 : ℝ) 1 ×ˢ S ×ˢ T) := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,ha,b,hb,u,v,hu,hv,h,rfl⟩ := mem_convexJoin.mp hp
      exact ⟨(v,a,b),⟨⟨hv,by linarith⟩,ha,hb⟩,by simp only [f,show 1-v=u by linarith]⟩
    · rintro ⟨⟨v,a,b⟩,⟨⟨hv,hv'⟩,ha,hb⟩,rfl⟩
      exact mem_convexJoin.mpr ⟨a,ha,b,hb,1-v,v,sub_nonneg.mpr hv',hv,sub_add_cancel _ _,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod (hs.prod ht)).image (by unfold f; fun_prop)

theorem compact_seg (a b : Point) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem noncollinear (hs : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hn : a ≠ b)
    (he : proj x a = proj x b) (h₁ : proj x c ≠ proj x a) : (interior S).Nonempty := by
  rw [hs.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial]
  have hu : tangent x (b-a) ≠ 0 := by
    rw [tangent_sub,sub_ne_zero]
    exact fun h => hn (point_equal he h.symm)
  have hv : proj x (c-a) ≠ 0 := by rw [proj_sub,sub_ne_zero]; exact h₁
  have h₀ : proj x (b-a) = 0 := by rw [proj_sub,he,sub_self]
  apply top_unique
  intro p _
  let v := proj x p / proj x (c-a)
  let u := (tangent x p-v*tangent x (c-a))/tangent x (b-a)
  have hh : p = u • (b-a)+v • (c-a) := by
    apply point_equal (x := x)
    · unfold v
      rw [proj_linear,h₀,mul_zero,zero_add,
        div_mul_cancel₀ _ hv]
    · unfold u
      rw [tangent_linear,div_mul_cancel₀ _ hu,sub_add_cancel]
  rw [hh]
  exact (vectorSpan ℝ S).add_mem ((vectorSpan ℝ S).smul_mem _ (vsub_mem_vectorSpan ℝ hb ha))
    ((vectorSpan ℝ S).smul_mem _ (vsub_mem_vectorSpan ℝ hc ha))

theorem off_line (hs : Full S) (x r : ℝ) : ∃ p ∈ S, proj x p ≠ r := by
  obtain ⟨p,hp,q,hq,ht⟩ := hs x
  rcases eq_or_ne (proj x p) r with he | he
  · exact ⟨q,hq,fun h => ht.ne (he.trans h.symm)⟩
  · exact ⟨p,hp,he⟩

theorem full_inside (hs : Convex ℝ S) (hw : Full S) : (interior S).Nonempty := by
  obtain ⟨a,ha,b,hb,hlt⟩ := hw 0
  obtain ⟨x,hx⟩ := same_projection a b
  obtain ⟨c,hc,he⟩ := off_line hw x (proj x a)
  exact noncollinear hs ha hb hc (fun e => hlt.ne (congrArg (proj 0) e)) hx he

theorem flat_projection (he : proj x a = proj x b) (hp : p ∈ segment ℝ a b) : proj x p = proj x b := by
  obtain ⟨u,v,_,_,e,rfl⟩ := hp
  rw [proj_linear,he,← add_mul,e,one_mul]

theorem no_inside_segment (h : S ⊆ segment ℝ a b) : ¬(interior S).Nonempty := by
  intro h₀
  obtain ⟨x,hx⟩ := same_projection a b
  obtain ⟨p,hp,hne⟩ := off_line (full_of_interior h₀) x (proj x b)
  exact hne (flat_projection hx (h hp))

theorem thin_meet (ht : Body T) (h : S ∩ T ⊆ segment ℝ a b) :
    S ∩ T ⊆ frontier S := by
  rintro p ⟨hp,hp'⟩
  refine ⟨subset_closure hp,fun hi => ?_⟩
  have hh : p ∈ closure (interior T) := by
    rw [ht.convex.closure_interior_eq_closure_of_nonempty_interior ht.inside]
    exact subset_closure hp'
  obtain ⟨q,hq,hq'⟩ := (mem_closure_iff.mp hh) (interior S) isOpen_interior hi
  exact no_inside_segment h ⟨q,by rw [interior_inter]; exact ⟨hq,hq'⟩⟩

end Prismatoid.Disks

