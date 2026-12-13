import PrismatoidPolygon

/-!
The lid as an actual reflected polygon. A straight support line at
its physical hinge cuts out exactly the reflected edge, including
when the edge appears at the seam or in the reverse frame.
-/

noncomputable section

namespace Prismatoid.Reflection

open Set Real Petals Sectors ArcTest FanMotion Polygon

variable {s : Finset ℝ} {ℓ : ℝ → ℝ} {σ v u w x d r η : ℝ} {a b p : Point}

theorem reflected (d σ v : ℝ) (a : Point) :
    proj d (reflect σ v a) = v*cos d - proj (σ-d) a := by
  simpa [sub_eq_add_neg] using reflected_proj (-d) σ v a

theorem reflected_sq (σ v : ℝ) (a b : Point) :
    FanMotion.sq (reflect σ v a - reflect σ v b) = FanMotion.sq (a-b) := by
  unfold FanMotion.sq reflect
  simp only [Prod.fst_sub,Prod.snd_sub]
  linarith only [congrArg (fun t => ((a.1-b.1)^2+(a.2-b.2)^2)*t) (sin_sq_add_cos_sq σ)]

theorem reflects_tangent (σ v x u : ℝ) (a : Point) :
    reflect σ v (a + frame x 0 u) = reflect σ v a + frame (σ-x) 0 u := by
  ext <;> simp [reflect,frame,sin_sub,cos_sub] <;> ring

theorem reflects_normal (σ v x u : ℝ) (a : Point) :
    reflect σ v (a + frame x u 0) = reflect σ v a + frame (σ-x) (-u) 0 := by
  ext <;> simp [reflect,frame,sin_sub,cos_sub] <;> ring

theorem affine (σ v : ℝ) (a b : Point) (he : u+w = 1) :
    reflect σ v (u • a + w • b) = u • reflect σ v a + w • reflect σ v b := by
  rw [show w = 1-u by linarith]
  ext <;> simp [reflect] <;> ring

theorem reflects_segment (σ v : ℝ) (a b : Point) :
    reflect σ v '' segment ℝ a b = segment ℝ (reflect σ v a) (reflect σ v b) := by
  ext p
  constructor
  · rintro ⟨_,⟨u,w,hu,hw,he,rfl⟩,rfl⟩
    exact ⟨u,w,hu,hw,he,(affine _ _ _ _ he).symm⟩
  · rintro ⟨u,w,hu,hw,he,rfl⟩
    exact ⟨_,⟨u,w,hu,hw,he,rfl⟩,affine _ _ _ _ he⟩

theorem lid_image (s : Finset ℝ) (ℓ : ℝ → ℝ) (σ v : ℝ) :
    lid s ℓ id σ v = reflect σ v '' body s ℓ := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,before_mem s ℓ x,rfl⟩
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u w hu hw he
      exact ⟨_,convex s ℓ ha hb hu hw he,affine _ _ _ _ he⟩
  · apply image_subset_iff.mpr
    apply convexHull_min
    · rintro _ ⟨x,rfl⟩
      exact subset_convexHull ℝ _ (mem_range_self x)
    · intro a ha b hb u w hu hw he
      change reflect σ v (u • a + w • b) ∈ lid s ℓ id σ v
      rw [affine _ _ _ _ he]
      exact convex_convexHull ℝ _ ha hb hu hw he

theorem supports_zero (c : Cycle s ℓ) (h : ∀ i ∈ s, x ≤ i ∧ i ≤ 2*π+x) :
    Supports (body s ℓ) x 0 := by
  refine ⟨?_,?_⟩
  · have h₀ := (c.outgoing (show 0 ∈ Ico 0 (2*π) from ⟨le_rfl,by linarith [pi_pos]⟩)).1.1
    rwa [c.start] at h₀
  · intro p hp
    have he : reflect x 0 p ∈ lid s ℓ id x 0 := by
      rw [lid_image]
      exact mem_image_of_mem _ hp
    have h₁ := lid_forward c.cap h he
    have h₂ := reflected 0 x 0 p
    rw [sub_zero,zero_mul,zero_sub] at h₂
    simpa [proj] using (neg_nonneg.mp (h₂ ▸ (show 0 ≤ proj 0 (reflect x 0 p) by simpa [proj] using h₁)))

theorem bound (c : Cycle s ℓ) (h : ∀ i ∈ s, r ≤ i ∧ i ≤ 2*π+r)
    (hp : p ∈ lid s ℓ id (d+r) v) : v*cos d ≤ proj d p := by
  rw [lid_image] at hp
  obtain ⟨a,ha,rfl⟩ := hp
  rw [reflected,add_sub_cancel_left]
  have hh := (supports_zero c h).2 a ha
  have hz : proj r 0 = 0 := by simp [proj]
  linarith

def hinge (s : Finset ℝ) (ℓ : ℝ → ℝ) (σ v η : ℝ) :=
  segment ℝ (reflect σ v (before s ℓ η)) (reflect σ v (Assembly.afterVertex s ℓ η))

/-- The supporting line meets the closed lid precisely at the
image of its exposed edge. -/
theorem on_edge (c : Cycle s ℓ) (hη : η ∈ Ioc 0 (2*π))
    (hs : Supports (body s ℓ) η 0) (hp : p ∈ lid s ℓ id σ v) :
    proj (σ-η) p = v*cos (σ-η) ↔ p ∈ hinge s ℓ σ v η := by
  rw [hinge,← reflects_segment]
  constructor
  · intro he
    rw [lid_image] at hp
    obtain ⟨a,ha,rfl⟩ := hp
    rw [reflected,sub_sub_cancel] at he
    refine ⟨a,(c.face hη).mp ⟨ha,?_⟩,rfl⟩
    intro b hb
    have hb' := hs.2 b hb
    rw [show proj η 0 = 0 by simp [proj]] at hb'
    linarith
  · rintro ⟨a,ha,rfl⟩
    have he := (c.face hη).mpr ha
    have hz := le_antisymm (hs.2 a he.1) (he.2 _ hs.1)
    rw [reflected,sub_sub_cancel,hz]
    simp [proj]

theorem on_edge_reverse (c : Cycle s ℓ) (hη : η ∈ Ioc (-(2*π)) 0)
    (hs : Supports (body s ℓ) η 0) (hp : p ∈ lid s ℓ id σ v) :
    proj (σ-η) p = v*cos (σ-η) ↔ p ∈ hinge s ℓ σ v (2*π+η) := by
  have hη' : 2*π+η ∈ Ioc 0 (2*π) := ⟨by linarith [hη.1],by linarith [hη.2]⟩
  have hs' : Supports (body s ℓ) (2*π+η) 0 := by
    simpa [Supports,proj,add_comm (2*π) η,sin_add_two_pi,cos_add_two_pi] using hs
  rw [← on_edge c hη' hs' hp,show σ-(2*π+η) = σ-η-2*π by ring]
  simp [proj]

end Prismatoid.Reflection
