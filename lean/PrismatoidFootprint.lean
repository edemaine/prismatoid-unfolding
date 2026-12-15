import PrismatoidDirections

/-!
A footprint can be presented as the convex hull of any finite set
of points. It need not be sorted, minimal, or in general position.
This file recovers the two extreme supporting vertices at each angle.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Directions

/-- A finite, nonempty convex hull. This includes points and segments. -/
structure CapSet (A : Set Point) : Prop where
  finite : ∃ f : Finset Point, A = convexHull ℝ (f : Set Point)
  nonempty : A.Nonempty

/-- A polygon with positive width in every direction. -/
structure Footprint (A : Set Point) : Prop extends CapSet A where
  full : Full A

theorem Footprint.of_interior (f : Finset Point)
    (h : (interior (convexHull ℝ (f : Set Point))).Nonempty) :
    Footprint (convexHull ℝ (f : Set Point)) :=
  ⟨⟨⟨_,rfl⟩,h.mono interior_subset⟩,full_of_interior h⟩

namespace CapSet

variable {A B : Set Point} {f : Finset Point} {x y r : ℝ} {a b : Point}

theorem compact (P : CapSet A) : IsCompact A := by
  obtain ⟨f,he⟩ := P.finite
  rw [he]
  exact (Finset.finite_toSet _).isCompact_convexHull _

theorem convex (P : CapSet A) : Convex ℝ A := by
  obtain ⟨f,he⟩ := P.finite
  rw [he]
  exact convex_convexHull _ _

theorem generator (P : CapSet A) (hf : A = convexHull ℝ (f : Set Point)) : f.Nonempty := by
  by_contra hn
  have h := P.nonempty
  rw [hf,Finset.not_nonempty_iff_eq_empty.mp hn,Finset.coe_empty,convexHull_empty] at h
  exact not_nonempty_empty h

/-- At equality in a support bound only generators attaining the bound contribute. -/
theorem boundary_hull (ha : a ∈ convexHull ℝ A) (hu : ∀ b ∈ A, proj x b ≤ r)
    (he : proj x a = r) : a ∈ convexHull ℝ {b ∈ A | proj x b = r} := by
  let T := {b ∈ A | proj x b = r}
  suffices convexHull ℝ A ⊆ {b | proj x b ≤ r ∧ (proj x b = r → b ∈ convexHull ℝ T)} from
    (this ha).2 he
  apply convexHull_min
  · exact fun _ hb => ⟨hu _ hb,fun e => subset_convexHull ℝ T ⟨hb,e⟩⟩
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ u v hu hv e
  change proj x (u • p + v • q) ≤ r ∧ (proj x (u • p + v • q) = r → _)
  rw [proj_linear]
  have hr : u*r+v*r = r := by rw [← add_mul,e,one_mul]
  have h₁ := mul_le_mul_of_nonneg_left hp hu
  have h₂ := mul_le_mul_of_nonneg_left hq hv
  refine ⟨by linarith only [hr,h₁,h₂],fun ha => ?_⟩
  rcases hu.eq_or_lt with h | h
  · rw [← h,show v = 1 by linarith,zero_smul,one_smul,zero_add]
    rw [← h,show v = 1 by linarith,zero_mul,one_mul,zero_add] at ha
    exact hq' ha
  rcases hv.eq_or_lt with k | k
  · rw [← k,show u = 1 by linarith,zero_smul,one_smul,add_zero]
    rw [← k,show u = 1 by linarith,zero_mul,one_mul,add_zero] at ha
    exact hp' ha
  apply convex_convexHull ℝ T (hp' _) (hq' _) hu hv e
  · exact mul_left_cancel₀ h.ne' (by linarith only [ha,hr,h₁,h₂] : u*proj x p = u*r)
  · exact mul_left_cancel₀ k.ne' (by linarith only [ha,hr,h₁,h₂] : v*proj x q = v*r)

theorem ends (P : CapSet A) (hf : A = convexHull ℝ (f : Set Point)) (x : ℝ) :
    (∃ a ∈ f, Incoming A x a) ∧ (∃ b ∈ f, Outgoing A x b) := by
  obtain ⟨m,hm,hmax⟩ := f.exists_max_image (proj x) (P.generator hf)
  let g := f.filter (fun p => proj x p = proj x m)
  have hne : g.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  have hs (p : Point) (hp : p ∈ g) : Supports A x p := by
    obtain ⟨hp,e⟩ := Finset.mem_filter.mp hp
    rw [hf]
    exact ⟨subset_convexHull ℝ _ hp,fun _ hq => e.symm ▸ hull_le hq hmax⟩
  have hb (p : Point) (hp : Supports A x p) : p ∈ convexHull ℝ (g : Set Point) := by
    have hm' := hs m (Finset.mem_filter.mpr ⟨hm,rfl⟩)
    have he := (hm'.2 _ hp.1).antisymm (hp.2 _ hm'.1)
    have hg : (g : Set Point) = {p ∈ (f : Set Point) | proj x p = proj x m} := by
      ext a; simp [g]
    rw [hg]
    exact boundary_hull (hf ▸ hp.1) hmax he
  obtain ⟨a,ha,hmin⟩ := g.exists_min_image (tangent x) hne
  obtain ⟨b,hb',hmax'⟩ := g.exists_max_image (tangent x) hne
  exact ⟨⟨a,(Finset.mem_filter.mp ha).1,hs a ha,fun _ hp => hull_ge (hb _ hp) hmin⟩,
    ⟨b,(Finset.mem_filter.mp hb').1,hs b hb',fun _ hp => hull_le (hb _ hp) hmax'⟩⟩

theorem in_exists (P : CapSet A) (x : ℝ) : ∃ a, Incoming A x a := by
  obtain ⟨_,hf⟩ := P.finite
  obtain ⟨a,_,h⟩ := (P.ends hf x).1
  exact ⟨a,h⟩

theorem out_exists (P : CapSet A) (x : ℝ) : ∃ a, Outgoing A x a := by
  obtain ⟨_,hf⟩ := P.finite
  obtain ⟨a,_,h⟩ := (P.ends hf x).2
  exact ⟨a,h⟩

def leftV (P : CapSet A) (x : ℝ) := (P.in_exists x).choose
def rightV (P : CapSet A) (x : ℝ) := (P.out_exists x).choose
def len (P : CapSet A) (x : ℝ) := tangent x (P.rightV x) - tangent x (P.leftV x)

theorem left_in (P : CapSet A) (x : ℝ) : Incoming A x (P.leftV x) :=
  (P.in_exists x).choose_spec

theorem right_out (P : CapSet A) (x : ℝ) : Outgoing A x (P.rightV x) :=
  (P.out_exists x).choose_spec

theorem vertices (P : CapSet A) (hf : A = convexHull ℝ (f : Set Point)) (x : ℝ) :
    P.leftV x ∈ f ∧ P.rightV x ∈ f := by
  obtain ⟨⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩ := P.ends hf x
  rw [same_incoming (P.left_in x) h₁,same_outgoing (P.right_out x) h₂]
  exact ⟨ha,hb⟩

theorem exposed_eq (P : CapSet A) (x : ℝ) :
    exposed A x = segment ℝ (P.leftV x) (P.rightV x) :=
  Set.ext fun _ => exposed_segment P.convex (P.left_in x) (P.right_out x)

theorem positive (P : CapSet A) : 0 < P.len x ↔ Edge A x := by
  rw [len,sub_pos]
  constructor
  · exact fun h => ⟨_,_,P.left_in x,P.right_out x,h⟩
  · rintro ⟨_,_,hl,hr,ht⟩
    rwa [same_incoming (P.left_in x) hl,same_outgoing (P.right_out x) hr]

theorem step (P : CapSet A) (x : ℝ) :
    P.rightV x = P.leftV x + frame x 0 (P.len x) := by
  have h₁ := (P.left_in x).1
  have h₂ := (P.right_out x).1
  have he := (h₁.2 _ h₂.1).antisymm (h₂.2 _ h₁.1)
  apply point_equal (x := x)
  · rw [proj_edge,he]
  · rw [tang_edge,len]
    ring

theorem only (P : CapSet A) (hn : ¬Edge A x) :
    ∀ p, Supports A x p ↔ p = P.leftV x := by
  have he : P.len x = 0 := le_antisymm (le_of_not_gt (mt P.positive.mp hn))
    (sub_nonneg.mpr ((P.left_in x).2 _ (P.right_out x).1))
  have h : P.rightV x = P.leftV x := by
    rw [P.step x,he]
    ext <;> simp [frame]
  intro p
  change p ∈ exposed A x ↔ _
  rw [P.exposed_eq,h,segment_same,mem_singleton_iff]

end CapSet

end Prismatoid

