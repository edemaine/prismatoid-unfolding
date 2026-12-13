import PrismatoidDimension

/-!
Classify all supporting planes of the hull. The functional may be
constant on the horizontal planes. Otherwise both layers expose
their maxima at the same unit normal.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions

variable {B A : Set Point} {f : Space → ℝ} {x h z r : ℝ} {a b : Point}
  {g : ℝ → ℝ} {S : Set Space}

theorem constant_peak (hf : ∀ p z, f (lift z p) = g z) (A : Set Point) (z : ℝ) :
    peak (layer A z) f = layer A z := by
  apply Set.Subset.antisymm (peak_subset _ _)
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨⟨a,ha,rfl⟩,?_⟩
  rintro _ ⟨b,_,rfl⟩
  rw [hf,hf]

theorem planar_peak (hf : ∀ p z, f (lift z p) = r*proj x p + g z) (hr : 0 < r)
    (A : Set Point) (z : ℝ) : peak (layer A z) f = layer (exposed A x) z := by
  ext p
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,he⟩
    refine ⟨a,⟨ha,?_⟩,rfl⟩
    intro b hb
    have h := he (lift z b) ⟨b,hb,rfl⟩
    rwa [hf,hf,add_le_add_iff_right,mul_le_mul_iff_right₀ hr] at h
  · rintro ⟨a,ha,rfl⟩
    refine ⟨⟨a,ha.1,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    rw [hf,hf,add_le_add_iff_right,mul_le_mul_iff_right₀ hr]
    exact ha.2 _ hb

theorem peak_cap_cases (hf : Aff f) (he : ∀ p z, f (lift z p) = g z)
    (hb : B.Nonempty) (ha : A.Nonempty) (h : ℝ) :
    peak (hull B A h) f = layer B 0 ∨ peak (hull B A h) f = layer A h ∨
      peak (hull B A h) f = hull B A h := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨a,ha⟩ := ha
  have hb' : lift 0 b ∈ peak (layer B 0) f := by rw [constant_peak he]; exact ⟨_,hb,rfl⟩
  have ha' : lift h a ∈ peak (layer A h) f := by rw [constant_peak he]; exact ⟨_,ha,rfl⟩
  unfold hull
  rcases lt_trichotomy (f (lift h a)) (f (lift 0 b)) with ht | ht | ht
  · exact Or.inl ((peak_strict hf hb' ha' ht).trans (constant_peak he _ _))
  · right; right
    rw [peak_tie hf hb' ha' ht.symm,constant_peak he,constant_peak he]
  · right; left
    rw [convexJoin_comm,peak_strict hf ha' hb' ht,constant_peak he]

theorem peak_side_cases (hf : Aff f) (he : ∀ p z, f (lift z p) = r*proj x p + g z)
    (hr : 0 < r) (hb : Supports B x b) (ha : Supports A x a) (h : ℝ) :
    peak (hull B A h) f = layer (exposed B x) 0 ∨
      peak (hull B A h) f = wall B A h x ∨ peak (hull B A h) f = layer (exposed A x) h := by
  have hb' : lift 0 b ∈ peak (layer B 0) f := by rw [planar_peak he hr]; exact ⟨_,hb,rfl⟩
  have ha' : lift h a ∈ peak (layer A h) f := by rw [planar_peak he hr]; exact ⟨_,ha,rfl⟩
  unfold hull
  rcases lt_trichotomy (f (lift h a)) (f (lift 0 b)) with ht | ht | ht
  · exact Or.inl ((peak_strict hf hb' ha' ht).trans (planar_peak he hr _ _))
  · right; left
    rw [peak_tie hf hb' ha' ht.symm,planar_peak he hr,planar_peak he hr]
    rfl
  · right; right
    rw [convexJoin_comm,peak_strict hf ha' hb' ht,planar_peak he hr]

def directions (A : Set Point) := ∀ x ∈ Ioc 0 (2*π),
  ∃ a b, Incoming A x a ∧ Outgoing A x b

theorem facet_cases (hb : directions B) (ha : directions A) (hc : Convex ℝ B) (hd : Convex ℝ A)
    (hS : Facet (hull B A h) S) :
    S = layer B 0 ∨ S = layer A h ∨ ∃ x ∈ Ioc 0 (2*π), S = wall B A h x := by
  obtain ⟨ht,hp,f,hf,rfl⟩ := hS
  obtain ⟨n,k,c,he⟩ := hf.layers
  let g (z : ℝ) := k*z+c
  by_cases hn : n = 0
  · have h₀ : ∀ p z, f (lift z p) = g z := fun p z => by simp [he,hn,dot,g]
    obtain ⟨_,_,hb,_⟩ := hb _ ⟨two_pi_pos,le_rfl⟩
    obtain ⟨_,_,ha,_⟩ := ha _ ⟨two_pi_pos,le_rfl⟩
    rcases peak_cap_cases hf h₀ ⟨_,hb.1.1⟩ ⟨_,ha.1.1⟩ h with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    exact (hp he).elim
  obtain ⟨x,hx,r,hr,rfl⟩ := polar_exists hn
  have h₁ : ∀ p z, f (lift z p) = r*proj x p + g z := by
    intro p z
    rw [he,dot_proj,add_assoc]
  obtain ⟨b,b',hb,hb'⟩ := hb x hx
  obtain ⟨a,a',ha,ha'⟩ := ha x hx
  rcases peak_side_cases hf h₁ hr hb.1 ha.1 h with hs | hs | hs
  · exact (ht (hs.symm ▸ thin_exposed hc hb hb' 0)).elim
  · exact Or.inr (Or.inr ⟨_,hx,hs⟩)
  · exact (ht (hs.symm ▸ thin_exposed hd ha ha' h)).elim

end Prismatoid.Solid

