import PrismatoidNormalize

/-!
A facet is a proper exposed face not contained in a segment.
We maximize an arbitrary affine functional on the convex join by
comparing its maxima on the two generating sets.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions

variable {f : Space → ℝ} {S T K : Set Space} {p q a b : Space} {x y : ℝ}

def peak (K : Set Space) (f : Space → ℝ) :=
  {p ∈ K | ∀ q ∈ K, f q ≤ f p}

def Thin (S : Set Space) := ∃ p q : Space, S ⊆ segment ℝ p q

def Facet (K S : Set Space) := ¬Thin S ∧ S ≠ K ∧ ∃ f, Aff f ∧ S = peak K f

theorem peak_subset (K : Set Space) (f : Space → ℝ) : peak K f ⊆ K := fun _ h => h.1

theorem peak_iff (hp : p ∈ peak S f) : q ∈ peak S f ↔ q ∈ S ∧ f q = f p := by
  constructor
  · exact fun hq => ⟨hq.1,(hp.2 _ hq.1).antisymm (hq.2 _ hp.1)⟩
  · exact fun hq => ⟨hq.1,fun _ h => (hp.2 _ h).trans_eq hq.2.symm⟩

theorem peak_value (hp : p ∈ peak S f) (hq : q ∈ peak S f) : f p = f q :=
  (peak_iff hq).mp hp |>.2

theorem segment_bound (hf : Aff f) (ha : f a ≤ x) (hb : f b ≤ x)
    (hp : p ∈ segment ℝ a b) : f p ≤ x := by
  obtain ⟨u,v,hu,hv,e,rfl⟩ := hp
  rw [hf _ _ _ _ e,smul_eq_mul,smul_eq_mul]
  linarith only [congrArg (fun t => t*x) e,mul_le_mul_of_nonneg_left ha hu,
    mul_le_mul_of_nonneg_left hb hv]

theorem peak_join (hf : Aff f) (ha : a ∈ peak S f) (hb : b ∈ peak T f) (hle : f b ≤ f a) :
    a ∈ peak (convexJoin ℝ S T) f := by
  refine ⟨subset_convexJoin_left ⟨b,hb.1⟩ ha.1,?_⟩
  intro p hp
  obtain ⟨c,hc,d,hd,he⟩ := mem_convexJoin.mp hp
  exact segment_bound hf (ha.2 _ hc) ((hb.2 _ hd).trans hle) he

theorem peak_strict (hf : Aff f) (ha : a ∈ peak S f) (hb : b ∈ peak T f) (hlt : f b < f a) :
    peak (convexJoin ℝ S T) f = peak S f := by
  ext p
  rw [peak_iff (peak_join hf ha hb hlt.le),peak_iff ha]
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨?_,he⟩
    obtain ⟨c,hc,d,hd,u,v,hu,hv,e,rfl⟩ := mem_convexJoin.mp hp
    rcases hv.eq_or_lt with k | k
    · rw [← k,show u = 1 by linarith,zero_smul,one_smul,add_zero]
      exact hc
    · rw [hf _ _ _ _ e,smul_eq_mul,smul_eq_mul] at he
      linarith only [he,congrArg (fun t => t*f a) e,
        mul_le_mul_of_nonneg_left (ha.2 _ hc) hu,
        mul_lt_mul_of_pos_left ((hb.2 _ hd).trans_lt hlt) k]
  · exact fun h => ⟨subset_convexJoin_left ⟨b,hb.1⟩ h.1,h.2⟩

theorem peak_tie (hf : Aff f) (ha : a ∈ peak S f) (hb : b ∈ peak T f) (ht : f a = f b) :
    peak (convexJoin ℝ S T) f = convexJoin ℝ (peak S f) (peak T f) := by
  ext p
  rw [peak_iff (peak_join hf ha hb ht.ge)]
  constructor
  · rintro ⟨hp,he⟩
    obtain ⟨c,hc,d,hd,u,v,hu,hv,e,rfl⟩ := mem_convexJoin.mp hp
    rcases hu.eq_or_lt with k | k
    · rw [← k,show v = 1 by linarith,zero_smul,one_smul,zero_add] at he ⊢
      exact subset_convexJoin_right ⟨a,ha⟩ ((peak_iff hb).mpr ⟨hd,he.trans ht⟩)
    rcases hv.eq_or_lt with l | l
    · rw [← l,show u = 1 by linarith,zero_smul,one_smul,add_zero] at he ⊢
      exact subset_convexJoin_left ⟨b,hb⟩ ((peak_iff ha).mpr ⟨hc,he⟩)
    rw [hf _ _ _ _ e,smul_eq_mul,smul_eq_mul] at he
    have hu' := mul_le_mul_of_nonneg_left (ha.2 _ hc) hu
    have hv' := mul_le_mul_of_nonneg_left ((hb.2 _ hd).trans_eq ht.symm) hv
    have hx : u*f a + v*f a = f a := by rw [← add_mul,e,one_mul]
    have h₁ : f c = f a := mul_left_cancel₀ k.ne'
      (by linarith only [hu',hv',he,hx] : u*f c = u*f a)
    have h₂ : f d = f a := mul_left_cancel₀ l.ne'
      (by linarith only [hu',hv',he,hx] : v*f d = v*f a)
    exact mem_convexJoin.mpr ⟨c,(peak_iff ha).mpr ⟨hc,h₁⟩,d,
      (peak_iff hb).mpr ⟨hd,h₂.trans ht⟩,u,v,hu,hv,e,rfl⟩
  · intro hp
    obtain ⟨c,hc,d,hd,hs⟩ := mem_convexJoin.mp hp
    refine ⟨mem_convexJoin.mpr ⟨_,hc.1,_,hd.1,hs⟩,?_⟩
    obtain ⟨u,v,_,_,e,rfl⟩ := hs
    rw [hf _ _ _ _ e,peak_value hc ha,peak_value hd hb,← ht,← add_smul,e,one_smul]

theorem Aff.additive (hf : Aff f) (p q : Space) : f (p+q) = f p + f q - f 0 := by
  have h := hf p q (1/2) (1/2) (by norm_num)
  rw [← smul_add] at h
  have ht := hf (p+q) 0 (1/2) (1/2) (by norm_num)
  rw [smul_zero,add_zero,h] at ht
  simp only [smul_eq_mul] at ht
  linarith

theorem Aff.scaling (hf : Aff f) (p : Space) (t : ℝ) :
    f (t • p) = t*f p + (1-t)*f 0 := by
  simpa only [smul_zero,add_zero,smul_eq_mul] using hf p 0 t (1-t) (by ring)

theorem Aff.layers (hf : Aff f) :
    ∃ (n : Point) (k c : ℝ), ∀ (p : Point) (z : ℝ), f (lift z p) = dot n p + k*z + c := by
  let a : Space := ((1,0),0)
  let b : Space := ((0,1),0)
  let d : Space := ((0,0),1)
  refine ⟨(f a-f 0,f b-f 0),f d-f 0,f 0,?_⟩
  intro p z
  have he : lift z p = p.1 • a + p.2 • b + z • d := by ext <;> simp [lift,a,b,d]
  rw [he,hf.additive,hf.additive,hf.scaling,hf.scaling,hf.scaling]
  simp only [dot]
  ring

end Prismatoid.Solid

