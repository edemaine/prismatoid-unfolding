import PrismatoidAffine

/-!
Three coordinates for one facet. The first two are its developed
planar coordinates. The last is the signed slack of a supporting
inequality. They define an affine bijection on the entire ambient
space, even though rigidity was assumed only on the closed facet.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {K W : Set Space} {F : Space → Point} {p : Space}

structure SupportPlane (K W : Set Space) (g : Space → ℝ) : Prop where
  aff : Aff g
  nn : ∀ ⦃p⦄, p ∈ K → 0 ≤ g p
  zero : ∀ ⦃p⦄, p ∈ W ↔ p ∈ K ∧ g p = 0
  pos : ∃ p ∈ K, 0 < g p

theorem support_of_peak {f : Space → ℝ} (hf : Aff f)
    (hp : p ∈ peak K f) (hn : peak K f ≠ K) : ∃ g, SupportPlane K (peak K f) g := by
  refine ⟨fun q => f p-f q,⟨?_,fun _ h => sub_nonneg.mpr (hp.2 _ h),?_,?_⟩⟩
  · intro a b u v e
    simp only [hf _ _ _ _ e,smul_eq_mul]
    linarith only [congrArg (fun r => r*f p) e]
  · intro q
    simp only [peak_iff hp,sub_eq_zero,eq_comm (a := f p)]
  · obtain ⟨q,hq,hq'⟩ := Set.not_subset.mp (mt (Set.Subset.antisymm (peak_subset K f)) hn)
    exact ⟨q,hq,sub_pos.mpr ((hp.2 _ hq).lt_of_ne (fun h => hq' ((peak_iff hp).mpr ⟨hq,h⟩)))⟩

theorem Facet.support (he : Facet K W) : ∃ g, SupportPlane K W g := by
  obtain ⟨p,hp⟩ := he.nonempty
  obtain ⟨_,hn,f,hf,rfl⟩ := he
  exact support_of_peak hf hp hn

structure Panel (K W : Set Space) (F : Space → Point) where
  facet : Facet K W
  g : Space → ℝ
  side : SupportPlane K W g
  aff : Aff F
  rigid : Rigid F W
  body : Disks.Body (F '' W)

theorem Facet.panel (he : Facet K W) (hk : IsCompact K) (hc : Convex ℝ K)
    (hf : Aff F) (hr : Rigid F W) : Nonempty (Panel K W F) := by
  obtain ⟨g,hs⟩ := he.support
  exact ⟨⟨he,g,hs,hf,hr,he.image_body hk hc hf hr⟩⟩

namespace Panel

variable (P : Panel K W F)

def coords (p : Space) : Space := (F p,P.g p)

theorem coords_aff : Aff P.coords := by
  intro a b u v e
  exact Prod.ext (P.aff _ _ _ _ e) (P.side.aff _ _ _ _ e)

theorem zero_level (x : Point) : ∃ p, P.coords p = (x,0) := by
  obtain ⟨o,ho⟩ := P.body.inside
  obtain ⟨t,ht,h,_⟩ := Aff.small ho x x
  obtain ⟨a,ha,rfl⟩ := interior_subset ho
  obtain ⟨b,hb,hb'⟩ := h
  refine ⟨a+t⁻¹ • (b-a),?_⟩
  rw [P.coords_aff.step]
  change (F a,P.g a) + t⁻¹ • ((F b,P.g b)-(F a,P.g a)) = (x,0)
  rw [(P.side.zero.mp ha).2,(P.side.zero.mp hb).2,hb']
  ext <;> simp [ht.ne']

theorem bijective : Function.Bijective P.coords := by
  apply P.coords_aff.bijective
  rintro ⟨x,z⟩
  obtain ⟨w,_,hw⟩ := P.side.pos
  obtain ⟨a,ha⟩ := P.zero_level x
  obtain ⟨b,hb⟩ := P.zero_level (F w)
  refine ⟨a+(b+(z/P.g w) • (w-b))-b,?_⟩
  have hs (p q : Space) : P.coords (p-q) = P.coords p-P.coords q+P.coords 0 := by
    have h := P.coords_aff.translate (p-q) q
    rw [sub_add_cancel] at h
    rw [h]
    abel
  rw [hs,P.coords_aff.translate,P.coords_aff.step,ha,hb]
  change ((x,0)+((F w,0)+(z/P.g w) • ((F w,P.g w)-(F w,0)))-P.coords 0)
    -(F w,0)+P.coords 0 = (x,z)
  ext <;> simp [div_mul_cancel₀ _ hw.ne'] <;> ring

def frame : Space ≃ Space := Equiv.ofBijective P.coords P.bijective

theorem frame_aff : Aff P.frame.symm :=
  P.coords_aff.inverse P.frame.symm_apply_apply P.frame.apply_symm_apply

def back (x : Point) : Space := P.frame.symm (x,0)

theorem back_aff : Aff P.back := P.frame_aff.comp (lift_aff 0)

theorem coords_back (x : Point) : P.coords (P.back x) = (x,0) :=
  P.frame.apply_symm_apply _

theorem project (x : Point) : F (P.back x) = x := congrArg Prod.fst (P.coords_back x)

theorem level (x : Point) : P.g (P.back x) = 0 := congrArg Prod.snd (P.coords_back x)

theorem unproject (h : P.g p = 0) : P.back (F p) = p := by
  apply P.bijective.1
  rw [P.coords_back,coords,h]

theorem back_on (hp : p ∈ W) : P.back (F p) = p := P.unproject (P.side.zero.mp hp).2

theorem preimage : F '' W = P.back ⁻¹' K := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [mem_preimage,P.back_on hp]
    exact (P.side.zero.mp hp).1
  · exact fun h => ⟨_,P.side.zero.mpr ⟨h,P.level x⟩,P.project x⟩

end Panel

end Prismatoid.Solid

