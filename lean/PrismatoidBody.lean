import PrismatoidCollar

/-!
The planar image of each physical facet is a compact convex
body with nonempty interior. The dimension assertion follows from
the isometry on that facet, without any simple-position condition.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Disks Directions

variable {W K : Set Space} {f : Space → ℝ} {F : Space → Point} {S : Set Point}

theorem Aff.continuous_real (hf : Aff f) : Continuous f := by
  obtain ⟨n,k,c,he⟩ := hf.layers
  have ht : f = fun p : Space => dot n p.1 + k*p.2 + c := by
    funext p
    exact he p.1 p.2
  rw [ht]
  unfold dot
  fun_prop

theorem Aff.continuous_point (hf : Aff F) : Continuous F := by
  have h₁ : Aff (Prod.fst : Point → ℝ) := fun _ _ _ _ _ => rfl
  have h₂ : Aff (Prod.snd : Point → ℝ) := fun _ _ _ _ _ => rfl
  exact (h₁.comp hf).continuous_real.prodMk (h₂.comp hf).continuous_real

theorem Facet.nonempty (he : Facet K W) : W.Nonempty := by
  by_contra hn
  exact he.1 (by rw [Set.not_nonempty_iff_eq_empty.mp hn]; exact thin_empty)

theorem Facet.compact (he : Facet K W) (hc : IsCompact K) : IsCompact W := by
  obtain ⟨_,_,g,hg,rfl⟩ := he
  have h : peak K g = K ∩ ⋂ q ∈ K, {p | g q ≤ g p} := by ext; simp [peak]
  rw [h]
  exact hc.inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const hg.continuous_real)

theorem Facet.convex (he : Facet K W) (hc : Convex ℝ K) : Convex ℝ W := by
  obtain ⟨_,_,g,hg,rfl⟩ := he
  rintro a ⟨ha,h₁⟩ b ⟨hb,h₂⟩ u v hu hv e
  refine ⟨hc ha hb hu hv e,fun q hq => ?_⟩
  rw [hg _ _ _ _ e,smul_eq_mul,smul_eq_mul]
  linarith only [congrArg (fun t => t*g q) e,mul_le_mul_of_nonneg_left (h₁ _ hq) hu,
    mul_le_mul_of_nonneg_left (h₂ _ hq) hv]

theorem thin_if_not_full (hc : IsCompact S) (hv : Convex ℝ S) (hn : S.Nonempty) (hw : ¬Full S) :
    ∃ a ∈ S, ∃ b ∈ S, S ⊆ segment ℝ a b := by
  unfold Full at hw
  push Not at hw
  obtain ⟨x,hx⟩ := hw
  have hs (p) (hp : p ∈ S) : Supports S x p := ⟨hp,hx p hp⟩
  have h : Continuous (tangent x) := by unfold tangent proj; fun_prop
  obtain ⟨a,ha,hl⟩ := hc.exists_isMinOn hn h.continuousOn
  obtain ⟨b,hb,hr⟩ := hc.exists_isMaxOn hn h.continuousOn
  have h₁ : Incoming S x a := ⟨hs _ ha,fun _ hp => hl hp.1⟩
  have h₂ : Outgoing S x b := ⟨hs _ hb,fun _ hp => hr hp.1⟩
  exact ⟨a,ha,b,hb,fun p hp => (exposed_segment hv h₁ h₂).mp (hs p hp)⟩

theorem Facet.image_body (he : Facet K W) (hc : IsCompact K) (hv : Convex ℝ K)
    (hf : Aff F) (hr : Rigid F W) : Body (F '' W) := by
  have hc' := (he.compact hc).image hf.continuous_point
  have hv' := hf.convex_image (he.convex hv)
  refine ⟨hv',hc',full_inside hv' ?_⟩
  by_contra hw
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,h⟩ := thin_if_not_full hc' hv' (he.nonempty.image _) hw
  apply he.1
  rw [← hf.segment] at h
  refine ⟨a,b,?_⟩
  intro p hp
  obtain ⟨q,hq,hq'⟩ := h (mem_image_of_mem _ hp)
  rwa [← hr.inj ((he.convex hv).segment_subset ha hb hq) hp hq']

theorem hull_compact {B A : Set Point} (hb : IsCompact B) (ha : IsCompact A) (h : ℝ) :
    IsCompact (hull B A h) := compact_join (compact_layer hb _) (compact_layer ha _)

theorem hull_convex {B A : Set Point} (hb : Convex ℝ B) (ha : Convex ℝ A) (h : ℝ) :
    Convex ℝ (hull B A h) := (convex_layer hb _).convexJoin (convex_layer ha _)

end Prismatoid.Solid

