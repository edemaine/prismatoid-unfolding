import PrismatoidCapTree

/-!
Change of coordinates for the physical net. Incidences, affine
isometries and the exact equivalence relation on all face points
are transported to the input coordinates.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

namespace Solid

variable {f : Space → Space} {S K : Set Space}

theorem Thin.image (h : Thin S) (hf : Aff f) : Thin (f '' S) := by
  obtain ⟨p,q,h⟩ := h
  exact ⟨f p,f q,by rw [← hf.segment]; exact image_mono h⟩

theorem EdgeSegment.image (h : EdgeSegment S) (hf : Aff f) (hi : Function.Injective f) :
    EdgeSegment (f '' S) := by
  obtain ⟨p,q,hn,rfl⟩ := h
  exact ⟨_,_,mt (@hi p q) hn,hf.segment _ _⟩

theorem edge_preimage (hf : Aff f) (hi : Function.Injective f) (ho : Function.Surjective f) :
    EdgeSegment (f ⁻¹' S) ↔ EdgeSegment S := by
  constructor
  · intro h
    simpa only [image_preimage_eq _ ho] using h.image hf hi
  · rintro ⟨p,q,hn,rfl⟩
    obtain ⟨p,rfl⟩ := ho p
    obtain ⟨q,rfl⟩ := ho q
    rw [← hf.segment,preimage_image_eq _ hi]
    exact ⟨_,_,fun e => hn (congrArg f e),rfl⟩

theorem peak_preimage (ho : Function.Surjective f) (K : Set Space) (g : Space → ℝ) :
    f ⁻¹' peak K g = peak (f ⁻¹' K) (g ∘ f) := by
  ext p
  constructor
  · exact fun h => ⟨h.1,fun _ hq => h.2 _ hq⟩
  · rintro ⟨h,h'⟩
    refine ⟨h,fun q hq => ?_⟩
    obtain ⟨b,rfl⟩ := ho q
    exact h' b hq

theorem Facet.pull (h : Facet K S) (hf : Aff f) (ho : Function.Surjective f) :
    Facet (f ⁻¹' K) (f ⁻¹' S) := by
  obtain ⟨hn,he,g,hg,rfl⟩ := h
  refine ⟨?_,fun h => he (Set.preimage_injective.mpr ho h),g ∘ f,hg.comp hf,peak_preimage ho _ _⟩
  intro ht
  exact hn (by simpa only [image_preimage_eq _ ho] using ht.image hf)

theorem facet_preimage (hf : Aff f) (hi : Function.Injective f) (ho : Function.Surjective f) :
    Facet (f ⁻¹' K) (f ⁻¹' S) ↔ Facet K S := by
  refine ⟨fun h => ?_,fun h => h.pull hf ho⟩
  have hl := Function.leftInverse_invFun hi
  have hr := Function.rightInverse_invFun ho
  have h' := h.pull (hf.inverse hl hr) hl.surjective
  have he (T : Set Space) : Function.invFun f ⁻¹' (f ⁻¹' T) = T := by
    ext p
    rw [mem_preimage,mem_preimage,hr p]
  rwa [he,he] at h'

variable {I : Type*} {i j : I} {valid : I → Prop} {R : I → I → Prop} {V : I → Set Space}
  {F : I → Space → Point}

theorem Catalog.pull (h : Catalog K valid V) (hf : Aff f) (hi : Function.Injective f)
    (ho : Function.Surjective f) :
    Catalog (f ⁻¹' K) valid (fun i => f ⁻¹' V i) := by
  refine ⟨fun _ hv => (h.facets hv).pull hf ho,?_⟩
  intro S hS
  have ht : Facet K (f '' S) := by
    rw [← facet_preimage hf hi ho,preimage_image_eq _ hi]
    exact hS
  obtain ⟨i,⟨hv,he⟩,hu⟩ := h.covers _ ht
  refine ⟨i,⟨hv,by rw [he,preimage_image_eq _ hi]⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  apply hu
  exact ⟨hj,by rw [← hj',image_preimage_eq _ ho]⟩

theorem linked_preimage (f : Space → Space) (p : Space) :
    Linked (fun i => f ⁻¹' V i) R p i j ↔ Linked V R (f p) i j := Iff.rfl

end Solid

namespace Motion

variable {I : Type*} {i j : I} {valid : I → Prop} {R : I → I → Prop} {V : I → Set Space}
  {F : I → Space → Point} {B A : Set Point} {h : ℝ} (m : Motion)

theorem embedded_pull (he : Embedded valid V R F) :
    Embedded valid (fun i => m.over ⁻¹' V i) R (fun i => F i ∘ m.over) := by
  constructor
  · intro i hi
    obtain ⟨ha,hr⟩ := he.rigid hi
    refine ⟨ha.comp m.over_aff,?_⟩
    intro p hp q hq
    rw [Function.comp_apply,Function.comp_apply,hr _ hp _ hq,m.over_sq]
  · intro j i hr
    obtain ⟨he,hf⟩ := he.uncut hr
    exact ⟨(edge_preimage m.over_aff m.over_inj m.over_onto).mpr he,fun _ hp => hf hp⟩
  · intro i j hi hj p q hp hq
    rw [Function.comp_apply,Function.comp_apply,he.exact_contact hi hj hp hq,
      m.over_inj.eq_iff,linked_preimage]

theorem net_pull (he : PetalNet (m.f '' B) (m.f '' A) h valid V R i j F) :
    PetalNet B A h valid (fun i => m.over ⁻¹' V i) R i j (fun i => F i ∘ m.over) := by
  have hc := he.catalog.pull m.over_aff m.over_inj m.over_onto
  rw [m.hull_preimage] at hc
  refine ⟨hc,by rw [he.lower,m.layer_preimage],by rw [he.upper,m.layer_preimage],?_,
    m.embedded_pull he.embedded⟩
  intro k hk
  rw [← preimage_inter,edge_preimage m.over_aff m.over_inj m.over_onto]
  exact he.kept hk

end Motion

end Prismatoid

