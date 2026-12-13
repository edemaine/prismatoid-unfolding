import PrismatoidThinChart
import PrismatoidLidless
import PrismatoidLayout

/-!
The base and side walls are precisely the facets for a point or
segment as the upper cap. Transfer their layout back to the input.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Motion Circular Directions

variable {A B : Set Point} {h : ℝ} {p : Space} {c : Chart} {i : FaceId}

namespace Chart

theorem thin_end (ha : ¬Full c.A) (h : ℝ) : Thin (c.source h .lid) := by
  obtain ⟨x,hx,he⟩ := thin_support ha
  have ht : c.A = segment ℝ (before c.s c.ℓ x) (Assembly.afterVertex c.s c.ℓ x) :=
    he.symm.trans (Set.ext fun _ => c.cap.face hx)
  exact flat_layer h ht

theorem side_catalog (ha : ¬Full c.A) (hh : 0 < h) :
    Catalog (hull c.B c.A h) (Plan.sideLabel c) (c.source h) := by
  refine ⟨fun _ hi => c.facet_of_present hh hi.1 (fun e => (hi.2 e).elim),?_⟩
  intro S hs
  obtain ⟨i,hi,rfl⟩ := c.enumerate hh hs
  have hn : i ≠ .lid := fun e => hs.1 (e.symm ▸ thin_end ha h)
  exact ⟨i,⟨⟨hi,hn⟩,rfl⟩,fun _ hj => c.injective hh hj.1.1 hi hj.2⟩

theorem side_boundary (ha : ¬Full c.A) (hh : 0 < h)
    (hi : (interior (hull c.B c.A h)).Nonempty) :
    (⋃ i ∈ {i | Plan.sideLabel c i}, c.source h i) = frontier (hull c.B c.A h) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
    exact ((side_catalog ha hh).facets hi).frontier hp
  intro hp
  obtain ⟨i,hi,hp'⟩ := c.boundary_member hi hp
  by_cases hn : i = .lid
  · subst i
    obtain ⟨x,hx,he⟩ := thin_support ha
    obtain ⟨y,hy,hw⟩ := c.event_after hx
    obtain ⟨b,hb⟩ := c.base_pt x
    obtain ⟨a,he',rfl⟩ := hp'
    have hs : Supports c.A x a := show a ∈ exposed c.A x by rwa [he]
    refine mem_iUnion₂.mpr ⟨c.label y,⟨c.genuine hy,?_⟩,?_⟩
    · unfold label
      split <;> simp
    rw [c.label_source]
    exact hw h (wall_high hb hs h)
  exact mem_iUnion₂.mpr ⟨_,⟨hi,hn⟩,hp'⟩

end Chart

namespace Motion

def spatial (m : Motion) : Space ≃ₜ Space :=
  let e : Space ≃ Space := Equiv.ofBijective _ ⟨m.over_inj,m.over_onto⟩
  ⟨e,m.over_aff.continuous_space,(m.over_aff.inverse e.left_inv e.right_inv).continuous_space⟩

variable (m : Motion) {K : Set Space} {I : Type*} {valid : I → Prop}
  {V : I → Set Space} {R : I → I → Prop} {r : I} {F : I → Space → Point}

theorem layout_pull (M : Layout K valid V R r F) :
    Layout (m.over ⁻¹' K) valid (fun i => m.over ⁻¹' V i) R r (fun i => F i ∘ m.over) := by
  refine ⟨m.spatial.isCompact_preimage.mpr M.compact,m.over_aff.convex_preimage M.convex,?_,
    M.tree,M.faces.pull m.over_aff m.over_inj m.over_onto,?_,m.embedded_pull M.embedded⟩
  · change (interior (m.spatial ⁻¹' K)).Nonempty
    rw [← m.spatial.preimage_interior]
    exact M.inside.preimage m.spatial.surjective
  · rw [← frontier_preimage,← M.boundary]
    simp only [preimage_iUnion]

end Motion

/-- Use one choice of hinges at all heights even if there is no lid. -/
theorem open_layout (hb : Footprint B) (ha : CapSet A) (ht : ¬Full A) :
    ∃ (valid : FaceId → Prop) (V : FaceId → Set Space) (R : FaceId → FaceId → Prop),
      ∀ h : ℝ, 0 < h → (interior (hull B A h)).Nonempty →
        ∃ F : FaceId → Space → Point, Layout (hull B A h) valid
          (fun i => stretch h '' V i) R .base F := by
  obtain ⟨m,c,eb,ea,hs,⟨w⟩⟩ := hb.flat_chart ha ht
  refine ⟨Plan.sideLabel c,fun i => m.over ⁻¹' c.source 1 i,w.sideParent,?_⟩
  intro h hh hi
  have inside : (interior (hull c.B c.A h)).Nonempty := by
    rw [← eb,← ea,← m.hull_image]
    change (interior (m.spatial '' hull B A h)).Nonempty
    rw [← m.spatial.image_interior]
    exact hi.image _
  have M : Layout (hull c.B c.A h) (Plan.sideLabel c) (c.source h) w.sideParent
      .base (w.placeMap h) :=
    ⟨hull_compact c.base.compact (Polygon.compact _ _) h,
      hull_convex c.base.convex (Polygon.convex _ _) h,inside,w.side_tree,
      Chart.side_catalog hs hh,Chart.side_boundary hs hh inside,w.side_embedded hh⟩
  refine ⟨fun i => w.placeMap h i ∘ m.over,?_⟩
  simp only [stretch_pull,stretch_source]
  have M' := m.layout_pull M
  rw [← eb,← ea,m.hull_preimage] at M'
  exact M'

end Prismatoid

