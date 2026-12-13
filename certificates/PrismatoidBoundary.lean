import PrismatoidFrontier

/-!
Every point on the topological boundary belongs to a listed
facet. This also treats planes touching only at an edge or vertex.
For a supporting direction in a gap its entire wall is a subset
of the next genuine wall.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Directions Disks

namespace Chart

variable (c : Chart) {x h : ℝ} {p : Space}

theorem event_after (hx : x ∈ Ioc 0 (2*π)) :
    ∃ y, c.event y ∧ ∀ h : ℝ, wall c.B c.A h x ⊆ wall c.B c.A h y := by
  by_cases he : x ∈ c.t ∨ x ∈ c.s
  · exact ⟨x,⟨hx,he⟩,fun _ => Set.Subset.rfl⟩
  push Not at he
  have hx' : x ∈ Ioo 0 (2*π) :=
    ⟨hx.1,hx.2.lt_of_ne fun e => he.1 (e.symm ▸ c.base.list.stop)⟩
  obtain ⟨L,R,h₁,hx₁⟩ := c.base.list.pair hx' he.1
  obtain ⟨M,N,h₂,hx₂⟩ := (closed_ok c.cap).pair hx' (mt (in_closed hx').mp he.2)
  obtain ⟨b,hb⟩ := c.base.pivot _ _ h₁
  have ha := cycle_pivot c.cap h₂
  let y := min R N
  have h₃ : x < y := lt_min hx₁.2 hx₂.2
  have h₄ : y ≤ R := min_le_left _ _
  have h₅ : y ≤ N := min_le_right _ _
  refine ⟨y,⟨⟨hx.1.trans h₃,h₄.trans (c.base.list.range _ h₁.right).2⟩,?_⟩,?_⟩
  · rcases le_total R N with h | h
    · exact Or.inl (by rw [show y = R from min_eq_left h]; exact h₁.right)
    · rw [show y = N from min_eq_right h]
      have h' := h₂.right
      simp only [closed,Finset.mem_insert] at h'
      rcases h' with h' | h' | h'
      · exact ((hx.1.trans hx₂.2).ne' h').elim
      · exact Or.inl (h'.symm ▸ c.base.list.stop)
      · exact Or.inr h'
  · intro h p hp
    obtain ⟨d,a,hd,ha',he⟩ := mem_wall.mp hp
    rw [(hb.inside x hx₁ d).mp hd,(ha.inside x hx₂ a).mp ha'] at he
    exact mem_wall.mpr ⟨_,_,hb.all _ ⟨hx₁.1.le.trans h₃.le,h₄⟩,
      ha.all _ ⟨hx₂.1.le.trans h₃.le,h₅⟩,he⟩

theorem boundary_member (hi : (interior (hull c.B c.A h)).Nonempty) (hp : p ∈ frontier (hull c.B c.A h)) :
    ∃ i, c.valid i ∧ p ∈ c.source h i := by
  have hc : IsClosed (hull c.B c.A h) := (hull_compact c.base.compact (Polygon.compact _ _) h).isClosed
  obtain ⟨f,hf,hp',hn⟩ := has_support (hull_convex c.base.convex (Polygon.convex c.s c.ℓ) h) hc hi hp
  change p ∈ peak (hull c.B c.A h) f at hp'
  obtain ⟨n,k,d,he⟩ := hf.layers
  let g (z : ℝ) := k*z+d
  by_cases h₀ : n = 0
  · have h₁ : ∀ p z, f (Solid.lift z p) = g z := fun p z => by simp [he,h₀,dot,g]
    rcases peak_cap_cases hf h₁ c.base.exists_pt (show c.A.Nonempty from ⟨0,c.start_A.1⟩) h
      with h' | h' | h'
    · rw [h'] at hp'; exact ⟨.base,trivial,hp'⟩
    · rw [h'] at hp'; exact ⟨.lid,trivial,hp'⟩
    · exact (hn h').elim
  obtain ⟨x,hx,r,hr,rfl⟩ := polar_exists h₀
  have h₁ : ∀ p z, f (Solid.lift z p) = r*proj x p + g z := by
    intro p z
    rw [he,dot_proj,add_assoc]
  obtain ⟨b,hb⟩ := c.base_pt x
  obtain ⟨a,ha⟩ := c.upper_pt x
  rcases peak_side_cases hf h₁ hr hb ha h with h' | h' | h'
  · rw [h'] at hp'
    obtain ⟨b,hb,rfl⟩ := hp'
    exact ⟨.base,trivial,⟨_,hb.1,rfl⟩⟩
  · rw [h'] at hp'
    obtain ⟨y,hy,hw⟩ := c.event_after hx
    exact ⟨_,c.genuine hy,by rw [c.label_source]; exact hw _ hp'⟩
  · rw [h'] at hp'
    obtain ⟨a,ha,rfl⟩ := hp'
    exact ⟨.lid,trivial,⟨_,ha.1,rfl⟩⟩

end Chart

namespace Solid

variable {B A : Set Point} {h : ℝ} {p : Space}

theorem boundary_facet (hb : Footprint B) (ha : Footprint A) (hh : 0 < h)
    (hp : p ∈ frontier (hull B A h)) : ∃ S, Facet (hull B A h) S ∧ p ∈ S := by
  obtain ⟨m,c,hb',ha',hf,_⟩ := hb.normalize ha
  have he : m.over ⁻¹' hull c.B c.A h = hull B A h := by
    rw [← hb',← ha',m.hull_preimage]
  have hp' : m.over p ∈ frontier (hull c.B c.A h) := by
    change p ∈ m.over ⁻¹' frontier (hull c.B c.A h)
    rwa [frontier_preimage,he]
  have inside : (interior (hull c.B c.A h)).Nonempty :=
    hull_inside (full_inside c.base.convex c.base.full) (full_inside (Polygon.convex _ _) hf) hh
  obtain ⟨i,hi,hp'⟩ := c.boundary_member inside hp'
  have hf := (c.facet_of_valid hh hf hi).pull m.over_aff m.over_onto
  rw [he] at hf
  exact ⟨_,hf,hp'⟩

theorem Catalog.boundary {I : Type*} {valid : I → Prop} {V : I → Set Space}
    (hc : Catalog (hull B A h) valid V) (hb : Footprint B) (ha : Footprint A) (hh : 0 < h) :
    (⋃ i ∈ {i | valid i}, V i) = frontier (hull B A h) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
    exact (hc.facets hi).frontier hp
  · intro hp
    obtain ⟨S,hs,hp⟩ := boundary_facet hb ha hh hp
    obtain ⟨i,⟨hi,rfl⟩,_⟩ := hc.covers S hs
    exact mem_iUnion₂.mpr ⟨i,hi,hp⟩

end Solid

end Prismatoid

