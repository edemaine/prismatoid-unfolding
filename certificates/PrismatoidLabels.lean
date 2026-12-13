import PrismatoidFacets

/-!
The labels used by the tree correspond bijectively to the facets
of the physical hull at every positive height. Each side normal
is represented once on the half-open angular interval.
-/

noncomputable section

namespace Prismatoid.Chart

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Assembly

variable (c : Chart) {x y h : ℝ} {i j : FaceId} {S : Set Space}

def event (x : ℝ) := x ∈ Ioc 0 (2*π) ∧ (x ∈ c.t ∨ x ∈ c.s)
def label (x : ℝ) := if x ∈ c.t then FaceId.bottom (normal x) else FaceId.upper x

theorem base_only (hx : x ∈ Ioc 0 (2*π)) (hn : x ∉ c.t) :
    ∃ b, ∀ p, Supports c.B x p ↔ p = b := by
  have ht := hx.2.lt_of_ne fun e => hn (e.symm ▸ c.base.list.stop)
  obtain ⟨L,R,hg,h⟩ := c.base.list.pair ⟨hx.1,ht⟩ hn
  obtain ⟨b,hb⟩ := c.base.pivot _ _ hg
  exact ⟨_,hb.inside x h⟩

theorem upper_only (hx : x ∈ Ioc 0 (2*π)) (hn : x ∉ c.s) :
    ∀ p, Supports c.A x p ↔ p = before c.s c.ℓ x := by
  intro p
  exact ⟨fun hp => c.cap.unique hx hn hp,fun he => he.symm ▸ (c.cap.incoming hx).1⟩

theorem base_directions : directions c.B := by
  intro x hx
  by_cases he : x ∈ c.t
  · obtain ⟨_,_,hb,hb',_⟩ := (c.base.edge x he).endpoints
    exact ⟨_,_,hb,hb'⟩
  obtain ⟨b,hb⟩ := c.base_only hx he
  have hw := (hb b).mpr rfl
  exact ⟨b,b,⟨hw,fun p hp => by rw [(hb _).mp hp]⟩,⟨hw,fun p hp => by rw [(hb _).mp hp]⟩⟩

theorem upper_directions : directions c.A := by
  intro x hx
  refine ⟨_,afterVertex c.s c.ℓ x,c.cap.incoming hx,?_⟩
  rcases hx.2.eq_or_lt with e | e
  · rw [e]; exact c.cap.outgoing_seam
  · exact c.cap.outgoing ⟨hx.1.le,e⟩

theorem wall_event (hh : 0 < h) (hx : x ∈ Ioc 0 (2*π)) :
    Facet (hull c.B c.A h) (wall c.B c.A h x) ↔ c.event x := by
  constructor
  · intro hf
    refine ⟨hx,?_⟩
    by_contra! hn
    obtain ⟨b,hb⟩ := c.base_only hx hn.1
    apply hf.1
    rw [single_wall hb (c.upper_only hx hn.2)]
    exact thin_segment _ _
  · intro he
    obtain ⟨b,hb⟩ := c.base_pt x
    obtain ⟨a,ha⟩ := c.upper_pt x
    apply wall_facet hh c.base.full hb ha
    rcases he.2 with hl | hr
    · exact thick_wall_low hh (c.base.edge x hl) ha
    · exact thick_wall_high hh (cycle_edge c.cap hr) hb

theorem genuine (he : c.event x) : c.valid (c.label x) := by
  rw [label]
  split
  · rename_i hx; exact ⟨x,hx,rfl⟩
  · rename_i hx; exact ⟨he.2.resolve_left hx,hx⟩

theorem label_source (h x : ℝ) : c.source h (c.label x) = wall c.B c.A h x := by
  rw [label]
  split
  · rename_i hx; exact c.source_bottom h hx
  · rfl

theorem label_cases (hi : c.valid i) :
    i = .base ∨ i = .lid ∨ ∃ x, c.event x ∧ i = c.label x := by
  cases i with
  | base => exact Or.inl rfl
  | lid => exact Or.inr (Or.inl rfl)
  | upper x =>
    refine Or.inr (Or.inr ⟨x,⟨Reversal.full c.cap hi.1,Or.inr hi.1⟩,?_⟩)
    rw [label,ite_eq_right hi.2]
  | bottom n =>
    obtain ⟨x,hx,rfl⟩ := hi
    obtain ⟨hl,hr⟩ := c.base.list.range x hx
    right; right
    rcases hl.eq_or_lt with e | e
    · refine ⟨2*π,⟨⟨two_pi_pos,le_rfl⟩,Or.inl c.base.list.stop⟩,?_⟩
      rw [label,ite_eq_left c.base.list.stop,normal_end,e]
    · exact ⟨x,⟨⟨e,hr⟩,Or.inl hx⟩,by rw [label,ite_eq_left hx]⟩

theorem facet_of_present (hh : 0 < h) (hi : c.valid i) (ha : i = .lid → Full c.A) :
    Facet (hull c.B c.A h) (c.source h i) := by
  rcases c.label_cases hi with rfl | rfl | ⟨x,hx,rfl⟩
  · exact base_facet hh c.base.full ⟨_,c.start_A.1⟩
  · exact lid_facet hh c.base.exists_pt (ha rfl)
  rw [c.label_source]
  exact (c.wall_event hh hx.1).mpr hx

theorem facet_of_valid (hh : 0 < h) (ha : Full c.A) (hi : c.valid i) :
    Facet (hull c.B c.A h) (c.source h i) := c.facet_of_present hh hi (fun _ => ha)

theorem enumerate (hh : 0 < h) (hf : Facet (hull c.B c.A h) S) :
    ∃ i, c.valid i ∧ c.source h i = S := by
  rcases facet_cases c.base_directions c.upper_directions c.base.convex (Polygon.convex _ _) hf
    with rfl | rfl | ⟨x,hx,rfl⟩
  · exact ⟨.base,trivial,rfl⟩
  · exact ⟨.lid,trivial,rfl⟩
  · exact ⟨_,c.genuine ((c.wall_event hh hx).mp hf),c.label_source _ _⟩

theorem distinct_caps (hh : 0 < h) : layer c.B 0 ≠ layer c.A h := by
  intro he
  have ht : Solid.lift h 0 ∈ layer c.B 0 := he.symm ▸ (show Solid.lift h 0 ∈ layer c.A h from
    ⟨_,c.start_A.1,rfl⟩)
  exact hh.ne' (layer_mem.mp ht).2

theorem distinct_low (hh : 0 < h) (x : ℝ) : wall c.B c.A h x ≠ layer c.B 0 := by
  intro he
  obtain ⟨_,hb⟩ := c.base_pt x
  obtain ⟨_,ha⟩ := c.upper_pt x
  have hp := wall_high hb ha h
  rw [he] at hp
  exact hh.ne' (layer_mem.mp hp).2

theorem distinct_high (hh : 0 < h) (x : ℝ) : wall c.B c.A h x ≠ layer c.A h := by
  intro he
  obtain ⟨_,hb⟩ := c.base_pt x
  obtain ⟨_,ha⟩ := c.upper_pt x
  have hp := wall_low hb ha h
  rw [he] at hp
  exact hh.ne (layer_mem.mp hp).2

theorem wall_unique (hh : 0 < h) (hx : c.event x) (hy : c.event y)
    (he : wall c.B c.A h x = wall c.B c.A h y) : x = y := by
  have hn : normal x = normal y := by
    rcases hx.2 with h₁ | h₁
    · obtain ⟨_,ha⟩ := c.upper_pt x
      exact same_wall_low hh c.base.full (c.base.edge _ h₁) ha he.subset
    · obtain ⟨_,hb⟩ := c.base_pt x
      exact same_wall_high hh c.base.full (cycle_edge c.cap h₁) hb he.subset
  exact normal_unique hn (by linarith [hx.1.1,hy.1.2]) (by linarith [hx.1.2,hy.1.1])

theorem injective (hh : 0 < h) (hi : c.valid i) (hj : c.valid j)
    (he : c.source h i = c.source h j) : i = j := by
  rcases c.label_cases hi with rfl | rfl | ⟨x,hx,rfl⟩ <;>
    rcases c.label_cases hj with rfl | rfl | ⟨y,hy,rfl⟩
  · rfl
  · exact (c.distinct_caps hh he).elim
  · rw [c.label_source] at he; exact (c.distinct_low hh y he.symm).elim
  · exact (c.distinct_caps hh he.symm).elim
  · rfl
  · rw [c.label_source] at he; exact (c.distinct_high hh y he.symm).elim
  · rw [c.label_source] at he; exact (c.distinct_low hh x he).elim
  · rw [c.label_source] at he; exact (c.distinct_high hh x he).elim
  · rw [c.label_source,c.label_source] at he
    rw [c.wall_unique hh hx hy he]

theorem facet_iff (hh : 0 < h) (ha : Full c.A) :
    Facet (hull c.B c.A h) S ↔ ∃! i, c.valid i ∧ c.source h i = S := by
  constructor
  · intro hf
    obtain ⟨i,hi,rfl⟩ := c.enumerate hh hf
    exact ⟨_,⟨hi,rfl⟩,fun _ h => c.injective hh h.1 hi h.2⟩
  · rintro ⟨i,⟨hi,rfl⟩,_⟩
    exact c.facet_of_valid hh ha hi

end Prismatoid.Chart

