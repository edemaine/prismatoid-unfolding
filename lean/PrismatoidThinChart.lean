import PrismatoidNormalize
import PrismatoidDimension

/-!
Normalization for a point or segment as upper cap. The ordinary split
in every bottom gap suffices. There is no lid edge to select.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Motion Circular Directions

variable {A B : Set Point} {x a : ℝ} {P : Footprint B} {Q : CapSet A}

theorem thin_support (ha : ¬Full A) : ∃ x ∈ Ioc 0 (2*π), exposed A x = A := by
  unfold Full at ha
  push Not at ha
  obtain ⟨y,h⟩ := ha
  obtain ⟨x,hx,r,hr,he⟩ := polar_exists (normal_polar y).ne_zero
  have h' (p : Point) : proj y p = r * proj x p := by
    rw [← dot_proj]
    change frame y 1 0 = _ at he
    rw [← he,dot_proj,one_mul]
  refine ⟨x,hx,Set.ext fun p => ⟨fun hh => hh.1,fun hp => ⟨hp,fun q hq => ?_⟩⟩⟩
  have hm := h _ hp _ hq
  rw [h',h'] at hm
  exact le_of_mul_le_mul_left hm hr

theorem CapSet.flat (Q : CapSet A) (ha : ¬Full A) : ∃ p q, A = segment ℝ p q := by
  obtain ⟨x,_,he⟩ := thin_support ha
  exact ⟨_,_,he.symm.trans (Q.exposed_eq x)⟩

theorem flat_layer {p q : Point} (h : ℝ) (e : A = segment ℝ p q) : Thin (layer A h) := by
  rw [e,layer,(lift_aff _).segment]
  exact thin_segment _ _

theorem CapSet.moved_flat (Q : CapSet A) (ha : ¬Full A) (m : Motion) :
    ¬Full (m.f '' A) := by
  obtain ⟨p,q,rfl⟩ := Q.flat ha
  intro hf
  exact not_thin_layer hf 0 (flat_layer 0 (m.aff.segment _ _))

namespace Footprint

/-- Here we may minimize over every base edge, since there is no
second two-dimensional cap to connect. -/
structure AllEdges (P : Footprint B) (Q : CapSet A) (a : ℝ) : Prop where
  edge : a ∈ P.edges
  low : ∀ x ∈ P.edges, score B A a ≤ score B A x

theorem AllEdges.spun (h : AllEdges P Q a) : AllEdges (P.spun a) (rotate_set Q a) (2*π) := by
  have hr := P.edge_range h.edge
  have ha : a ∈ Icc 0 (2*π) := ⟨hr.1.le,hr.2⟩
  constructor
  · rw [P.spun_edges ha]
    exact Finset.mem_image.mpr ⟨a,h.edge,wrap_root _⟩
  intro x hx
  rw [P.spun_edges ha] at hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [← wrap_root a,P.spun_score Q,P.spun_score Q]
  exact h.low y hy

theorem AllEdges.bound (h : AllEdges P Q (2*π)) (hx : x ∈ closed P.edges) :
    score (relative B (Q.rightV 0)) (body Q.edges Q.len) 0 ≤
      score (relative B (Q.rightV 0)) (body Q.edges Q.len) x := by
  rw [Q.recovered,P.relative_score Q,P.relative_score Q]
  obtain ⟨hl,hr⟩ := (closed_ok P.cycle).range _ hx
  rcases hl.eq_or_lt with e | e
  · rw [e]
  rcases hr.eq_or_lt with f | f
  · rw [f,score_end]
  rw [← score_end B A]
  exact h.low _ ((in_closed ⟨e,f⟩).mp hx)

def AllEdges.chart (h : AllEdges P Q (2*π)) : Chart where
  B := relative B (Q.rightV 0)
  t := closed P.edges
  base := P.as_base h.edge _
  s := Q.edges
  ℓ := Q.len
  cap := Q.cycle
  guard := Or.inr fun _ => h.bound
  best := fun _ hx => h.bound hx.1

theorem side_chart (P : Footprint B) (Q : CapSet A) :
    ∃ (m : Motion) (c : Chart), m.f '' B = c.B ∧ m.f '' A = c.A := by
  obtain ⟨a,ha,hm⟩ := P.edges.exists_min_image (score B A) P.edges_nonempty
  have h : AllEdges P Q a := ⟨ha,hm⟩
  let d := rotate_set Q a
  let t := (Motion.shift (d.rightV 0)).comp (spin a)
  refine ⟨t,h.spun.chart,?_,?_⟩
  · change ((Motion.shift (d.rightV 0)).f ∘ (spin a).f) '' B = _
    rw [image_comp,shift_image]
    rfl
  · change ((Motion.shift (d.rightV 0)).f ∘ (spin a).f) '' A = _
    rw [image_comp,shift_image,← d.recovered]
    rfl

theorem flat_chart (P : Footprint B) (Q : CapSet A) (ha : ¬Full A) :
    ∃ (m : Motion) (c : Chart), m.f '' B = c.B ∧ m.f '' A = c.A ∧ ¬Full c.A ∧ Nonempty (Plan c) := by
  obtain ⟨m,c,hb,he⟩ := P.side_chart Q
  have hc : ¬Full c.A := he ▸ Q.moved_flat ha m
  obtain ⟨_,b,_,h,_⟩ := (c.base.edge 0 c.base.list.start).endpoints
  exact ⟨m,c,hb,he,hc,⟨0,b,h,Or.inl ⟨rfl,fun hh => (hc hh).elim⟩⟩⟩

end Footprint

end Prismatoid

