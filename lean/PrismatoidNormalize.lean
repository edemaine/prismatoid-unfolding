import PrismatoidRotation

/-!
Maximize the bottom advantage among the genuine marked normals,
align that normal and translate the outgoing upper vertex to zero.
The resulting plan and change of coordinates are independent of h.
-/

noncomputable section

namespace Prismatoid.Footprint

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Motion Circular

variable {B A : Set Point} {x a : ℝ} {P : Footprint B} {Q : Footprint A}

structure Best (P : Footprint B) (Q : Footprint A) (a : ℝ) : Prop where
  mark : Marks.marked P.edges Q.edges a
  min : ∀ x, Marks.marked P.edges Q.edges x → score B A a ≤ score B A x

theorem best_exists (P : Footprint B) (Q : Footprint A) : ∃ a, Best P Q a := by
  obtain ⟨a,ha,hm⟩ := Marks.maximum_mark P.edges_nonempty Q.edges_nonempty
    (fun x => -score B A x)
  exact ⟨a,ha,fun x hx => neg_le_neg_iff.mp (hm x hx)⟩

theorem turn (P : Footprint A) : oneTurn P.edges := fun _ => P.edge_range

theorem Best.spun (h : Best P Q a) : Best (P.spun a) (Q.spun a) (2*π) := by
  have hr := P.edge_range h.mark.1
  have ha : a ∈ Icc 0 (2*π) := ⟨hr.1.le,hr.2⟩
  have hm := (mark_iff ha P.turn Q.turn hr).mpr h.mark
  rw [wrap_root,← P.spun_edges ha,← Q.spun_edges ha] at hm
  refine ⟨hm,?_⟩
  intro x hx
  rw [P.spun_edges ha,Q.spun_edges ha] at hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx.1
  rw [← wrap_root a,P.spun_score Q.toCapSet,P.spun_score Q.toCapSet]
  exact h.min y ((mark_iff ha P.turn Q.turn (P.edge_range hy)).mp hx)

theorem Best.bound (h : Best P Q (2*π)) (hx : Marks.marked (closed P.edges) (closed Q.edges) x) :
    score (relative B (Q.rightV 0)) (body Q.edges Q.len) 0 ≤
      score (relative B (Q.rightV 0)) (body Q.edges Q.len) x := by
  rw [Q.recovered,P.relative_score Q.toCapSet,P.relative_score Q.toCapSet]
  obtain ⟨hl,hr⟩ := (closed_ok P.cycle).range _ hx.1
  rcases hl.eq_or_lt with e | e
  · rw [e]
  rcases hr.eq_or_lt with f | f
  · rw [f,score_end]
  rw [← score_end B A]
  exact h.min _ (real_mark ⟨e,f⟩ hx)

def Best.chart (h : Best P Q (2*π)) : Chart where
  B := relative B (Q.rightV 0)
  t := closed P.edges
  base := P.as_base h.mark.1 _
  s := Q.edges
  ℓ := Q.len
  cap := Q.cycle
  guard := Or.inl Q.recovered_full
  best := fun _ => h.bound

theorem Best.marked_root (h : Best P Q (2*π)) : h.chart.MarkedRoot :=
  root_of_mark _ rfl h.mark

theorem Best.realize (h : Best P Q a) :
    ∃ (m : Motion) (c : Chart), m.f '' B = c.B ∧ m.f '' A = c.A ∧ Full c.A ∧ c.MarkedRoot := by
  let t := (Motion.shift ((Q.spun a).rightV 0)).comp (spin a)
  refine ⟨t,h.spun.chart,?_,?_,(Q.spun a).recovered_full,h.spun.marked_root⟩
  · change ((Motion.shift ((Q.spun a).rightV 0)).f ∘ (spin a).f) '' B = _
    rw [image_comp,shift_image]
    rfl
  · change ((Motion.shift ((Q.spun a).rightV 0)).f ∘ (spin a).f) '' A = _
    rw [image_comp,shift_image,← (Q.spun a).recovered]
    rfl

theorem normalize (P : Footprint B) (Q : Footprint A) :
    ∃ (m : Motion) (c : Chart), m.f '' B = c.B ∧ m.f '' A = c.A ∧ Full c.A ∧ Nonempty (Plan c) := by
  obtain ⟨_,h⟩ := P.best_exists Q
  obtain ⟨m,c,hb,ha,hf,hm⟩ := h.realize
  rcases c.plan hm hf with w | w
  · exact ⟨m,c,hb,ha,hf,w⟩
  · refine ⟨(reverseY c.k).comp m,c.flip,?_,?_,c.mirrored hf,w⟩
    · change ((reverseY c.k).f ∘ m.f) '' B = _
      rw [image_comp,hb,c.flip_B]
      rfl
    · change ((reverseY c.k).f ∘ m.f) '' A = _
      rw [image_comp,ha,c.flip_A]
      rfl

end Prismatoid.Footprint

