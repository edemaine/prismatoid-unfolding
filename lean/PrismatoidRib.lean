import PrismatoidPosition

/-!
Retained ribs along a fan path. Consecutiveness is independent of
the height. At any positive height the two adjacent placements agree
along the entire rib. Conversely each non-pivot contact within a fan
occurs on one of these ribs.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} (u : Wing w) {x y z h : ℝ} {p : Point}

def enters (x h : ℝ) := segment ℝ u.o.b (u.leftEnd h x)
def exits (x h : ℝ) := segment ℝ u.o.b (u.rightEnd h x)

structure Follows (y x : ℝ) : Prop where
  prev : u.fan.takes x
  next : u.fan.takes y
  order : x < y
  gap : ∀ i ∈ u.fan.s, i < y → i ≤ x

theorem earlier (hy : u.fan.takes y) : u.firstAt y ∨ ∃ x, u.Follows y x := by
  by_cases he : u.firstAt y
  · exact Or.inl he
  · unfold firstAt at he
    push Not at he
    obtain ⟨i,hi,hi',hw⟩ := he
    obtain ⟨x,hx,hmax⟩ := (u.fan.s.filter (· < y)).exists_max_image id
      ⟨_,Finset.mem_filter.mpr ⟨hi,hi'⟩⟩
    obtain ⟨hxm,hx'⟩ := Finset.mem_filter.mp hx
    have hle (j) (hj : j ∈ u.fan.s) (h : j < y) : j ≤ x :=
      hmax j (Finset.mem_filter.mpr ⟨hj,h⟩)
    exact Or.inr ⟨x,u.fan.prior_arc hy hxm (hw.trans_le (hle i hi hi')) hx'.le,hy,hx',hle⟩

theorem Follows.unique {u : Wing w} (hw : u.Follows y x) (hv : u.Follows y z) : x = z :=
  (hv.gap _ hw.prev.1 hw.order).antisymm (hw.gap _ hv.prev.1 hv.order)

theorem Follows.not_first {u : Wing w} (hw : u.Follows y x) : ¬u.firstAt y :=
  fun h => hw.prev.2.1.not_ge (h _ hw.prev.1 hw.order)

def rank (x : ℝ) := (u.fan.s.filter (· < x)).card

theorem Follows.lower {u : Wing w} (hw : u.Follows y x) : u.rank x < u.rank y := by
  apply Finset.card_lt_card
  constructor
  · intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,h.trans hw.order⟩
  · intro hf
    exact (Finset.mem_filter.mp (hf (Finset.mem_filter.mpr ⟨hw.prev.1,hw.order⟩))).2.false

theorem along_path (P : ℝ → Prop)
    (start : ∀ x, u.fan.takes x → u.firstAt x → P x)
    (step : ∀ y x, u.Follows y x → P x → P y) (hx : u.fan.takes x) : P x := by
  suffices ∀ n : ℕ, ∀ i, u.fan.takes i → u.rank i ≤ n → P i from this _ x hx le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi hle
    rcases u.earlier hi with he | ⟨j,hj⟩
    · exact start _ hi he
    · exact step i j hj (ih _ (hj.lower.trans_le hle) j hj.prev le_rfl)

theorem pivot_on (x h : ℝ) : u.o.b ∈ u.enters x h := left_mem_segment ℝ _ _

theorem enters_subset (x h : ℝ) : u.enters x h ⊆ u.panel h x := by
  intro p hp
  have he : u.atPoint p ∈ segment ℝ u.fan.b (u.fan.edgePoint h x) := by
    apply (u.seg_iff _ _).mp
    rw [show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
    exact hp
  apply u.in_panel.mpr
  change _ ∈ triangle (u.fan.edgePoint h x) (u.fan.edgePoint h x + frame (u.fan.γ h x) 0 (u.fan.ℓ x)) u.fan.b
  apply (convex_convexHull ℝ _).segment_subset _ _ he
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)

theorem exits_subset (x h : ℝ) : u.exits x h ⊆ u.panel h x := by
  intro p hp
  let e := u.fan.edgePoint h x + frame (u.fan.γ h x) 0 (u.fan.ℓ x)
  have he : u.atPoint p ∈ segment ℝ u.fan.b e := by
    apply (u.seg_iff _ _).mp
    rw [show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
    exact hp
  apply u.in_panel.mpr
  change _ ∈ triangle (u.fan.edgePoint h x) e u.fan.b
  apply (convex_convexHull ℝ _).segment_subset _ _ he
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)

theorem joins_native (hh : 0 < h) (hx : u.fan.takes x) (hf : u.firstAt x) :
    u.enters x h ⊆ c.home h u.anchor := by
  intro p hp
  apply u.on_home
  rw [← u.fan.attached_place hh hx hf,← u.seg_iff,
    show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
  exact hp

theorem Follows.edge {u : Wing w} (f : u.Follows y x) (hh : 0 < h) :
    u.rightEnd h x = u.leftEnd h y := by
  let a := u.fan
  have he : a.edgeEnd h x = a.edgeStart h y := by
    apply Finset.sum_congr rfl
    intro i hi
    have ho : i ≤ x ↔ i < y := ⟨fun hm => hm.trans_lt f.order,f.gap i hi⟩
    simp only [ho,id]
  have hz := (a.intervals hh f.prev.2.1.le f.order (a.within f.next)).sum
  rw [he,sub_self,sub_eq_zero,← a.sum_first hh f.next.2.1 (a.within f.next),
    ← a.sum_last hh f.prev,sub_left_inj] at hz
  exact congrArg u.atPoint hz.symm

theorem Follows.joins {u : Wing w} (f : u.Follows y x) (hh : 0 < h) :
    u.enters y h ⊆ u.panel h x := by
  rw [enters,← f.edge hh]
  exact u.exits_subset _ _

theorem linked_rib (hh : 0 < h) (hx : u.fan.takes x) (hy : u.fan.takes y) (hl : x < y)
    (hp : p ∈ u.panel h x) (hp' : p ∈ u.panel h y) (hn : p ≠ u.o.b) :
    u.Follows y x ∧ p ∈ u.enters y h := by
  have ht : u.atPoint p ≠ u.fan.b := by
    change u.atPoint p ≠ u.atPoint u.o.b
    exact fun he => hn (by simpa only [point_twice] using congrArg u.atPoint he)
  obtain ⟨he,_,_,hg⟩ := u.fan.self_contact hh hx hy hl (u.in_panel.mp hp) (u.in_panel.mp hp') ht
  rw [← u.seg_iff,show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice] at he
  exact ⟨⟨hx,hy,hl,hg⟩,he⟩

theorem Tether.enters {u : Wing w} (ht : u.Tether h x p) : p ∈ u.enters x h := by
  rw [Wing.enters,ht.endpt]
  exact ht.along

end Prismatoid.Wing

