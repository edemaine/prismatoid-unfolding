import PrismatoidBase

/-!
Normalized input for the prescribed-base construction. The upper
polygon starts at zero, and the chosen bottom edge has normal zero.
The sentinel 2π duplicates that bottom edge. The maximum criterion
is imposed only at marked events. The proofs below transfer it to
the reverse chart and obtain all required unmarked-edge bounds.
When the upper set has no area we take the strongest possible
bound over all bottom events. In this case we omit the lid.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals ArcTest FanMotion Polygon Reversal Coordinates Events Native

structure Chart where
  B : Set Point
  t : Finset ℝ
  base : Events.Base B t
  s : Finset ℝ
  ℓ : ℝ → ℝ
  cap : Cycle s ℓ
  guard : Full (body s ℓ) ∨ ∀ x ∈ t, score B (body s ℓ) 0 ≤ score B (body s ℓ) x
  best : ∀ x, Marks.marked t (closed s) x →
    score B (body s ℓ) 0 ≤ score B (body s ℓ) x

namespace Chart

variable (c : Chart) {x y h η σ L R d : ℝ} {p a b : Point}

def A := body c.s c.ℓ
def g := score c.B c.A
def G := c.g 0
def v (h : ℝ) := rootOffset c.B c.A h
def home (h x : ℝ) := face c.B c.A h x
def capImage (h σ : ℝ) := lid c.s c.ℓ id σ (c.v h)
def rim (h σ η : ℝ) := Reflection.hinge c.s c.ℓ σ (c.v h) η
def k := shiftY c.s c.ℓ
def swap := mirror c.k

theorem base_pt (x : ℝ) : ∃ b, Supports c.B x b :=
  support_exists c.base.compact c.base.exists_pt x

theorem upper_pt (x : ℝ) : ∃ a, Supports c.A x a :=
  support_exists (Polygon.compact _ _) ⟨_,before_mem _ _ 0⟩ x

theorem start_A : Supports c.A 0 0 := Native.at_zero c.cap

theorem swap_swap (p : Point) : c.swap (c.swap p) = p := twice c.k p

theorem zero_k (hu : 2*π ∉ c.s) : c.k = 0 := no_shift c.cap hu

theorem score_mirror (x : ℝ) :
    score (c.swap '' c.B) (body (rev c.s) (lengths c.ℓ)) (back x) = c.g x := by
  obtain ⟨b,hb⟩ := c.base_pt x
  obtain ⟨a,ha⟩ := c.upper_pt x
  rw [body_image c.cap]
  exact Reversal.score_eq c.k hb ha

def flip : Chart where
  B := c.swap '' c.B
  t := reverse c.t
  base := c.base.rev c.k
  s := rev c.s
  ℓ := lengths c.ℓ
  cap := reverse_cycle c.cap
  guard := by
    rcases c.guard with h | h
    · exact Or.inl (by rw [body_image c.cap]; exact h.mirror c.k)
    right
    intro x hx
    have he := c.score_mirror (back x)
    rw [back_back] at he
    have hz := c.score_mirror 0
    rw [back_zero,score_end] at hz
    rw [he,hz]
    exact h _ (reverse_iff.mp hx)
  best := by
    intro x hx
    rw [closed_rev c.cap] at hx
    have hh := mark_back hx
    rw [reverse_reverse,reverse_reverse] at hh
    have he := c.score_mirror (back x)
    rw [back_back] at he
    have hz := c.score_mirror 0
    rw [back_zero,score_end] at hz
    rw [he,hz]
    exact c.best _ hh

theorem flip_A : c.flip.A = c.swap '' c.A := body_image c.cap

theorem mirrored (hf : Full c.A) : Full c.flip.A := by
  rw [c.flip_A]; exact hf.mirror c.k

theorem flip_B : c.flip.B = c.swap '' c.B := rfl

theorem flip_g (x : ℝ) : c.flip.g (back x) = c.g x := c.score_mirror x

theorem flip_G : c.flip.G = c.G := by
  have h := c.flip_g 0
  rw [back_zero,g,score_end] at h
  exact h

theorem flip_v (h : ℝ) : c.flip.v h = c.v h := congrArg (Development.offset h) c.flip_G

theorem flip_home (h x : ℝ) : c.flip.home h (back x) = c.swap '' c.home h x := by
  rw [home,c.flip_A,c.flip_B]
  exact face_image c.k h x c.B c.A

theorem flip_lid (h : ℝ) (hs : 2*π ∉ c.s ∨ σ = 0) :
    c.flip.capImage h (-σ) = c.swap '' c.capImage h σ := by
  rw [capImage,c.flip_v]
  exact Reversal.lid_image c.cap _ hs

theorem flip_rim (h : ℝ) (hs : 2*π ∉ c.s ∨ σ = 0) (hx : x ∈ Ioc 0 (2*π)) :
    c.flip.rim h (-σ) (turnBack x) = c.swap '' c.rim h σ x := by
  rw [rim,c.flip_v]
  exact hinge_image c.cap _ hs hx

theorem flip_tip (ht : SmallTip c.B c.A h d (c.v h) x) (hk : c.k*sin d = 0) :
    SmallTip c.flip.B c.flip.A h (-d) (c.flip.v h) (back x) := by
  obtain ⟨_,hb⟩ := c.base_pt x
  rw [c.flip_B,c.flip_A,c.flip_v]
  exact backward_tip ht _ hb hk

theorem between (hx : x ∈ c.t) (hp : c.g x < c.G) :
    ∃ L R, BetweenMarks c.B c.s c.ℓ L x R := by
  have hm : ¬Marks.marked c.t (closed c.s) x := fun h => hp.not_ge (c.best _ h)
  have hn : x ∉ closed c.s := fun h => hm ⟨hx,Or.inl h⟩
  have h₀ := c.base.list.range _ hx
  have h₁ : x ∈ Ioo 0 (2*π) := ⟨h₀.1.lt_of_ne (by rintro rfl; exact hn (closed_ok c.cap).start),
    h₀.2.lt_of_ne (by intro e; rw [e] at hn; exact hn (closed_ok c.cap).stop)⟩
  obtain ⟨a,b,hg,h⟩ := (closed_ok c.cap).pair h₁ hn
  have hh (i : ℝ) (hi : i ∈ closed c.s) (hl : a < i) : b ≤ i :=
    le_of_not_gt (fun hr => hl.not_ge (hg.empty _ hi hr))
  obtain ⟨L,R,hL,hR,_,hl,hr,_,hw,he⟩ := Marks.enclose hg.left hg.right
    (hg.width c.cap (c.guard.resolve_right (fun he => hp.not_ge (he _ hx)))) hh hx h.1 h.2 hm
  exact ⟨L,R,c.cap,c.base.compact,c.base.exists_pt,(c.base.list.range _ hL.1).1,
    (c.base.list.range _ hR.1).2,hl,hr,hw,fun _ hi => he _ (by simp [closed,hi]),
    c.best _ hL,c.best _ hR⟩

theorem minimum (hG : 0 ≤ c.G) (hx : x ∈ c.t) : c.G ≤ c.g x := by
  by_contra! hp
  obtain ⟨_,_,w⟩ := c.between hx hp
  exact hp.not_ge (w.nonnegative hG)

theorem tilt_clear (hh : 0 < h) (hc : ∀ i ∈ c.s, σ ≤ i ∧ i ≤ 2*π+σ)
    (hx : x ∈ c.t) (hn : x < π/2) (hs : σ ≤ x) (hp : c.g x < c.G) :
    StrictlyClears (c.home h x) (c.capImage h σ) := by
  obtain ⟨_,_,w⟩ := c.between hx hp
  exact w.clear hh hc hn hs hp

theorem roof_zero (hh : 0 < h) (hc : ∀ i ∈ c.s, σ ≤ i ∧ i ≤ 2*π+σ) :
    Roof c.B c.s c.ℓ h 0 σ (c.v h) := by
  obtain ⟨_,hb⟩ := c.base_pt 0
  exact flat_roof hh c.cap hc hb

theorem flat_clear (hh : 0 < h) (hc : ∀ i ∈ c.s, σ ≤ i ∧ i ≤ 2*π+σ)
    (hx : x ∈ c.t) (hm : x ∈ Ioo 0 (2*π)) (hn : x ≤ 3*π/2) (hs : σ ≤ x) :
    StrictlyClears (c.home h x) (c.capImage h σ) := by
  have w := c.roof_zero hh hc
  rw [← zero_add σ]
  rcases le_or_gt c.G (c.g x) with h | h
  · exact w.small (w.tip_front (normal_neq hm) h)
  rcases le_or_gt (π/2) x with ho | ho
  · exact w.small (w.tip_back (by rw [sub_zero]; exact cos_nonpos_of_pi_div_two_le_of_le ho (by linarith)))
  · rw [zero_add]
    exact c.tilt_clear hh hc hx ho hs h

end Chart

end Prismatoid

