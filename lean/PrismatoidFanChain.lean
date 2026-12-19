import PrismatoidCoordinates

/-!
One fan in a travel frame. Input consists of a cyclic upper polygon,
a bottom pivot and the two cut directions. The ray geometry uses
positions relative to the pivot. Prefix sums use the original origin
of the upper cycle. The main interval lemma identifies these
developments and controls all equality cases between triangles.
-/

noncomputable section

namespace Prismatoid.FanChain

open Real Set Petals Sectors ArcTest FanMotion Polygon Coordinates Assembly

variable {x y L R h : ℝ}

def gapSet (s : Finset ℝ) (x y : ℝ) := s.filter (fun i => x < i ∧ i < y)

theorem interval_induction (s : Finset ℝ) (P : ℝ → ℝ → Prop)
    (empty : ∀ x y, L ≤ x → x < y → y ≤ R → (∀ i ∈ s, i < y → i ≤ x) → P x y)
    (split : ∀ x z y, L ≤ x → x < z → z < y → y ≤ R → z ∈ s → P x z → P z y → P x y)
    (h₁ : L ≤ x) (ho : x < y) (h₂ : y ≤ R) : P x y := by
  suffices ∀ n : ℕ, ∀ x y, L ≤ x → x < y → y ≤ R → (gapSet s x y).card ≤ n → P x y from
    this _ _ _ h₁ ho h₂ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hl hxy hr hcard
    by_cases he : (gapSet s x y).Nonempty
    · obtain ⟨z,hz⟩ := he
      obtain ⟨hs,hxz,hzy⟩ := Finset.mem_filter.mp hz
      have hleft : gapSet s x z ⊂ gapSet s x y := by
        constructor
        · intro i hi
          obtain ⟨hi',hx,hy⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨hi',hx,hy.trans hzy⟩
        · intro h
          exact (lt_irrefl z) (Finset.mem_filter.mp (h hz)).2.2
      have hright : gapSet s z y ⊂ gapSet s x y := by
        constructor
        · intro i hi
          obtain ⟨hi',hx,hy⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨hi',hxz.trans hx,hy⟩
        · intro h
          exact (lt_irrefl z) (Finset.mem_filter.mp (h hz)).2.1
      exact split x z y hl hxz hzy hr hs
        (ih _ ((Finset.card_lt_card hleft).trans_le hcard) _ _ hl hxz (hzy.le.trans hr) le_rfl)
        (ih _ ((Finset.card_lt_card hright).trans_le hcard) _ _ (hl.trans hxz.le) hzy hr le_rfl)
    · refine empty x y hl hxy hr ?_
      intro i hi hi'
      exact le_of_not_gt fun h => he ⟨i,Finset.mem_filter.mpr ⟨hi,h,hi'⟩⟩

structure Fan where
  s : Finset ℝ
  ℓ : ℝ → ℝ
  cap : Cycle s ℓ
  b : Point
  L : ℝ
  R : ℝ
  takeLast : Bool
  start : 0 ≤ L
  stop : R ≤ 2*π
  order : L < R
  width : R-L < π

namespace Fan

variable (f : Fan)

def upper := relative (body f.s f.ℓ) f.b
def a (x : ℝ) := before f.s f.ℓ x - f.b
def z (x : ℝ) := afterVertex f.s f.ℓ x - f.b
def γ (h x : ℝ) := if x ≤ f.L then x else angleAt h f.upper f.L x
def inc (h x : ℝ) := dir h f.upper f.L x (f.a x)
def out (h x : ℝ) := dir h f.upper f.L x (f.z x)
def first (h x : ℝ) := place h f.upper f.L x (f.a x)
def last (h x : ℝ) := place h f.upper f.L x (f.z x)
def edgeStart (h x : ℝ) := chain f.s f.ℓ id (f.γ h) x
def edgeEnd (h x : ℝ) :=
  ∑ i ∈ f.s, if i ≤ x then frame (f.γ h i) 0 (f.ℓ i) else 0
def initial := f.z f.L
def final := if f.takeLast then f.z f.R else f.a f.R
def takes (x : ℝ) : Prop :=
  x ∈ f.s ∧ f.L < x ∧ (x < f.R ∨ (x = f.R ∧ f.takeLast = true))

theorem compact : IsCompact f.upper := rel_compact (Polygon.compact _ _) _

theorem convex : Convex ℝ f.upper := rel_convex (Polygon.convex _ _) _

theorem incoming (hx : f.L < x) (hr : x ≤ f.R) : Incoming f.upper x (f.a x) :=
  rel_incoming _ (f.cap.incoming ⟨f.start.trans_lt hx,hr.trans f.stop⟩)

theorem outgoing (hl : f.L ≤ x) (hx : x ≤ f.R) : Outgoing f.upper x (f.z x) := by
  rcases (hx.trans f.stop).eq_or_lt with he | he
  · subst x
    exact rel_outgoing _ f.cap.outgoing_seam
  · exact rel_outgoing _ (f.cap.outgoing ⟨f.start.trans hl,he⟩)

theorem initial_support : Outgoing f.upper f.L f.initial :=
  f.outgoing le_rfl f.order.le

theorem final_support : Supports f.upper f.R f.final := by
  unfold final
  split
  · exact (f.outgoing f.order.le le_rfl).1
  · exact (f.incoming f.order le_rfl).1

theorem original_step (hx : x ∈ f.s) : f.z x = f.a x + frame x 0 (f.ℓ x) := by
  rw [z,a,step hx]
  abel

theorem relative_step (hh : 0 < h) (hx : x ∈ f.s) :
    f.last h x = f.first h x + frame (angleAt h f.upper f.L x) 0 (f.ℓ x) :=
  edge hh f.upper f.L (f.original_step hx)

theorem sum_step (hl : f.L < x) (hx : x ∈ f.s) :
    f.edgeEnd h x = f.edgeStart h x + frame (angleAt h f.upper f.L x) 0 (f.ℓ x) := by
  rw [edgeEnd,chain_step _ hx,edgeStart]
  congr 2
  simp [γ,hl.not_ge]

theorem upper_wedge (hh : 0 < h) (hx : x ∈ f.s) :
    Wedge (f.inc h x) (f.out h x) (f.first h x) (f.last h x) :=
  wedge hh f.upper f.L (f.original_step hx) (f.cap.strict _ hx).2

structure Between (h x y : ℝ) : Prop where
  order : f.out h x ≤ f.inc h y
  equality : f.out h x = f.inc h y →
    f.z x = f.a y ∧ f.last h x = f.first h y ∧ ∀ i ∈ f.s, i < y → i ≤ x
  sum : f.first h y - f.last h x = f.edgeStart h y - f.edgeEnd h x

theorem intervals (hh : 0 < h) (hl : f.L ≤ x) (ho : x < y) (hr : y ≤ f.R) :
    f.Between h x y := by
  refine interval_induction f.s (f.Between h) ?_ ?_ hl ho hr
  · intro x y h₁ hxy h₂ hg
    have he : f.z x = f.a y := by rw [a,z,after_eq_before hxy hg]
    have he' : f.edgeEnd h x = f.edgeStart h y := by
      apply Finset.sum_congr rfl
      intro i hi
      have ha : i ≤ x ↔ i < y := ⟨fun h => h.trans_lt hxy,hg i hi⟩
      simp [ha]
    have h₃ := (f.outgoing h₁ (hxy.le.trans h₂)).1
    rw [he] at h₃
    have h₄ := (f.incoming (h₁.trans_lt hxy) h₂).1
    have h₅ := fixed_dir hh f.compact f.L h₃ h₄ hxy (by linarith [f.width])
    have h₆ : f.last h x = f.first h y := by rw [last,first,he,place,place,h₅]
    have h₇ : f.out h x = f.inc h y := by rw [out,inc,he,h₅]
    exact ⟨h₇.le,fun _ => ⟨he,h₆,hg⟩,by rw [h₆,he',sub_self,sub_self]⟩
  · intro x w y h₁ hxw _ _ hw ih₁ ih₂
    have h₃ := ih₁.order.trans_lt ((f.upper_wedge hh hw).less.trans_le ih₂.order)
    refine ⟨h₃.le,fun e => (h₃.ne e).elim,?_⟩
    have he := ih₁.sum
    have he' := ih₂.sum
    rw [f.relative_step hh hw,f.sum_step (h₁.trans_lt hxw) hw] at he'
    rw [sub_eq_iff_eq_add.mp he',sub_eq_iff_eq_add.mp he]
    abel

variable {p : Point}

theorem within (hx : f.takes x) : x ≤ f.R := hx.2.2.elim LT.lt.le (fun h => h.1.le)

theorem prior_arc (hy : f.takes y) (hx : x ∈ f.s) (hl : f.L < x) (ho : x ≤ y) :
    f.takes x := by
  rcases ho.eq_or_lt with he | he
  · exact he.symm ▸ hy
  · exact ⟨hx,hl,Or.inl (he.trans_le (f.within hy))⟩

theorem first_dir (hh : 0 < h) :
    f.out h f.L = test h 0 f.L f.initial := start_dir hh _ _ _

theorem first_place (hh : 0 < h) :
    f.last h f.L = tip h f.L f.initial := start_place hh _ _ _

theorem initial_sum (h : ℝ) : f.edgeEnd h f.L = afterVertex f.s f.ℓ f.L := by
  apply Finset.sum_congr rfl
  intro i _
  split
  · next h' => simp [γ,h']
  · rfl

def u (h : ℝ) := Development.offset h (proj f.L f.initial)
def edgePoint (h x : ℝ) := fanStart f.s f.ℓ id (f.γ h) f.L (f.u h) x
def triangleAt (h x : ℝ) := fanTriangle f.s f.ℓ id (f.γ h) f.L (f.u h) x f.b

theorem sum_first (hh : 0 < h) (hl : f.L < x) (hr : x ≤ f.R) :
    f.edgePoint h x - f.b = f.first h x := by
  have he := (f.intervals hh le_rfl hl hr).sum
  rw [f.initial_sum,f.first_place hh,tip] at he
  change f.edgeStart h x + frame f.L (f.u h) 0 - f.b = f.first h x
  rw [sub_eq_iff_eq_add.mp he,u,initial,z]
  abel

theorem sum_last (hh : 0 < h) (hx : f.takes x) :
    f.edgePoint h x + frame (f.γ h x) 0 (f.ℓ x) - f.b = f.last h x := by
  rw [f.relative_step hh hx.1,← f.sum_first hh hx.2.1 (f.within hx)]
  rw [γ,ite_eq_right (not_le.mpr hx.2.1)]
  abel

theorem triangle_iff (hh : 0 < h) (hx : f.takes x) :
    p ∈ f.triangleAt h x ↔ p-f.b ∈ triangle 0 (f.first h x) (f.last h x) := by
  change p ∈ triangle (f.edgePoint h x)
    (f.edgePoint h x + frame (f.γ h x) 0 (f.ℓ x)) f.b ↔ _
  rw [tri_pivot,f.sum_first hh hx.2.1 (f.within hx),f.sum_last hh hx]

theorem start_above_pivot (hh : 0 < h) (hx : f.takes x) :
    proj (f.γ h x) f.b < proj (f.γ h x) (f.edgePoint h x) := by
  apply sub_pos.mp
  rw [← proj_sub,f.sum_first hh hx.2.1 (f.within hx),γ,ite_eq_right (not_le.mpr hx.2.1),
    first,edge_altitude hh]
  exact Development.H_pos hh _

theorem below_final (hh : 0 < h) (hx : f.takes x) :
    f.out h x < test h 0 f.R f.final := by
  by_cases he : f.takeLast = true
  · rw [final,ite_eq_left he]
    have hb : f.out h f.R < test h 0 f.R (f.z f.R) :=
      below_native hh f.compact f.order _
    rcases (f.within hx).eq_or_lt with e | e
    · exact e.symm ▸ hb
    have hv : f.inc h f.R ≤ f.out h f.R := by
      by_cases hy : f.R ∈ f.s
      · exact (f.upper_wedge hh hy).less.le
      · simp [inc,out,a,z,no_step hy]
    exact ((f.intervals hh hx.2.1.le e le_rfl).order.trans hv).trans_lt hb
  · rw [final,ite_eq_right he]
    have e := hx.2.2.resolve_right (fun h => he h.2)
    exact (f.intervals hh hx.2.1.le e le_rfl).order.trans_lt
      (below_native hh f.compact f.order _)

theorem in_sector (hh : 0 < h) (hx : f.takes x) :
    InSector f.L f.R (test h 0 f.L f.initial) (test h 0 f.R f.final)
      (f.inc h x) (f.out h x) (f.first h x) (f.last h x) := by
  have hw := f.upper_wedge hh hx.1
  have hl := (f.first_dir hh).symm.le.trans
    (f.intervals hh le_rfl hx.2.1 (f.within hx)).order
  have hr := f.below_final hh hx
  exact ⟨⟨f.order,f.width,test_range _ _ _ _,test_range _ _ _ _,
    (hl.trans_lt hw.less).trans hr⟩,hw,hl,hr⟩

theorem initial_contact (hh : 0 < h) (hx : f.takes x)
    (hp : f.inc h x = test h 0 f.L f.initial ∧ p-f.b ∈ rib (f.first h x)) :
    p-f.b ∈ rib (tip h f.L f.initial) ∧ ∀ i ∈ f.s, i < x → i ≤ f.L := by
  obtain ⟨_,he,hg⟩ := (f.intervals hh le_rfl hx.2.1 (f.within hx)).equality
    ((f.first_dir hh).trans hp.1.symm)
  exact ⟨by rw [← f.first_place hh,he]; exact hp.2,hg⟩

/-- A contact of two distinct fan triangles away from the pivot
lies on their common rib. They are consecutive in the upper list. -/
theorem self_contact (hh : 0 < h) (hx : f.takes x) (hy : f.takes y) (ho : x < y)
    (hp : p ∈ f.triangleAt h x) (hp' : p ∈ f.triangleAt h y) (hn : p ≠ f.b) :
    p ∈ segment ℝ f.b (f.edgePoint h y) ∧
    f.edgePoint h x + frame (f.γ h x) 0 (f.ℓ x) = f.edgePoint h y ∧
    f.z x = f.a y ∧ ∀ i ∈ f.s, i < y → i ≤ x := by
  have hx' := f.in_sector hh hx
  have hy' := f.in_sector hh hy
  have hi := f.intervals hh hx.2.1.le ho (f.within hy)
  have w := hx'.wedge.contact hy'.wedge hi.order
    (by linarith [hx'.start,hy'.stop,hx'.sector.width])
    ((f.triangle_iff hh hx).mp hp) ((f.triangle_iff hh hy).mp hp') (sub_ne_zero.mpr hn)
  obtain ⟨he,hf,hg⟩ := hi.equality w.1
  rw [← f.sum_first hh hy.2.1 (f.within hy),← f.sum_last hh hx] at hf
  refine ⟨rib_eq.mp ?_,sub_left_inj.mp hf,he,hg⟩
  rw [f.sum_first hh hy.2.1 (f.within hy)]
  exact w.2.2

end Fan

end Prismatoid.FanChain
