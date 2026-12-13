import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
The choice of the two cap hinges in petal-unfolding.tex. A and B
are finite sets of angles. For the global choice take one complete
turn in a half-open interval. For the local run use consecutive lifts
of the enclosing upper normals and all events between them.
-/

noncomputable section

namespace Prismatoid.Marks

open Real

variable {B A : Finset ℝ} {x y z a b θ P : ℝ} {p : ℝ → ℝ}

def between (x y z : ℝ) : Prop := (x < z ∧ z < y) ∨ (y < z ∧ z < x)

def neighbor (B A : Finset ℝ) (x y : ℝ) : Prop :=
  (∀ z ∈ B ∪ A, ¬between x y z) ∨
    (∀ z ∈ B ∪ A, z ≠ x → z ≠ y → between x y z)

def marked (B A : Finset ℝ) (x : ℝ) : Prop :=
  x ∈ B ∧ (x ∈ A ∨ ∃ y ∈ A, y ∉ B ∧ neighbor B A x y)

theorem neighbor.symm (h : neighbor B A x y) : neighbor A B y x := by
  rw [neighbor,Finset.union_comm]
  rcases h with h | h
  · exact Or.inl fun z hz h' => h z hz (Or.symm h')
  · exact Or.inr fun z hz hx hy => Or.symm (h z hz hy hx)

theorem both (hx : x ∈ B) (hy : y ∈ A) (h : neighbor B A x y) :
    marked B A x ∨ marked A B y := by
  by_cases hb : y ∈ B
  · exact Or.inr ⟨hy,Or.inl hb⟩
  · exact Or.inl ⟨hx,Or.inr ⟨y,hy,hb,h⟩⟩

theorem closer (h : between x y z) : |x-z| < |x-y| ∧ |z-y| < |x-y| := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [abs_of_neg (sub_neg.mpr ha), abs_of_neg (sub_neg.mpr (ha.trans hb)),
      abs_of_neg (sub_neg.mpr hb)]
    constructor <;> linarith
  · rw [abs_of_pos (sub_pos.mpr hb),abs_of_pos (sub_pos.mpr (ha.trans hb)),
      abs_of_pos (sub_pos.mpr ha)]
    constructor <;> linarith

theorem mark_exists (hb : B.Nonempty) (ha : A.Nonempty) :
    ∃ x, marked B A x := by
  obtain ⟨⟨x,y⟩,hm,hmin⟩ := Finset.exists_min_image (B ×ˢ A)
    (fun t => |t.1-t.2|) (hb.product ha)
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  by_cases he : x = y
  · exact ⟨x,hx,Or.inl (he.symm ▸ hy)⟩
  have hn : neighbor B A x y := by
    left
    intro z hz h
    obtain ⟨hl,hr⟩ := closer h
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hr.not_ge (hmin (z,y) (Finset.mem_product.mpr ⟨hz,hy⟩))
    · exact hl.not_ge (hmin (x,z) (Finset.mem_product.mpr ⟨hx,hz⟩))
  have hne : y ∉ B := by
    intro h
    have he' : |x-y| ≤ |y-y| := hmin (y,y) (Finset.mem_product.mpr ⟨h,hy⟩)
    rw [sub_self,abs_zero] at he'
    exact (abs_pos.mpr (sub_ne_zero.mpr he)).not_ge he'
  exact ⟨x,hx,Or.inr ⟨y,hy,hne,hn⟩⟩

/-- Maximality on each side gives the condition used at the
adjacent hinge, and only bottom maximality is needed afterwards. -/
structure Choice (B A : Finset ℝ) (p : ℝ → ℝ) (x : ℝ) : Prop where
  root : marked B A x
  bottom : ∀ z, marked B A z → p z ≤ p x
  upper : ∀ z, marked A B z → -p z ≤ p x

theorem Choice.hinge (c : Choice B A p x) :
    x ∈ A ∨ ∃ y ∈ A, y ∉ B ∧ neighbor B A x y ∧ -p y ≤ p x := by
  rcases c.root.2 with hx | ⟨y,hy,hn,hadj⟩
  · exact Or.inl hx
  · by_cases he : x ∈ A
    · exact Or.inl he
    exact Or.inr ⟨y,hy,hn,hadj,
      c.upper y ⟨hy,Or.inr ⟨x,c.root.1,he,hadj.symm⟩⟩⟩

theorem maximum_mark (hb : B.Nonempty) (ha : A.Nonempty) (p : ℝ → ℝ) :
    ∃ x, marked B A x ∧ ∀ y, marked B A y → p y ≤ p x := by
  classical
  obtain ⟨x,hx⟩ := mark_exists hb ha
  let M := B.filter (marked B A)
  obtain ⟨z,hz,hmax⟩ := M.exists_max_image p ⟨x,Finset.mem_filter.mpr ⟨hx.1,hx⟩⟩
  exact ⟨z,(Finset.mem_filter.mp hz).2,fun y hy => hmax y (Finset.mem_filter.mpr ⟨hy.1,hy⟩)⟩

theorem choice (hb : B.Nonempty) (ha : A.Nonempty) (p : ℝ → ℝ) :
    (∃ x, Choice B A p x) ∨ ∃ y, Choice A B (fun z => -p z) y := by
  obtain ⟨x,hx,hu⟩ := maximum_mark hb ha p
  obtain ⟨y,hy,hv⟩ := maximum_mark ha hb (fun z => -p z)
  rcases le_total (-p y) (p x) with h | h
  · exact Or.inl ⟨x,hx,hu,fun z hz => (hv z hz).trans h⟩
  · right
    refine ⟨y,hy,hv,fun z hz => ?_⟩
    linarith [hu z hz]

/-- The local interval [a,b] is a gap of upper normals.
The endpoints may be shared. The bounding marks need not themselves
be at the upper normals. -/
theorem enclose (ha : a ∈ A) (hb : b ∈ A) (hw : b-a < π)
    (hg : ∀ z ∈ A, a < z → b ≤ z) (hθ : θ ∈ B)
    (hl : a < θ) (hr : θ < b) (hu : ¬marked B A θ) :
    ∃ L R, marked B A L ∧ marked B A R ∧ a ≤ L ∧ L < θ ∧ θ < R ∧
      R ≤ b ∧ R-L < π ∧ (∀ z ∈ A, z < R → z ≤ L) := by
  let left := B.filter fun z => a ≤ z
  let right := B.filter fun z => z ≤ b
  have hleft : θ ∈ left := Finset.mem_filter.mpr ⟨hθ,hl.le⟩
  have hright : θ ∈ right := Finset.mem_filter.mpr ⟨hθ,hr.le⟩
  obtain ⟨L,hL,hmin⟩ := left.exists_min_image id ⟨θ,hleft⟩
  obtain ⟨R,hR,hmax⟩ := right.exists_max_image id ⟨θ,hright⟩
  obtain ⟨hLB,hLa⟩ := Finset.mem_filter.mp hL
  obtain ⟨hRB,hRb⟩ := Finset.mem_filter.mp hR
  have hLθ : L ≤ θ := hmin _ hleft
  have hRθ : θ ≤ R := hmax _ hright
  have mL : marked B A L := by
    by_cases he : L = a
    · exact ⟨hLB,Or.inl (he.symm ▸ ha)⟩
    have ha' : a ∉ B := fun h => he (le_antisymm (hmin _ (Finset.mem_filter.mpr ⟨h,le_rfl⟩)) hLa)
    refine ⟨hLB,Or.inr ⟨a,ha,ha',Or.inl ?_⟩⟩
    intro z hz he'
    rcases he' with ⟨_,_⟩ | ⟨h1,h2⟩
    · linarith
    rcases Finset.mem_union.mp hz with h | h
    · exact h2.not_ge (hmin z (Finset.mem_filter.mpr ⟨h,h1.le⟩))
    · linarith [hg z h h1]
  have mR : marked B A R := by
    by_cases he : R = b
    · exact ⟨hRB,Or.inl (he.symm ▸ hb)⟩
    have hb' : b ∉ B := fun h => he (le_antisymm hRb (hmax _ (Finset.mem_filter.mpr ⟨h,le_rfl⟩)))
    refine ⟨hRB,Or.inr ⟨b,hb,hb',Or.inl ?_⟩⟩
    intro z hz he'
    rcases he' with ⟨h1,h2⟩ | ⟨_,_⟩
    · rcases Finset.mem_union.mp hz with h | h
      · exact h1.not_ge (hmax z (Finset.mem_filter.mpr ⟨h,h2.le⟩))
      · linarith [hg z h (hl.trans (hRθ.trans_lt h1))]
    · linarith
  refine ⟨L,R,mL,mR,hLa,hLθ.lt_of_ne (fun he => hu (he ▸ mL)),
    hRθ.lt_of_ne (fun he => hu (he.symm ▸ mR)),hRb,by linarith,?_⟩
  · intro z hz hz'
    by_contra! hzL
    linarith [hg z hz (hLa.trans_lt hzL)]

/-- No interior event of this run can be the chosen root. This
justifies reading the lifted interval without crossing the origin. -/
theorem interior_unmarked {L R : ℝ} (hl : L ∈ B) (hr : R ∈ B)
    (hg : ∀ z ∈ A, z < R → z ≤ L) (hx : L < x) (hy : x < R) : ¬marked B A x := by
  rintro ⟨_,ha | ⟨y,ha,hb,hadj⟩⟩
  · exact hx.not_ge (hg _ ha hy)
  have hL := Finset.mem_union_left A hl
  have hR := Finset.mem_union_left A hr
  rcases lt_or_ge y R with h | h
  · have h' := (hg _ ha h).lt_of_ne (by rintro rfl; exact hb hl)
    rcases hadj with hn | hn
    · exact hn _ hL (Or.inr ⟨h',hx⟩)
    · rcases hn R hR hy.ne' h.ne' with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
  · have h' := h.lt_of_ne (by rintro rfl; exact hb hr)
    rcases hadj with hn | hn
    · exact hn _ hR (Or.inl ⟨hy,h'⟩)
    · rcases hn L hL hx.ne (by linarith) with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith

theorem marks_in_frame (c : Choice B A p 0) (hpos : 0 < θ)
    (ha : a ∈ A) (hb : b ∈ A) (hw : b-a < π) (hg : ∀ z ∈ A, a < z → b ≤ z)
    (hθ : θ ∈ B) (hl : a < θ) (hr : θ < b) (hp : p 0 < p θ) :
    ∃ L R, marked B A L ∧ marked B A R ∧ 0 ≤ L ∧ L < θ ∧ θ < R ∧ R-L < π ∧
      p L ≤ p 0 ∧ p R ≤ p 0 ∧ (∀ z ∈ A, z < R → z ≤ L) := by
  obtain ⟨L,R,hL,hR,_,hx,hy,_,hW,hgap⟩ := enclose ha hb hw hg hθ hl hr
    (fun m => hp.not_ge (c.bottom _ m))
  have h0 : 0 ≤ L := le_of_not_gt fun he =>
    interior_unmarked hL.1 hR.1 hgap he (hpos.trans hy) c.root
  exact ⟨L,R,hL,hR,h0,hx,hy,hW,c.bottom _ hL,c.bottom _ hR,hgap⟩

/-- A native face carrying a nonempty fan is marked. -/
theorem fan_root (hx : x ∈ B) (hy : y ∈ A) (hn : y ∉ B) (hadj : neighbor B A x y) :
    marked B A x := ⟨hx,Or.inr ⟨y,hy,hn,hadj⟩⟩

def split (L R : ℝ) := max (max L (R - π/2)) (min π (min R (L + π/2)))

variable {L R : ℝ}

theorem split_range (hl : L ≤ R) (hw : R-L < π) :
    L ≤ split L R ∧ split L R ≤ R ∧ split L R-L ≤ π/2 ∧ R-split L R ≤ π/2 := by
  have hlo : max L (R-π/2) ≤ min R (L+π/2) := by
    rw [max_le_iff,le_min_iff,le_min_iff]
    exact ⟨⟨hl,by linarith [pi_pos]⟩,⟨by linarith [pi_pos],by linarith⟩⟩
  have h1 : max L (R-π/2) ≤ split L R := le_max_left _ _
  have h2 : split L R ≤ min R (L+π/2) := max_le hlo (min_le_right _ _)
  rw [max_le_iff] at h1
  rw [le_min_iff] at h2
  exact ⟨h1.1,h2.1,by linarith [h2.2],by linarith [h1.2]⟩

theorem left_split (hl : L ≤ R) (hw : R-L < π) (ha : L < π/2) :
    split L R = min R (L+π/2) := by
  unfold split
  rw [min_eq_right (by exact (min_le_right R (L+π/2)).trans (by linarith) :
    min R (L+π/2) ≤ π),max_eq_right]
  rw [max_le_iff,le_min_iff,le_min_iff]
  exact ⟨⟨hl,by linarith [pi_pos]⟩,⟨by linarith [pi_pos],by linarith⟩⟩

theorem right_split (ha : 3*π/2 < R) :
    split L R = max L (R-π/2) := by
  unfold split
  apply max_eq_left
  exact (min_le_left _ _).trans ((show π ≤ R-π/2 by linarith).trans (le_max_right _ _))

theorem left_fan (h1 : R ≤ 2*π) (hw : R-L < π)
    (hl : L < x) (hr : x < R) (hx : x ≤ split L R) :
    x-L ≤ π/2 ∧ (L < π/2 ∨ (π/2 ≤ L ∧ x ≤ 3*π/2)) := by
  have h := hl.trans hr
  refine ⟨by linarith [(split_range h.le hw).2.2.1],?_⟩
  rcases lt_or_ge L (π/2) with hn | hn
  · exact Or.inl hn
  right
  refine ⟨hn,?_⟩
  by_cases he : R ≤ 3*π/2
  · exact hr.le.trans he
  rw [right_split (lt_of_not_ge he)] at hx
  rcases le_max_iff.mp hx with ha | ha <;> linarith

theorem right_fan (h0 : 0 ≤ L) (hw : R-L < π)
    (hl : L < x) (hr : x < R) (hx : split L R ≤ x) :
    R-x ≤ π/2 ∧ (2*π-R < π/2 ∨ (π/2 ≤ x ∧ R ≤ 3*π/2)) := by
  have h := hl.trans hr
  refine ⟨by linarith [(split_range h.le hw).2.2.2],?_⟩
  rcases lt_or_ge (2*π-R) (π/2) with hn | hn
  · exact Or.inl hn
  right
  refine ⟨?_,by linarith⟩
  by_cases he : π/2 ≤ L
  · exact he.trans hl.le
  rw [left_split h.le hw (lt_of_not_ge he)] at hx
  rcases min_le_iff.mp hx with ha | ha <;> linarith

theorem first_fan (h0 : 0 < x) (hx : x < R) (hr : R < π) :
    (x ≤ π/2 → x ≤ split 0 R ∧ split 0 R ≤ π) ∧
      (π/2 < x → R-x < π/2 ∧ π/2 < x ∧ R < 3*π/2) := by
  rw [left_split (h0.trans hx).le (by linarith) (by linarith [pi_pos]),zero_add]
  exact ⟨fun h => ⟨le_min hx.le h,(min_le_left _ _).trans hr.le⟩,
    fun h => ⟨by linarith,h,by linarith⟩⟩

end Prismatoid.Marks
