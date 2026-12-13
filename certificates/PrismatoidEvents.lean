import PrismatoidReverseCycle

/-!
The cyclic event lists in the chart of the chosen bottom edge.
Both ends of the chart are inserted as sentinels. They already
belong to the chosen bottom edge. In the upper list they can be
artificial. They are never counted as new upper triangles.
-/

noncomputable section

namespace Prismatoid.Events

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal

variable {B A : Set Point} {s t : Finset ℝ} {ℓ : ℝ → ℝ}
variable {x y L R i j k : ℝ} {a b : Point}

def Full (B : Set Point) := ∀ x, ∃ a ∈ B, ∃ b ∈ B, proj x a < proj x b

theorem Full.mirror (w : Full B) (k : ℝ) : Full (Reversal.mirror k '' B) := by
  intro x
  obtain ⟨a,ha,b,hb,he⟩ := w (-x)
  refine ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,?_⟩
  simpa only [neg_neg] using
    (show proj (- -x) (Reversal.mirror k a) < proj (- -x) (Reversal.mirror k b) by
      rw [negative,negative]
      exact sub_lt_sub_right he _)

theorem Full.apart (w : Full B) (h : Supports B x a) (h' : Supports B (x+π) a) : False := by
  obtain ⟨b,hb,c,hc,he⟩ := w x
  have hm : ∀ p, proj (x+π) p = -proj x p := by
    intro p
    simp [proj]
    ring
  have hh := h'.2 b hb
  rw [hm,hm,neg_le_neg_iff] at hh
  exact (hh.trans_lt (he.trans_le (h.2 _ hc))).false

theorem Full.width (w : Full B) (hl : L ≤ R)
    (h : ∀ x ∈ Icc L R, Supports B x a) : R-L < π := by
  by_contra! hw
  exact w.apart (h L ⟨le_rfl,hl⟩) (h (L+π) ⟨by linarith [pi_pos],by linarith⟩)

def closed (s : Finset ℝ) := insert 0 (insert (2*π) s)
def reverse (s : Finset ℝ) := s.image back

structure ListOK (s : Finset ℝ) : Prop where
  start : 0 ∈ s
  stop : 2*π ∈ s
  range : ∀ x ∈ s, x ∈ Icc 0 (2*π)

structure Gap (s : Finset ℝ) (L R : ℝ) : Prop where
  left : L ∈ s
  right : R ∈ s
  order : L < R
  empty : ∀ x ∈ s, x < R → x ≤ L

theorem Gap.unique (w : Gap s L R) (w' : Gap s i j)
    (h : x ∈ Ioo L R) (h' : x ∈ Ioo i j) : L = i ∧ R = j := by
  have hL := (w'.empty _ w.left (h.1.trans h'.2)).antisymm (w.empty _ w'.left (h'.1.trans h.2))
  refine ⟨hL,?_⟩
  rcases lt_trichotomy R j with hu | hu | hu
  · exact (w'.order.not_ge (by linarith [w'.empty _ w.right hu,w.order])).elim
  · exact hu
  · exact (w.order.not_ge (by linarith [w.empty _ w'.right hu,w'.order])).elim

theorem Gap.not_mem (w : Gap s L R) (h : x ∈ Ioo L R) : x ∉ s :=
  fun hm => h.1.not_ge (w.empty x hm h.2)

theorem reverse_mem : back x ∈ reverse s ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    have e : y = x := by simpa only [back_back] using congrArg back he
    exact e ▸ hy
  · exact fun h => Finset.mem_image_of_mem _ h

theorem reverse_iff : x ∈ reverse s ↔ back x ∈ s := by
  simpa only [back_back] using (reverse_mem (x := back x) (s := s))

theorem ListOK.rev (c : ListOK s) : ListOK (reverse s) := by
  refine ⟨reverse_iff.mpr (by rw [back_zero]; exact c.stop),
          reverse_iff.mpr (by rw [back_end]; exact c.start),?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨sub_nonneg.mpr (c.range _ hy).2,sub_le_self _ (c.range _ hy).1⟩

theorem Gap.rev (w : Gap s L R) : Gap (reverse s) (back R) (back L) := by
  refine ⟨reverse_mem.mpr w.right,reverse_mem.mpr w.left,back_lt.mpr w.order,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact fun h => back_le.mpr (le_of_not_gt fun h' => (back_lt.mp h).not_ge (w.empty _ hy h'))

theorem ListOK.pair (c : ListOK s) (hx : x ∈ Ioo 0 (2*π)) (hn : x ∉ s) :
    ∃ L R, Gap s L R ∧ x ∈ Ioo L R := by
  obtain ⟨L,hL,hm⟩ := (s.filter (· < x)).exists_max_image id
    ⟨_,Finset.mem_filter.mpr ⟨c.start,hx.1⟩⟩
  obtain ⟨R,hR,hn'⟩ := (s.filter (x < ·)).exists_min_image id
    ⟨_,Finset.mem_filter.mpr ⟨c.stop,hx.2⟩⟩
  obtain ⟨hl,h₁⟩ := Finset.mem_filter.mp hL
  obtain ⟨hr,h₂⟩ := Finset.mem_filter.mp hR
  refine ⟨L,R,⟨hl,hr,h₁.trans h₂,?_⟩,h₁,h₂⟩
  intro i hi hi'
  rcases lt_trichotomy i x with h | h | h
  · exact hm i (Finset.mem_filter.mpr ⟨hi,h⟩)
  · exact (hn (h ▸ hi)).elim
  exact (hi'.not_ge (hn' i (Finset.mem_filter.mpr ⟨hi,h⟩))).elim

theorem closed_ok (c : Cycle s ℓ) : ListOK (closed s) := by
  refine ⟨by simp [closed],by simp [closed],?_⟩
  intro i hi
  simp only [closed,Finset.mem_insert] at hi
  rcases hi with e | e | h
  · exact ⟨e.ge,by linarith [pi_pos]⟩
  · exact ⟨by linarith [pi_pos],e.le⟩
  · exact c.cap.angle _ h

theorem in_closed (hx : x ∈ Ioo 0 (2*π)) : x ∈ closed s ↔ x ∈ s := by
  simp [closed,hx.1.ne',hx.2.ne]

theorem closed_rev (c : Cycle s ℓ) : closed (rev s) = reverse (closed s) := by
  ext i
  have h := closed_ok c
  have h' := closed_ok (reverse_cycle c)
  by_cases hl : i = 0
  · rw [hl]
    exact iff_of_true h'.start h.rev.start
  by_cases hr : i = 2*π
  · rw [hr]
    exact iff_of_true h'.stop h.rev.stop
  by_cases ho : i ∈ Icc 0 (2*π)
  · have hx : i ∈ Ioo 0 (2*π) := ⟨ho.1.lt_of_ne (Ne.symm hl),ho.2.lt_of_ne hr⟩
    have hy : back i ∈ Ioo 0 (2*π) := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
    rw [in_closed hx,reverse_iff,in_closed hy,← in_rev_mid c hy,back_back]
  · exact iff_of_false (fun hi => ho (h'.range i hi)) (fun hi => ho (h.rev.range i hi))

theorem Gap.vertex (w : Gap (closed s) L R) (c : Cycle s ℓ) :
    ∀ x ∈ Icc L R, Supports (body s ℓ) x (before s ℓ R) := by
  have hL := (closed_ok c).range _ w.left
  have hR := (closed_ok c).range _ w.right
  intro x hx
  rcases hx.2.eq_or_lt with e | h
  · rw [e]
    exact c.exposed hR
  · rw [← after_eq_before h (fun i hi h' => (w.empty i
      (by simp [closed,hi]) h').trans hx.1)]
    exact (c.outgoing ⟨hL.1.trans hx.1,h.trans_le hR.2⟩).1

theorem Gap.width (w : Gap (closed s) L R) (c : Cycle s ℓ) (hf : Full (body s ℓ)) :
    R-L < π := hf.width w.order.le (w.vertex c)

theorem precedes (hL : L ∈ s) (hi : i ∈ s) (hx : L < i) :
    ∃ R, Gap s L R ∧ R ≤ i := by
  obtain ⟨R,hR,hm⟩ := (s.filter (L < ·)).exists_min_image id
    ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩⟩
  obtain ⟨hr,he⟩ := Finset.mem_filter.mp hR
  exact ⟨R,⟨hL,hr,he,fun j hj h => le_of_not_gt (fun h' =>
    h.not_ge (hm j (Finset.mem_filter.mpr ⟨hj,h'⟩)))⟩,hm i (Finset.mem_filter.mpr ⟨hi,hx⟩)⟩

theorem follows (hi : i ∈ s) (hR : R ∈ s) (hx : i < R) :
    ∃ L, Gap s L R ∧ i ≤ L := by
  obtain ⟨L,hL,hm⟩ := (s.filter (· < R)).exists_max_image id
    ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩⟩
  obtain ⟨hl,he⟩ := Finset.mem_filter.mp hL
  exact ⟨L,⟨hl,hR,he,fun j hj h => hm j (Finset.mem_filter.mpr ⟨hj,h⟩)⟩,
    hm i (Finset.mem_filter.mpr ⟨hi,hx⟩)⟩

theorem Gap.left_mark (w : Gap s L R) (hi : i ∈ t) (hx : i ∈ Ioo L R) :
    Marks.marked s t L := by
  obtain ⟨j,hj,hmin⟩ := (t.filter (L < ·)).exists_min_image id
    ⟨i,Finset.mem_filter.mpr ⟨hi,hx.1⟩⟩
  obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hj
  have hji : j ≤ i := hmin _ (Finset.mem_filter.mpr ⟨hi,hx.1⟩)
  have hr := hji.trans_lt hx.2
  refine ⟨w.left,Or.inr ⟨j,hm,w.not_mem ⟨hl,hr⟩,Or.inl ?_⟩⟩
  intro z hz h
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rcases Finset.mem_union.mp hz with hb | ha
    · exact w.not_mem ⟨h₁,h₂.trans hr⟩ hb
    · exact h₂.not_ge (hmin z (Finset.mem_filter.mpr ⟨ha,h₁⟩))
  · exact (hl.trans (h₁.trans h₂)).false

theorem reverse_union (s t : Finset ℝ) : reverse (s ∪ t) = reverse s ∪ reverse t :=
  Finset.image_union _ _

theorem between : Marks.between (back x) (back y) (back i) ↔ Marks.between x y i := by
  simp only [Marks.between,back_lt]
  tauto

theorem neighbor (h : Marks.neighbor s t x y) :
    Marks.neighbor (reverse s) (reverse t) (back x) (back y) := by
  rw [Marks.neighbor,← reverse_union]
  rcases h with h | h
  · left
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact fun hm => h i hi (between.mp hm)
  · right
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    intro hx hy
    exact between.mpr (h i hi (fun e => hx (congrArg back e)) (fun e => hy (congrArg back e)))

theorem reverse_reverse (s : Finset ℝ) : reverse (reverse s) = s := by
  ext
  rw [reverse_iff,reverse_mem]

theorem mark_back (h : Marks.marked s t x) :
    Marks.marked (reverse s) (reverse t) (back x) := by
  refine ⟨reverse_mem.mpr h.1,?_⟩
  rcases h.2 with h | ⟨y,hy,hn,hm⟩
  · exact Or.inl (reverse_mem.mpr h)
  · exact Or.inr ⟨_,reverse_mem.mpr hy,mt reverse_mem.mp hn,neighbor hm⟩

theorem Gap.right_mark (w : Gap s L R) (hi : i ∈ t) (hx : i ∈ Ioo L R) :
    Marks.marked s t R := by
  simpa only [reverse_reverse,back_back] using mark_back (w.rev.left_mark (reverse_mem.mpr hi)
    ⟨back_lt.mpr hx.2,back_lt.mpr hx.1⟩)

end Prismatoid.Events

