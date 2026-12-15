import PrismatoidCircular

/-!
Passing from genuine half-open lists to closed charts. An artificial
endpoint can only mark itself. Conversely, a true marked root has a
shared edge or an adjacent upper triangle in one of the two frames.
-/

noncomputable section

namespace Prismatoid.Circular

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {s t : Finset ℝ} {x y : ℝ} {c : Chart}

theorem subset_closed (s : Finset ℝ) : s ⊆ closed s := by
  intro i hi
  simp [closed,hi]

theorem in_turn (hx : x ∈ closed s) (hh : 0 < x) (he : 2*π ∈ s) : x ∈ s := by
  simp only [closed,Finset.mem_insert] at hx
  rcases hx with hx | hx | hx
  · exact (hh.ne' hx).elim
  · exact hx.symm ▸ he
  · exact hx

theorem real_mark (hx : x ∈ Ioo 0 (2*π)) (hm : Marks.marked (closed s) (closed t) x) :
    Marks.marked s t x := by
  refine ⟨(in_closed hx).mp hm.1,?_⟩
  rcases hm.2 with hm | ⟨y,hy,hn,he⟩
  · exact Or.inl ((in_closed hx).mp hm)
  have ht : y ∈ t := by
    simp only [closed,Finset.mem_insert] at hy hn
    tauto
  have hu : s ∪ t ⊆ closed s ∪ closed t := Finset.union_subset_union (subset_closed _) (subset_closed _)
  refine Or.inr ⟨y,ht,fun h => hn (subset_closed _ h),?_⟩
  rcases he with he | he
  · exact Or.inl fun z hz => he _ (hu hz)
  · exact Or.inr fun z hz => he _ (hu hz)

theorem root_of_mark (c : Chart) (ht : c.t = closed s)
    (hm : Marks.marked s c.s (2*π)) : c.MarkedRoot := by
  by_cases hu : 2*π ∈ c.s
  · exact Or.inl hu
  obtain ⟨y,hy,hn,he⟩ := hm.2.resolve_left hu
  have h₀ := Reversal.full c.cap hy
  have h₁ : y < 2*π := h₀.2.lt_of_ne (fun h => hn (h.symm ▸ hm.1))
  right
  rcases he with he | he
  · right
    have low (i : ℝ) (hi : i ∈ s ∪ c.s) (h : i < 2*π) : i ≤ y :=
      le_of_not_gt fun h' => he _ hi (Or.inr ⟨h',h⟩)
    refine ⟨back y,mt (in_rev_end c.cap).mp hu,
      (in_rev_mid c.cap ⟨h₀.1,h₁⟩).mpr hy,?_,?_⟩
    · intro i hi
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (show i ∈ rev c.s from hi)
      have hn' : z ≠ 2*π := fun e => hu (e ▸ hz)
      rw [turnBack,ite_eq_right hn']
      exact back_le.mpr (low _ (Finset.mem_union_right _ hz)
        ((Reversal.full c.cap hz).2.lt_of_ne hn'))
    · intro i hi
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (show i ∈ reverse c.t from hi)
      intro h
      apply back_lt.mpr
      rcases (c.base.list.range _ hz).1.eq_or_lt with e | e
      · rw [← e]; exact h₀.1
      rw [ht] at hz
      have hz' := in_turn hz e hm.1
      exact (low _ (Finset.mem_union_left _ hz') (sub_pos.mp h)).lt_of_ne (fun h => hn (h ▸ hz'))
  · left
    have high (i : ℝ) (hi : i ∈ s ∪ c.s) (h : i ≠ y) : y < i := by
      by_cases h' : i = 2*π
      · exact h'.symm ▸ h₁
      rcases he i hi h' h with ⟨h₂,h₃⟩ | h₂
      · exact (h₁.not_ge (h₂.trans h₃).le).elim
      · exact h₂.1
    refine ⟨y,hu,hy,?_,?_⟩
    · intro i hi
      rcases eq_or_ne i y with e | e
      · exact e.ge
      · exact (high _ (Finset.mem_union_right _ hi) e).le
    · intro i hi h
      rw [ht] at hi
      have hi' := in_turn hi h hm.1
      exact high _ (Finset.mem_union_left _ hi') (fun e => hn (e ▸ hi'))

end Prismatoid.Circular

