import PrismatoidRecover

/-!
An angular change of origin on (0,2π]. The cyclic adjacency and
mark tests are independent of the location of the seam.
-/

noncomputable section

namespace Prismatoid.Circular

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions

variable {s t : Finset ℝ} {x y z a : ℝ}

def wrap (a x : ℝ) := if x ≤ a then x-a+2*π else x-a

def oneTurn (s : Finset ℝ) := ∀ i ∈ s, i ∈ Ioc 0 (2*π)

def middle (x z y : ℝ) := (x < z ∧ z < y) ∨ (z < y ∧ y < x) ∨ (y < x ∧ x < z)

theorem wrap_range (ha : a ∈ Icc 0 (2*π)) (hx : x ∈ Ioc 0 (2*π)) :
    wrap a x ∈ Ioc 0 (2*π) := by
  unfold wrap
  split <;> constructor <;> linarith [ha.1,ha.2,hx.1,hx.2]

theorem wrap_back (ha : a ∈ Icc 0 (2*π)) (hx : x ∈ Ioc 0 (2*π)) :
    wrap (back a) (wrap a x) = x := by
  unfold wrap back
  split_ifs <;> linarith [ha.1,ha.2,hx.1,hx.2]

theorem wrap_inj (ha : a ∈ Icc 0 (2*π)) (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π))
    (he : wrap a x = wrap a y) : x = y := by
  simpa only [wrap_back ha hx,wrap_back ha hy] using congrArg (wrap (back a)) he

theorem wrap_root (a : ℝ) : wrap a a = 2*π := by simp [wrap]

theorem wrap_proj (a x : ℝ) (p : Point) : proj (wrap a x) p = proj (x-a) p := by
  unfold wrap
  split <;> simp [proj]

theorem middle_rotate {x y z : ℝ} (h : middle x y z) : middle y z x :=
  h.elim (fun e => Or.inr (Or.inr e)) (fun e => e.elim
    (fun k => Or.inl k) (fun k => Or.inr (Or.inl k)))

theorem rotate_chain (hx : x ∈ Ioc 0 (2*π)) (hz : z ∈ Ioc 0 (2*π))
    (h : x < y ∧ y < z) : middle (wrap a x) (wrap a y) (wrap a z) := by
  unfold wrap
  by_cases h₀ : z ≤ a
  · rw [ite_eq_left h₀,ite_eq_left (h.2.le.trans h₀),ite_eq_left ((h.1.trans h.2).le.trans h₀)]
    exact Or.inl ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [ite_eq_right h₀]
  by_cases h₁ : y ≤ a
  · rw [ite_eq_left h₁,ite_eq_left (h.1.le.trans h₁)]
    exact Or.inr (Or.inr ⟨by linarith [hx.1,hz.2],by linarith [h.1]⟩)
  rw [ite_eq_right h₁]
  split
  · exact Or.inr (Or.inl ⟨by linarith [h.2],by linarith [hx.1,hz.2]⟩)
  · exact Or.inl ⟨by linarith [h.1],by linarith [h.2]⟩

theorem wrap_middle (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π))
    (hz : z ∈ Ioc 0 (2*π)) (h : middle x y z) : middle (wrap a x) (wrap a y) (wrap a z) := by
  rcases h with h | h | h
  · exact rotate_chain hx hz h
  · exact middle_rotate (middle_rotate (rotate_chain hy hx h))
  · exact middle_rotate (rotate_chain hz hy h)

theorem middle_iff (ha : a ∈ Icc 0 (2*π)) (hx : x ∈ Ioc 0 (2*π))
    (hy : y ∈ Ioc 0 (2*π)) (hz : z ∈ Ioc 0 (2*π)) :
    middle (wrap a x) (wrap a y) (wrap a z) ↔ middle x y z := by
  refine ⟨fun h => ?_,wrap_middle hx hy hz⟩
  have h' := wrap_middle (a := back a) (wrap_range ha hx) (wrap_range ha hy) (wrap_range ha hz) h
  rwa [wrap_back ha hx,wrap_back ha hy,wrap_back ha hz] at h'

def clear (s : Finset ℝ) (x y : ℝ) := ∀ z ∈ s, ¬middle x z y

theorem clear_up (ho : x < y) : clear s x y ↔ ∀ z ∈ s, ¬Marks.between x y z := by
  unfold clear middle Marks.between
  constructor <;> intro h z hz <;> specialize h z hz <;> grind

theorem clear_down (ho : x < y) :
    clear s y x ↔ ∀ z ∈ s, z ≠ x → z ≠ y → Marks.between x y z := by
  unfold clear middle Marks.between
  constructor <;> intro h z hz <;> specialize h z hz <;> grind

theorem circular_neighbor (hne : x ≠ y) :
    Marks.neighbor s t x y ↔ clear (s ∪ t) x y ∨ clear (s ∪ t) y x := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [clear_up h,clear_down h]; rfl
  · rw [clear_up h,clear_down h,or_comm]
    unfold Marks.neighbor Marks.between
    simp only [or_comm (a := y < _ ∧ _ < x)]
    refine or_congr_right ?_
    exact ⟨fun w i hi h₁ h₂ => w i hi h₂ h₁,fun w i hi h₁ h₂ => w i hi h₂ h₁⟩

theorem wrap_clear (ha : a ∈ Icc 0 (2*π)) (hs : oneTurn s)
    (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π)) :
    clear (s.image (wrap a)) (wrap a x) (wrap a y) ↔ clear s x y := by
  constructor
  · intro h z hz hm
    exact h _ (Finset.mem_image_of_mem _ hz) (wrap_middle hx (hs z hz) hy hm)
  · intro h z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact fun hm => h u hu ((middle_iff ha hx (hs u hu) hy).mp hm)

theorem wrap_neighbor (ha : a ∈ Icc 0 (2*π)) (hs : oneTurn s) (ht : oneTurn t)
    (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π)) (hne : x ≠ y) :
    Marks.neighbor (s.image (wrap a)) (t.image (wrap a)) (wrap a x) (wrap a y) ↔
      Marks.neighbor s t x y := by
  have hu : oneTurn (s ∪ t) := fun i hi => (Finset.mem_union.mp hi).elim (hs i) (ht i)
  rw [circular_neighbor (mt (wrap_inj ha hx hy) hne),circular_neighbor hne,← Finset.image_union,
    wrap_clear ha hu hx hy,wrap_clear ha hu hy hx]

theorem wrap_mem (ha : a ∈ Icc 0 (2*π)) (hs : oneTurn s) (hx : x ∈ Ioc 0 (2*π)) :
    wrap a x ∈ s.image (wrap a) ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact wrap_inj ha (hs _ hi) hx he ▸ hi
  · exact Finset.mem_image_of_mem _

theorem mark_iff (ha : a ∈ Icc 0 (2*π)) (hs : oneTurn s) (ht : oneTurn t)
    (hx : x ∈ Ioc 0 (2*π)) :
    Marks.marked (s.image (wrap a)) (t.image (wrap a)) (wrap a x) ↔ Marks.marked s t x := by
  rw [Marks.marked,Marks.marked,wrap_mem ha hs hx,wrap_mem ha ht hx]
  refine and_congr_right fun hi => or_congr_right ?_
  constructor
  · rintro ⟨z,hz,hn,he⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [wrap_mem ha hs (ht _ hy)] at hn
    exact ⟨y,hy,hn,(wrap_neighbor ha hs ht hx (ht _ hy) (fun h => hn (h ▸ hi))).mp he⟩
  · rintro ⟨y,hy,hn,he⟩
    exact ⟨_,Finset.mem_image_of_mem _ hy,mt (wrap_mem ha hs (ht _ hy)).mp hn,
      (wrap_neighbor ha hs ht hx (ht _ hy) (fun h => hn (h ▸ hi))).mpr he⟩

end Prismatoid.Circular

