import PrismatoidAssembly
import PrismatoidDevelopment

/-!
The prescribed-base supplement. Use g = s_A - s_B. The chosen root
minimizes g only over marked edges of B. In the new branch G = g 0 > 0.
The pivot of the pair of adjacent triangles is the origin.
-/

noncomputable section

namespace Prismatoid.Prescribed

open Real Development

variable {G q η δ β h L R x y z c a b : ℝ}

theorem direction_pair {q' len : ℝ} (he : q+q' = -len) (hl : 0 < len) :
    q ≤ 0 ∨ q' ≤ 0 := by
  by_cases hp : q ≤ 0
  · exact Or.inl hp
  · exact Or.inr (by linarith)

/-- A preceding mark lies in the same upper vertex cone. -/
theorem direction_single (hd : 0 < δ) (he : 0 < η) (hw : δ+η < π)
    (hm : G ≤ gap G q (-δ)) :
    G + gap G q η ≤ 0 ∨ q ≤ 0 := by
  by_cases hs : q ≤ 0
  · exact Or.inr hs
  left
  have hd' := sin_pos_of_pos_of_lt_pi hd (show δ < π by linarith)
  have he' := sin_pos_of_pos_of_lt_pi he (show η < π by linarith)
  have hw' := sin_pos_of_pos_of_lt_pi (add_pos hd he) hw
  unfold gap at hm ⊢
  rw [cos_neg,sin_neg] at hm
  have hG : G < 0 := by
    by_contra! h
    linarith only [hm,mul_le_mul_of_nonneg_left (cos_le_one δ) h,
      mul_pos (not_le.mp hs) hd']
  have htr : 0 ≤ sin (δ+η) + sin δ - sin η := by
    have heq := sin_sub (δ+η) δ
    rw [show (δ+η)-δ = η by ring] at heq
    linarith only [heq, mul_le_mul_of_nonneg_left (cos_le_one δ) hw'.le,
      mul_le_mul_of_nonneg_right (neg_one_le_cos (δ+η)) hd'.le]
  suffices (G + (G*cos η + q*sin η))*sin δ ≤ 0 from
    nonpos_of_mul_nonpos_left this hd'
  have ht := mul_nonpos_of_nonpos_of_nonneg hG.le htr
  rw [sin_add] at ht
  linarith only [ht, mul_le_mul_of_nonneg_right hm he'.le]

theorem positive_branch (he : 0 < η) (hw : η < π) (hq : q ≤ 0)
    (hp : 0 < G + gap G q η) :
    0 < G ∧ gap G q η < G := by
  have ht := mul_nonpos_of_nonpos_of_nonneg hq (sin_pos_of_pos_of_lt_pi he hw).le
  have h1 := cos_lt_cos_of_nonneg_of_le_pi le_rfl hw.le he
  rw [cos_zero] at h1
  unfold gap at hp ⊢
  have hG : 0 < G := by
    by_contra! hg
    linarith only [ht,hp,mul_nonpos_of_nonpos_of_nonneg hg
      (show 0 ≤ 1 + cos η by linarith [neg_one_le_cos η])]
  exact ⟨hG, by linarith only [ht,mul_lt_mul_of_pos_left h1 hG]⟩

theorem lower_interpolate (L x R a b c : ℝ) (hl : L < x) (hr : x < R)
    (hw : R-L < π) (hc : 0 ≤ c)
    (hL : c ≤ gap a b L) (hR : c ≤ gap a b R) :
    c ≤ gap a b x ∧ (c < gap a b R → c < gap a b x) := by
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) (show x-L < π by linarith)
  have ht := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hr) (show R-x < π by linarith)
  have hw' := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hl.trans hr)) hw
  have hsum : sin (R-L) ≤ sin (R-x)+sin (x-L) := by
    rw [show R-L = (R-x)+(x-L) by ring,sin_add]
    linarith only [mul_le_mul_of_nonneg_left (cos_le_one (x-L)) ht.le,
      mul_le_mul_of_nonneg_left (cos_le_one (R-x)) hs.le]
  have heq : gap a b x * sin (R-L) =
      gap a b L * sin (R-x) + gap a b R * sin (x-L) := by
    unfold gap
    rw [sin_sub,sin_sub,sin_sub]
    ring
  have hfirst := mul_le_mul_of_nonneg_right hL ht.le
  have hsum' := mul_le_mul_of_nonneg_left hsum hc
  constructor
  · apply le_of_mul_le_mul_right _ hw'
    linarith only [heq, hfirst, hsum', mul_le_mul_of_nonneg_right hR hs.le]
  · intro hd
    apply lt_of_mul_lt_mul_right _ hw'.le
    linarith only [heq, hfirst, hsum', mul_lt_mul_of_pos_right hd hs]

/-- Across an upper normal gap compare the same difference vector
a − b' with all bottom supporting lines. -/
theorem all_bottom {B A : Finset ℝ} {g : ℝ → ℝ}
    (hG : 0 ≤ G) (hm : ∀ v, Marks.marked B A v → G ≤ g v)
    (hL : L ∈ A) (hR : R ∈ A) (hw : R-L < π)
    (hg : ∀ z ∈ A, L < z → R ≤ z) (hx : x ∈ B) (hl : L < x) (hr : x < R)
    (hv : ∀ v ∈ B, L ≤ v → v ≤ R → g v ≤ gap a b v)
    (hactive : gap a b x = g x) : G ≤ g x := by
  by_cases h : Marks.marked B A x
  · exact hm x h
  obtain ⟨l,r,ml,mr,hl',hlx,hxr,hr',hwd,_⟩ :=
    Marks.enclose hL hR hw hg hx hl hr h
  have ul := (hm l ml).trans (hv l ml.1 hl' (hlx.trans hr).le)
  have ur := (hm r mr).trans (hv r mr.1 (hl.trans hxr).le hr')
  exact ((lower_interpolate l x r a b G hlx hxr hwd hG ul ur).1.trans_eq hactive)

/-- Actual rotation of the common rib in the positive-turn case. -/
theorem positive_turn (hh : 0 < h) (he : 0 < η) (hw : η < π)
    (hq : q ≤ 0) (hp : 0 < G + gap G q η)
    (hβ : tilt h G q 0 = β + tilt h G q η) :
    0 < β ∧ β < η ∧ β < π/2 := by
  have hL : 0 < ribLength h G q := Real.sqrt_pos.mpr (by positivity)
  have hsin := sin_pos_of_pos_of_lt_pi he hw
  have hc := cos_lt_cos_of_nonneg_of_le_pi he.le le_rfl hw
  rw [cos_pi] at hc
  have hq' : tang G q η < tang G q 0 := by
    have heq : (tang G q 0 - tang G q η)*(1+cos η) =
        (G + gap G q η)*sin η := by
      simp only [gap,tang,cos_zero,sin_zero]
      linarith only [congrArg (fun t => q*t) (sin_sq_add_cos_sq η)]
    apply sub_pos.mp
    exact pos_of_mul_pos_left (heq.symm ▸ mul_pos hp hsin) (by linarith)
  have tlo (x : ℝ) : -(π/2) < tilt h G q x := neg_pi_div_two_lt_arctan _
  have thi (x : ℝ) : tilt h G q x < π/2 := arctan_lt_pi_div_two _
  have hpos : 0 < β := by
    by_contra! hn
    have hs := sin_le_sin_of_le_of_le_pi_div_two (tlo 0).le (thi η).le
      (show tilt h G q 0 ≤ tilt h G q η by linarith)
    have hs' := mul_le_mul_of_nonneg_left hs hL.le
    rw [(rib_tilt hh G q 0).2,(rib_tilt hh G q η).2] at hs'
    exact hq'.not_ge hs'
  have hn : tilt h G q 0 ≤ 0 := by
    unfold tilt
    rw [show tang G q 0 = q by simp [tang]]
    exact arctan_le_zero.mpr (div_nonpos_of_nonpos_of_nonneg hq (H_pos hh _).le)
  have hb := bearing_mono hh G q he
  unfold bearing at hb
  exact ⟨hpos, by linarith, by linarith [tlo η]⟩

theorem hinge_height (hh : 0 < h)
    (hβ : tilt h G q 0 = β + tilt h G q η) :
    H h (gap G q η) = gap G q β + offset h G * cos β := by
  have h0 := (rib_tilt hh G q 0).1
  have ht := (rib_tilt hh G q 0).2
  rw [show gap G q 0 = G by simp [gap]] at h0
  rw [show tang G q 0 = q by simp [tang]] at ht
  rw [← (rib_tilt hh G q η).1, show tilt h G q η = tilt h G q 0 - β by linarith,
    cos_sub]
  simp only [offset,gap]
  linarith only [congrArg (fun z => z*cos β) h0,congrArg (fun z => z*sin β) ht]

/-- The only threatening bottom normals x are between η and 2β.
The projection of the exposed vertex at β must be below the
nonnegative part of g(η), by interpolation along its own vector. -/
theorem beyond_hinge {g g' : ℝ} (hh : 0 < h)
    (hb : β < η) (hx : η < x) (hw : x-β < π)
    (h0 : 0 < G) (h1 : g' < G) (h2 : G ≤ g)
    (he : gap a b η ≤ g') (ha : g ≤ gap a b x) :
    gap a b β + offset h g * cos (x-β) < H h g' := by
  let c := max 0 g'
  have hc : 0 ≤ c := le_max_left _ _
  have hc' : c < g := (max_lt h0 h1).trans_le h2
  have he' : gap a b β < c := by
    by_contra! hu
    have hd := hc'.trans_le ha
    exact ((lower_interpolate β η x a b c hb hx hw hc hu hd.le).2 hd).not_ge
      (he.trans (le_max_right _ _))
  have hu : offset h g * cos (x-β) ≤ offset h c :=
    le_trans (mul_le_of_le_one_right (offset_pos hh _).le (cos_le_one _))
      ((offset_anti hh).antitone hc'.le)
  have hH : H h c ≤ H h g' := by
    rcases le_total 0 g' with h' | h'
    · simp [c,max_eq_right h']
    · rw [show c = 0 by exact max_eq_left h']
      simp only [H, zero_pow (by decide : 2 ≠ 0),add_zero]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  linarith only [add_lt_add_of_lt_of_le he' hu,hH,show offset h c = H h c-c from rfl]

theorem native_tip_strict {g : ℝ} (hh : 0 < h)
    (hβ : tilt h G q 0 = β + tilt h G q η)
    (hη : 0 < η) (hw : η < π) (hq : q ≤ 0) (hp : 0 < G + gap G q η)
    (hx : η < x) (hfull : x < 2*π)
    (hb : gap a b β ≤ gap G q β) (he : gap a b η ≤ gap G q η)
    (hmin : G ≤ g) (ha : g ≤ gap a b x) :
    gap a b β + offset h g * cos (x-β) < H h (gap G q η) := by
  obtain ⟨h0,h1,h2⟩ := positive_turn hh hη hw hq hp hβ
  obtain ⟨hG,hg⟩ := positive_branch hη hw hq hp
  by_cases hs : x ≤ 2*β
  · exact beyond_hinge hh h1 hx (by linarith [pi_pos]) hG hg hmin he ha
  have hc : cos (x-β) < cos β := by
    by_cases hm : x-β ≤ π
    · exact cos_lt_cos_of_nonneg_of_le_pi h0.le hm (by linarith)
    · rw [← cos_sub_two_pi (x-β),← cos_neg (x-β-2*π)]
      exact cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith) (by linarith)
  have hpos : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith,h2⟩
  rw [hinge_height hh hβ]
  exact add_lt_add_of_le_of_lt hb ((mul_lt_mul_of_pos_left hc (offset_pos hh g)).trans_le
    (mul_le_mul_of_nonneg_right ((offset_anti hh).antitone hmin) hpos.le))

theorem forward_split (hb : 0 ≤ β)
    (hw : R-L < π) (hR : R ≤ 2*π) (hl : L < x) (hr : x < R)
    (hx : x ≤ Marks.split L R) :
    x-L ≤ π/2 ∧ (L-β < π/2 ∨ (β+π/2 ≤ L ∧ x ≤ β+3*π/2)) := by
  obtain ⟨hd,h⟩ := Marks.left_fan hR hw hl hr hx
  refine ⟨hd,?_⟩
  rcases h with h | h
  · exact Or.inl (by linarith)
  · by_cases hj : β+π/2 ≤ L
    · exact Or.inr ⟨hj,by linarith [h.2]⟩
    · exact Or.inl (by linarith)

theorem reverse_split (hu : β < π/2) (he : β ≤ L)
    (hw : R-L < π) (hl : L < x) (hr : x < R)
    (hx : Marks.split L R ≤ x) :
    R-x ≤ π/2 ∧ (2*π-R+β < π/2 ∨ (β+π/2 ≤ x ∧ R ≤ β+3*π/2)) := by
  refine ⟨by linarith [(Marks.split_range (hl.trans hr).le hw).2.2.2],?_⟩
  rcases lt_or_ge (β+3*π/2) R with hn | hn
  · exact Or.inl (by linarith)
  right
  refine ⟨?_,hn⟩
  have ht := (le_max_right (max L (R-π/2)) (min π (min R (L+π/2)))).trans hx
  rcases min_le_iff.mp ht with ht | ht
  · linarith
  rcases min_le_iff.mp ht with ht | ht <;> linarith


end Prismatoid.Prescribed
