import PrismatoidPlaneMap

/-!
A nontrivial edge has at most two incident facets. On the first
facet the other two supporting equations are proportional, since
both vanish on a common line. Extending that equality to space
would express the third slack as a positive combination of the
first two, contradicting maximality of the third facet.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Disks

variable {K S T U : Set Space} {F G H : Space → Point} {a b c : Point}
  {p q r : Space} {f g : Point → ℝ}

theorem Aff.vanish (hf : Aff f) (ha : f a = 0) (hb : f b = 0) (t : ℝ) :
    f (AffineMap.lineMap a b t) = 0 := by
  rw [AffineMap.lineMap_apply_module,hf _ _ _ _ (sub_add_cancel ..),ha,hb]
  simp

theorem Aff.three (hf : Aff f) (hg : Aff g) (hn : a ≠ b) (ha : f a = 0)
    (hb : f b = 0) (hc : f c ≠ 0) (h₁ : g a = 0) (h₂ : g b = 0) (h₃ : g c = 0) :
    ∀ p, g p = 0 := by
  obtain ⟨x,hx⟩ := Directions.same_projection a b
  have h : proj x c ≠ proj x a := by
    intro he
    obtain ⟨t,rfl⟩ := on_line hn hx he
    exact hc (hf.vanish ha hb t)
  let Z := g ⁻¹' {0}
  have hz : Convex ℝ Z := hg.convex_preimage (convex_singleton _)
  have hi := noncollinear hz (show a ∈ Z from h₁) (show b ∈ Z from h₂)
    (show c ∈ Z from h₃) hn hx h
  have he := hg.unique (G := fun _ => 0) (by intro u v _ _ _; simp) hi (fun _ hp => hp)
  exact fun p => congrFun he p

theorem Panel.proportional (P : Panel K S F) (Q : Panel K T G) (R : Panel K U H)
    (hn : p ≠ q) (hp : p ∈ S ∩ T ∩ U) (hq : q ∈ S ∩ T ∩ U)
    (hr : r ∈ S) (hr' : Q.g r ≠ 0) :
    ∀ x ∈ S, R.g x = R.g r/Q.g r*Q.g x := by
  let k := R.g r/Q.g r
  let g := fun x => R.g x-k*Q.g x
  have hg : Aff g := by
    intro a b u v e
    simp only [g,R.side.aff _ _ _ _ e,Q.side.aff _ _ _ _ e,smul_eq_mul]
    ring
  have hz : ∀ x ∈ S ∩ T ∩ U, (Q.g ∘ P.back) (F x) = 0 ∧ (g ∘ P.back) (F x) = 0 := by
    intro x hx
    simp [g,P.back_on hx.1.1,(Q.side.zero.mp hx.1.2).2,(R.side.zero.mp hx.2).2]
  have h : ∀ x, (g ∘ P.back) x = 0 :=
    (Q.side.aff.comp P.back_aff).three (hg.comp P.back_aff)
      (fun he => hn (P.rigid.inj hp.1.1 hq.1.1 he)) (hz p hp).1 (hz q hq).1
      (c := F r) (by simpa only [Function.comp_apply,P.back_on hr] using hr')
      (hz p hp).2 (hz q hq).2 (by
        simp only [Function.comp_apply,P.back_on hr,g,k,div_mul_cancel₀ _ hr',sub_self])
  intro x hx
  have he := h (F x)
  rw [Function.comp_apply,P.back_on hx] at he
  exact sub_eq_zero.mp he

theorem Panel.triple (P : Panel K S F) (Q : Panel K T G) (R : Panel K U H)
    (hst : S ≠ T) (hsu : S ≠ U) (htu : T ≠ U) : (S ∩ T ∩ U).Subsingleton := by
  intro p hp q hq
  by_contra hn
  obtain ⟨a,ha,ha'⟩ := P.apart Q hst
  obtain ⟨b,hb,hb'⟩ := Q.apart P hst.symm
  let k := R.g a/Q.g a
  let g := fun x => R.g x-k*Q.g x
  have hg : Aff g := by
    intro x y u v e
    simp only [g,R.side.aff _ _ _ _ e,Q.side.aff _ _ _ _ e,smul_eq_mul]
    ring
  have hw (x) (hx : x ∈ S) : g x = 0 :=
    sub_eq_zero.mpr (P.proportional Q R hn hp hq ha ha'.ne' x hx)
  have hk : 0 ≤ k := div_nonneg (R.side.nn (P.side.zero.mp ha).1) ha'.le
  have hg' : 0 < g b := by
    have h : 0 < R.g b := by
      refine (R.side.nn (Q.side.zero.mp hb).1).lt_of_ne fun e => ?_
      have hz : g b = 0 := by simp [g,(Q.side.zero.mp hb).2,← e]
      apply htu
      apply Q.maximal R
      intro x hx
      have he := P.ratio hg hw hb'.ne' x
      simp only [g,(Q.side.zero.mp hx).2,hz,zero_div,zero_mul,mul_zero,sub_zero] at he
      exact R.side.zero.mpr ⟨(Q.side.zero.mp hx).1,he⟩
    simpa only [g,(Q.side.zero.mp hb).2,mul_zero,sub_zero] using h
  apply hsu.symm
  apply R.maximal P
  intro x hx
  obtain ⟨hK,hz⟩ := R.side.zero.mp hx
  have he := P.ratio hg hw hb'.ne' x
  have hle : g x ≤ 0 := sub_nonpos.mpr (hz.le.trans (mul_nonneg hk (Q.side.nn hK)))
  refine P.side.zero.mpr ⟨hK,(P.side.nn hK).antisymm' ?_⟩
  by_contra! hx'
  exact hle.not_gt (he.symm ▸ mul_pos (div_pos hg' hb') hx')

end Prismatoid.Solid

