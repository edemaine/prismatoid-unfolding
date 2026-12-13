import PrismatoidPanel

/-!
The inverse development of a closed facet extends to an isometry
of its whole plane. An affine equation valid on a facet is valid
on that entire plane.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {K S T : Set Space} {F G : Space → Point} {p q : Space}
  {f g : Space → ℝ} {a b : Point}

theorem Aff.offset (hf : Aff f) (p q r : Space) (t : ℝ) :
    f (p+t • (q-r)) = f p+t*(f q-f r) := by
  have h := hf.additive (q-r) r
  rw [sub_add_cancel] at h
  rw [hf.additive,hf.scaling,show f (q-r) = f q-f r+f 0 by linarith only [h]]
  ring

theorem Panel.congruent (P : Panel K S F) (a b : Point) :
    square (P.back a-P.back b) = FanMotion.sq (a-b) := by
  obtain ⟨o,ho⟩ := P.body.inside
  obtain ⟨t,ht,ha,hb⟩ := Aff.small ho a b
  have hm : ∀ x ∈ F '' S, P.back x ∈ S := by
    rintro _ ⟨p,hp,rfl⟩
    rwa [P.back_on hp]
  have h := (P.rigid _ (hm _ ha) _ (hm _ hb)).symm
  rw [P.project,P.project,P.back_aff.step,P.back_aff.step,add_sub_add_left_eq_sub,
    ← smul_sub,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,← smul_sub,
    sub_sub_sub_cancel_right] at h
  have h₁ (p : Space) : square (t • p) = t^2*square p := by
    simp only [square,FanMotion.sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have h₂ (x : Point) : FanMotion.sq (t • x) = t^2*FanMotion.sq x := by
    simp only [FanMotion.sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [h₁,h₂] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 ht.ne') h

theorem Panel.extend (P : Panel K S F) (hf : Aff f) (hg : Aff g)
    (hw : EqOn f g S) (hp : P.g p = 0) : f p = g p := by
  have he : (f ∘ P.back) = (g ∘ P.back) := by
    refine (hf.comp P.back_aff).unique (hg.comp P.back_aff) P.body.inside ?_
    rintro _ ⟨x,hx,rfl⟩
    simp only [Function.comp_apply,P.back_on hx]
    exact hw hx
  have h := congrFun he (F p)
  rwa [Function.comp_apply,Function.comp_apply,P.unproject hp] at h

theorem Panel.ratio (P : Panel K S F) (hf : Aff f)
    (hw : ∀ p ∈ S, f p = 0) (hq : P.g q ≠ 0) (p : Space) :
    f p = f q/P.g q*P.g p := by
  obtain ⟨a,ha⟩ := P.facet.nonempty
  let t := P.g p/P.g q
  have ha' : P.g a = 0 := (P.side.zero.mp ha).2
  have hz : P.g (p+t • (a-q)) = 0 := by
    rw [P.side.aff.offset,ha',zero_sub,mul_neg,show t*P.g q = P.g p from div_mul_cancel₀ _ hq]
    ring
  have he := P.extend hf (g := fun _ => 0) (by intro x y u v _; simp)
    (fun _ h => hw _ h) hz
  rw [hf.offset,hw a ha] at he
  calc
    _ = t*f q := by linarith only [he]
    _ = _ := by unfold t; ring

theorem Panel.maximal (P : Panel K S F) (Q : Panel K T G) (h : S ⊆ T) : S = T := by
  obtain ⟨q,hq,hq'⟩ := P.side.pos
  have he := P.ratio Q.side.aff (fun _ hp => (Q.side.zero.mp (h hp)).2) hq'.ne'
  have h₁ : Q.g q ≠ 0 := by
    intro hz
    obtain ⟨p,_,hp⟩ := Q.side.pos
    rw [he p,hz,zero_div,zero_mul] at hp
    exact lt_irrefl _ hp
  refine Set.Subset.antisymm h fun p hp => P.side.zero.mpr ⟨(Q.side.zero.mp hp).1,?_⟩
  exact (mul_eq_zero.mp ((he p).symm.trans (Q.side.zero.mp hp).2)).resolve_left
    (div_ne_zero h₁ hq'.ne')

theorem Panel.apart (P : Panel K S F) (Q : Panel K T G) (hn : S ≠ T) :
    ∃ p ∈ S, 0 < Q.g p := by
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp (mt (P.maximal Q) hn)
  have h := (P.side.zero.mp hp).1
  exact ⟨p,hp,(Q.side.nn h).lt_of_ne (fun e => hp' (Q.side.zero.mpr ⟨h,e.symm⟩))⟩

end Prismatoid.Solid

