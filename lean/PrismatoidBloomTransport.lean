import PrismatoidBloomCompose
import PrismatoidGraphExact
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
Pass from the indexed coordinate motion to the actual supporting
faces of the solid, preserving the rigidity and contact relation.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Solid Euclid

variable {I : Type*} {valid : I → Prop} {V : I → Set Space}
variable {R : I → I → Prop} {F : I → Space → Point} {r : I} {K : Set Space}

def admissible (V : I → Set Space) (R : I → I → Prop) (m : I → Space → Space) : Prop :=
  (∀ i, ∀ p ∈ V i, ∀ q ∈ V i, square (m i p - m i q) = square (p-q)) ∧
  (∀ i j, R i j → ∀ p ∈ V i ∩ V j, m i p = m j p)

theorem admissible_congr {a b : I → Space → Space}
    (h : admissible V R a) (he : ∀ i, EqOn (a i) (b i) (V i)) : admissible V R b := by
  refine ⟨?_,?_⟩
  · intro i p hp q hq
    rw [← he i hp,← he i hq]
    exact h.1 i p hp q hq
  · intro i j hr p hp
    rw [← he i hp.1,← he j hp.2]
    exact h.2 i j hr p hp

theorem MotionBetween.finish_admissible {a b : I → Space → Space}
    (m : MotionBetween V (admissible V R) a b) : admissible V R b :=
  admissible_congr (m.allowed 1 (by simp)) m.finish

/-- A motion from the original positions to the prescribed flat
placement in product coordinates. -/
abbrev LayoutOpening (V : I → Set Space) (R : I → I → Prop) (F : I → Space → Point)
    (valid : I → Prop) :=
  MotionBetween (fun i : Subtype valid => V i.val)
    (admissible (fun i : Subtype valid => V i.val) (fun i j : Subtype valid => R i.val j.val))
    (fun _ => id) (fun i p => lift 0 (F i.val p))

theorem level_isometry : Isometry (Spec.level 0) := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨p,rfl⟩ := xy.surjective p
  obtain ⟨q,rfl⟩ := xy.surjective q
  rw [← xyz_lift,← xyz_lift,dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [xy_sub,xyz_sub,xy_sq,xyz_sq]
  simp [square,lift]

def tableEmbedding : Spec.Plane →ᵃⁱ[ℝ] Spec.Space :=
  level_isometry.affineIsometryOfStrictConvexSpace

theorem restore_dist_sq (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (p q : Space) :
    dist (Layout.restore g p) (Layout.restore g q) ^ 2 = square (p-q) := by
  change dist (g (xyz p)) (g (xyz q)) ^ 2 = _
  rw [g.dist_map,dist_eq_norm,xyz_sub,xyz_sq]

theorem to_plane_isometry {E : Point → Space}
    (hE : ∀ p q, square (E p-E q) = FanMotion.sq (p-q)) :
    Isometry (xyz ∘ E ∘ xy.symm) := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨p,rfl⟩ := xy.surjective p
  obtain ⟨q,rfl⟩ := xy.surjective q
  simp only [Function.comp_apply,Homeomorph.symm_apply_apply,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [xyz_sub,xy_sub,xyz_sq,xy_sq]
  exact hE p q

def layoutPosition (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (position : ℝ → Subtype valid → Space → Space) :
    ℝ → Spec.Faces (Layout.restore g '' K) → Spec.Space → Spec.Space :=
  fun t i p => Layout.restore g (position t (M.index g i) ((Layout.restore g).symm p))

theorem layout_blooming_in (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (E : Point → Space) (hE : ∀ p q, square (E p-E q) = FanMotion.sq (p-q))
    (m : MotionBetween (fun i : Subtype valid => V i.val)
      (admissible (fun i : Subtype valid => V i.val) (fun i j : Subtype valid => R i.val j.val))
      (fun _ => id) (fun i p => E (F i.val p))) :
    (M.graphNet g).IsBlooming (layoutPosition M g m.position)
      (g.toAffineIsometry.comp (to_plane_isometry hE).affineIsometryOfStrictConvexSpace) := by
  let J := M.index g
  let S := Layout.restore g
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    exact S.continuous.comp_continuousOn ((m.continuous (J i)).comp
      (continuous_fst.prodMk (S.symm.continuous.comp continuous_snd)).continuousOn
      (fun _ hz => ⟨hz.1,M.present g hz.2⟩))
  · intro t ht i p hp q hq
    change dist (S (m.position t (J i) (S.symm p))) (S (m.position t (J i) (S.symm q))) = dist p q
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [restore_dist_sq,← S.apply_symm_apply p,← S.apply_symm_apply q]
    rw [S.symm_apply_apply,S.symm_apply_apply,restore_dist_sq]
    exact (m.allowed t ht).1 _ _ (M.present g hp) _ (M.present g hq)
  · intro t ht i j he p hp
    change S (m.position t (J i) (S.symm p)) = S (m.position t (J j) (S.symm p))
    apply congrArg S
    rcases (M.hinge_iff g).mp he with ha | ha
    · exact (m.allowed t ht).2 _ _ ha _ ⟨M.present g hp.1,M.present g hp.2⟩
    · exact ((m.allowed t ht).2 _ _ ha _ ⟨M.present g hp.2,M.present g hp.1⟩).symm
  · intro i p hp
    have hx := M.present g hp
    constructor
    · change S (m.position 0 (J i) (S.symm p)) = p
      rw [m.start _ _ hx,id_eq,S.apply_symm_apply]
    · change S (m.position 1 (J i) (S.symm p)) = _
      rw [m.finish _ _ hx]
      change g (xyz (E (F (J i).val (S.symm p)))) =
        g (xyz (E (xy.symm (xy (F (J i).val (S.symm p))))))
      rw [Homeomorph.symm_apply_apply]
  · intro s hs t ht hst i j p hp q hq he
    apply congrArg S
    exact m.contacts s hs t ht hst _ _ _ (M.present g hp) _ (M.present g hq) (S.injective he)

theorem layout_monotone (M : Layout K valid V R r F)
    (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (E : Point → Space)
    (m : MotionBetween (fun i : Subtype valid => V i.val)
      (admissible (fun i : Subtype valid => V i.val) (fun i j => R i.val j.val))
      (fun _ => id) (fun i p => E (F i.val p)))
    (monotone : m.MonotoneHinges (fun i j => R i.val j.val) (fun p q => square (p-q))) :
    ∀ i j, (M.graphNet g).hinges.Adj i j → ∀ p ∈ i.val, ∀ q ∈ j.val,
      MonotoneOn (fun t => dist (layoutPosition M g m.position t i p)
        (layoutPosition M g m.position t j q)) (Icc (0 : ℝ) 1) := by
  intro i j edge p hp q hq
  let S := Layout.restore g
  let J := M.index g
  have forward {i j : Spec.Faces (S '' K)} {p q : Spec.Space}
      (edge : R (J i).val (J j).val) (hp : p ∈ i.val) (hq : q ∈ j.val) :
      MonotoneOn (fun t => dist (layoutPosition M g m.position t i p)
        (layoutPosition M g m.position t j q)) (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have squared : dist (S (m.position s (J i) (S.symm p))) (S (m.position s (J j) (S.symm q))) ^ 2 ≤
        dist (S (m.position t (J i) (S.symm p))) (S (m.position t (J j) (S.symm q))) ^ 2 := by
      rw [restore_dist_sq,restore_dist_sq]
      exact monotone _ _ edge _ (M.present g hp) _ (M.present g hq) hs ht hst
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp squared
  rcases (M.hinge_iff g).mp edge with edge | edge
  · exact forward edge hp hq
  · simpa only [dist_comm] using forward edge hq hp

theorem layout_blooms_monotonically_in (M : Layout K valid V R r F)
    (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (E : Point → Space)
    (hE : ∀ p q, square (E p-E q) = FanMotion.sq (p-q))
    (m : MotionBetween (fun i : Subtype valid => V i.val)
      (admissible (fun i : Subtype valid => V i.val) (fun i j => R i.val j.val))
      (fun _ => id) (fun i p => E (F i.val p)))
    (monotone : m.MonotoneHinges (fun i j => R i.val j.val) (fun p q => square (p-q))) :
    (M.graphNet g).BloomsMonotonically :=
  ⟨_,_,layout_blooming_in M g E hE m,layout_monotone M g E m monotone⟩

end Prismatoid.Bloom
