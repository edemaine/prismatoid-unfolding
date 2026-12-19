import PrismatoidBloomCompose
import PrismatoidBloomSweep

/-!
A roll puts an already flat block in the next supporting plane.
In coordinates attached to the solid, that block moves and the
remaining solid stays fixed. A stationary patch in the target
plane, such as a backward fan, also stays clear of the block in
the open step.
-/

noncomputable section

namespace Prismatoid.Bloom.SupportingSweep

open Set

variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {K : Set V} (s : SupportingSweep K)

def rollPlace (moving : Set I) (uv : I → V → ℝ × ℝ) (still : I → V → V)
    (t : ℝ) (i : I) (p : V) : V := by
  classical
  exact if i ∈ moving then s.place t (uv i p).1 (uv i p).2 else still i p

theorem rollPlace_moving {moving : Set I} {uv : I → V → ℝ × ℝ} {still : I → V → V}
    {i : I} (hi : i ∈ moving) (t : ℝ) (p : V) :
    s.rollPlace moving uv still t i p = s.place t (uv i p).1 (uv i p).2 := by
  classical
  rw [rollPlace,ite_eq_left hi]

theorem rollPlace_still {moving : Set I} {uv : I → V → ℝ × ℝ} {still : I → V → V}
    {i : I} (hi : i ∉ moving) (t : ℝ) (p : V) :
    s.rollPlace moving uv still t i p = still i p := by
  classical
  rw [rollPlace,ite_eq_right hi]

variable {P : I → Set V} {moving : Set I} {uv : I → V → ℝ × ℝ}
variable {still : I → V → V}

theorem roll_cross_contact {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {i j : I} {p q : V}
    (hi : i ∈ moving) (hj : j ∉ moving)
    (hstill : still j q ∈ K ∨ s.last (still j q-s.origin) = 0)
    (he : s.rollPlace moving uv still t i p = s.rollPlace moving uv still t j q) :
    (uv i p).2 = 0 := by
  rw [s.rollPlace_moving hi,s.rollPlace_still hj] at he
  rcases hstill with h | h
  · exact s.contact_on_axis ht (he.symm ▸ h)
  · exact s.contact_last_plane ht.2.ne (he.symm ▸ h)

theorem roll_contacts
    (hstill : ∀ i ∉ moving, ∀ p ∈ P i, still i p ∈ K ∨ s.last (still i p-s.origin) = 0)
    (hfinish : ∀ i ∈ moving, ∀ j ∉ moving, ∀ p ∈ P i, ∀ q ∈ P j,
      s.rollPlace moving uv still 1 i p = s.rollPlace moving uv still 1 j q → (uv i p).2 = 0) :
    Spec.ContactsDecrease (P := P) (s.rollPlace moving uv still) := by
  intro a ha b hb hab i j p hp q hq he
  rcases hb.1.eq_or_lt with eb | hbt
  · have e : a = b := hab.antisymm (by rw [← eb]; exact ha.1)
    rwa [e]
  have cross {i j : I} {p q : V} (hi : i ∈ moving) (hj : j ∉ moving)
      (hp : p ∈ P i) (hq : q ∈ P j)
      (he : s.rollPlace moving uv still b i p = s.rollPlace moving uv still b j q) :
      s.rollPlace moving uv still a i p = s.rollPlace moving uv still a j q := by
    have hfixed : (uv i p).2 = 0 := by
      rcases hb.2.eq_or_lt with eq | h
      · subst b; exact hfinish i hi j hj p hp q hq he
      · exact s.roll_cross_contact ⟨hbt,h⟩ hi hj (hstill j hj q hq) he
    rw [s.rollPlace_moving hi,s.rollPlace_still hj,hfixed,s.axis_fixed]
    rwa [s.rollPlace_moving hi,s.rollPlace_still hj,hfixed,s.axis_fixed] at he
  by_cases hi : i ∈ moving
  · by_cases hj : j ∈ moving
    · rw [s.rollPlace_moving hi,s.rollPlace_moving hj] at he ⊢
      have hd := s.rigid b (uv i p).1 (uv i p).2 (uv j q).1 (uv j q).2
      rw [he,dist_self,zero_pow (by decide)] at hd
      have h₁ : (uv i p).1 = (uv j q).1 := by nlinarith [sq_nonneg ((uv i p).2-(uv j q).2)]
      have h₂ : (uv i p).2 = (uv j q).2 := by nlinarith [sq_nonneg ((uv i p).1-(uv j q).1)]
      rw [h₁,h₂]
    · exact cross hi hj hp hq he
  · by_cases hj : j ∈ moving
    · exact (cross hj hi hq hp he.symm).symm
    · rw [s.rollPlace_still hi,s.rollPlace_still hj] at he ⊢
      exact he

/-- Checked composition of a supporting-plane roll with fixed
faces. The endpoint test requires that any contact at landing
with a fixed face occur on the axis. In an embedded net this is
the effect of the retained hinge separating the two blocks. -/
def rollMotion (admissible : (I → V → V) → Prop)
    (hallow : ∀ t ∈ Icc (0 : ℝ) 1, admissible (s.rollPlace moving uv still t))
    (hmove : ∀ i ∈ moving, ContinuousOn (uv i) (P i))
    (hstatic : ∀ i ∉ moving, ContinuousOn (still i) (P i))
    (hstill : ∀ i ∉ moving, ∀ p ∈ P i, still i p ∈ K ∨ s.last (still i p-s.origin) = 0)
    (hfinish : ∀ i ∈ moving, ∀ j ∉ moving, ∀ p ∈ P i, ∀ q ∈ P j,
      s.rollPlace moving uv still 1 i p = s.rollPlace moving uv still 1 j q → (uv i p).2 = 0) :
    MotionBetween P admissible (s.rollPlace moving uv still 0) (s.rollPlace moving uv still 1) where
  position := s.rollPlace moving uv still
  continuous i := by
    by_cases hi : i ∈ moving
    · simp only [s.rollPlace_moving hi]
      exact s.continuous_place.continuousOn.comp (continuous_fst.continuousOn.prodMk
        ((hmove i hi).comp continuous_snd.continuousOn (fun _ (h : _ ∈ Icc (0 : ℝ) 1 ×ˢ P i) => h.2)))
        (fun _ _ => mem_univ _)
    · simp only [s.rollPlace_still hi]
      exact (hstatic i hi).comp continuous_snd.continuousOn (fun _ h => h.2)
  allowed := hallow
  start _ _ _ := rfl
  finish _ _ _ := rfl
  contacts := s.roll_contacts hstill hfinish

end Prismatoid.Bloom.SupportingSweep
