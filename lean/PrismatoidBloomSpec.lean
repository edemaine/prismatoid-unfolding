import PrismatoidGraphSpec

/-!
Each time slice places every closed face rigidly in space. Retained
edges stay joined. Across cuts, two material points may separate but
cannot come back into contact. The end of the motion realizes the
specified planar development in a plane in three-space.
-/

noncomputable section

namespace Prismatoid.Spec

/-- Nonincreasing contact relation on the closed face copies. -/
def ContactsDecrease {I V : Type*} {P : I → Set V} (f : ℝ → I → V → V) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
    ∀ i j, ∀ p ∈ P i, ∀ q ∈ P j, f t i p = f t j q → f s i p = f s j q

/-- A continuous opening from the original polyhedron to the given
net. All face copies, including their boundary points, take part in
the no-new-contact condition. -/
def EdgeUnfolding.Blooms {K : Set Space} (D : EdgeUnfolding K) : Prop :=
  ∃ f : ℝ → Faces K → Space → Space, ∃ embed : Plane →ᵃⁱ[ℝ] Space,
    (∀ i, ContinuousOn (fun z : ℝ × Space => f z.1 i z.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ i.val)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, ∀ p ∈ i.val, ∀ q ∈ i.val,
      dist (f t i p) (f t i q) = dist p q) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, D.hinges.Adj i j →
      ∀ p ∈ i.val ∩ j.val, f t i p = f t j p) ∧
    (∀ i, ∀ p ∈ i.val, f 0 i p = p ∧ f 1 i p = embed (D.place i p)) ∧
    ContactsDecrease (P := fun i => i.val) f

end Prismatoid.Spec
