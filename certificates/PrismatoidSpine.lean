import PrismatoidRim
import PrismatoidOrder

/-!
The cut edges of the lid form a spanning simple path.
-/

noncomputable section

namespace Prismatoid.PetalSurface

open Set Real Solid Petals Events Native Polygon

variable {I : Type*} (P : PetalSurface I)

theorem spine :
    ∃ n : ℕ, ∃ path : Fin (n+1) → Space, Function.Injective path ∧
      range path = (P.V P.l).extremePoints ℝ ∧
      {E ∈ P.C | E ⊆ P.V P.l} =
        range (fun i : Fin n => segment ℝ (path i.castSucc) (path i.succ)) := by
  obtain ⟨u,hu,ho⟩ := P.omitted
  obtain ⟨n,f,hf,hr,hl,hs⟩ := P.ha.normal_order hu
  have hm : ∀ i, f i ∈ P.ha.edges := fun i => show f i ∈ (P.ha.edges : Set ℝ) by
    rw [← hr]
    exact mem_range_self i
  let path := fun i => Solid.lift P.h (P.ha.leftV (f i))
  have hseg (i : Fin n) :
      P.rim (f i.castSucc) = segment ℝ (path i.castSucc) (path i.succ) := by
    rw [rim,P.ha.exposed_eq,layer,(lift_aff _).segment,hs i]
  refine ⟨n,path,?_,?_,?_⟩
  · intro i j h
    exact hf (P.ha.vertex_bijection.2 (hm i) (hm j) (congrArg Prod.fst h))
  · rw [P.net.upper,lift_vertices P.ha.convex,layer,← P.ha.vertex_bijection.1,
      ← hr,← range_comp,← range_comp]
    rfl
  · ext E
    change (E ∈ P.C ∧ E ⊆ P.V P.l) ↔ _
    rw [ho]
    constructor
    · rintro ⟨x,hx,hne,rfl⟩
      obtain ⟨k,rfl⟩ := show x ∈ range f by rw [hr]; exact hx
      obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last (show k ≠ Fin.last n from
        fun e => hne ((congrArg f e).trans hl))
      exact ⟨i,(hseg i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,hm i.castSucc,fun e => i.castSucc_ne_last (hf (e.trans hl.symm)),hseg i⟩

end Prismatoid.PetalSurface

