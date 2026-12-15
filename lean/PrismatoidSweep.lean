import PrismatoidFit
import Mathlib.Analysis.Convex.Between

/-!
A triangle with one side on the lid. If a radial segment from the
opposite corner hits a ray from a hinge endpoint, its far endpoint
is on a nonnegative translate of the hinge. This is independent of
the angle at the hinge and needs no coordinate case split.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

def Swept (A : Set Point) (p : Point) := ∃ a ∈ A, ∃ δ : ℝ, 0 ≤ δ ∧ p = a + (δ,0)

namespace Swept

variable {p a b e z : Point} {A B : Set Point} {t δ : ℝ}

theorem along (hp : p ∈ triangle e z b) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hd : 0 < δ) (hit : t • (p-b) = (e-b) + (δ,0)) :
    Swept (segment ℝ e z) p := by
  rw [tri_cycle,triangle,← convexJoin_singleton_segment,mem_convexJoin] at hp
  simp only [mem_singleton_iff,exists_eq_left] at hp
  obtain ⟨y,hy,hp⟩ := hp
  have hq : e+(δ,0) ∈ segment ℝ b p := by
    apply rib_eq.mp
    exact ⟨t,⟨ht.1.le,ht.2⟩,by rw [hit]; abel⟩
  have hs := ((mem_segment_iff_wbtw.mp hp).trans_left_right
    (mem_segment_iff_wbtw.mp hq)).mem_segment
  obtain ⟨u,v,hu,hv,he,rfl⟩ := hs
  refine ⟨u • e + v • y,convex_segment e z (left_mem_segment ℝ e z) hy hu hv he,
    u*δ,mul_nonneg hu hd.le,?_⟩
  rw [smul_add,add_right_comm]
  simp

theorem enlarge (hp : Swept A p) (hu : A ⊆ B) : Swept B p := by
  obtain ⟨a,ha,δ,hd,e⟩ := hp
  exact ⟨_,hu ha,δ,hd,e⟩

theorem contact (hp : Swept A p) (hc : Clears B A) (hb : p ∈ B) : p ∈ A := by
  obtain ⟨a,ha,δ,hd,rfl⟩ := hp
  rcases hd.eq_or_lt with e | e
  · rw [← e,show ((0,0) : Point) = 0 from rfl,add_zero]
    exact ha
  · exact (hc.translate e ha hb).elim

theorem strict (hp : Swept A p) (hc : StrictlyClears B A) : p ∉ B := by
  intro hb
  have ha := hp.contact hc.weak hb
  obtain ⟨_,_,h⟩ := hc
  exact (h p hb p ha).false

end Swept

end Prismatoid

