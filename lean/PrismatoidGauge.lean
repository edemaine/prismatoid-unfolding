import PrismatoidUniform
import Mathlib.Analysis.Convex.GaugeRescale

/-!
A relative version of radial rescaling. If a compact convex body
is replaced by a smaller one with interior, the homeomorphism
can fix the retained part of the old boundary pointwise.
-/

noncomputable section

namespace Prismatoid.Disks

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Directions

open scoped Pointwise Topology

def roundDisk := {p : Point | FanMotion.sq p ≤ 1}
def Disk (S : Set Point) := Nonempty (S ≃ₜ roundDisk)

structure Body (S : Set Point) : Prop where
  convex : Convex ℝ S
  compact : IsCompact S
  inside : (interior S).Nonempty

variable {S T U : Set Point} {p : Point}

theorem Body.nonempty (hs : Body S) : S.Nonempty := hs.inside.mono interior_subset

theorem Body.closed (hs : Body S) : IsClosed S := hs.compact.isClosed

theorem Body.bounded (hs : Body S) : Bornology.IsBounded S := hs.compact.isBounded

theorem Body.square (hs : Body S) :
    Nonempty (S ≃ₜ Metric.closedBall (0 : Point) 1) := by
  obtain ⟨e,_,he,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hs.convex hs.inside hs.bounded
  rw [hs.closed.closure_eq] at he
  rw [← he]
  exact ⟨e.isEmbedding.homeomorphImage _⟩

theorem round_body : Body roundDisk := by
  constructor
  · intro a ha b hb u v hu hv he
    change a.1^2+a.2^2 ≤ 1 at ha
    change b.1^2+b.2^2 ≤ 1 at hb
    change (u • a + v • b).1^2+(u • a + v • b).2^2 ≤ 1
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    have hn (x y : ℝ) := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x-y))
    have eq (x y : ℝ) := congrArg (fun t => t*(u*x^2+v*y^2)) he
    linarith only [hn a.1 b.1,hn a.2 b.2,eq a.1 b.1,eq a.2 b.2,
      mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hv,he]
  · have hc : IsClosed roundDisk := isClosed_le (by unfold FanMotion.sq; fun_prop) continuous_const
    apply (isCompact_Icc (a := ((-1,-1) : Point)) (b := (1,1))).of_isClosed_subset hc
    intro p hp
    change p.1^2+p.2^2 ≤ 1 at hp
    exact ⟨⟨show -1 ≤ p.1 by nlinarith [sq_nonneg p.2],
      show -1 ≤ p.2 by nlinarith [sq_nonneg p.1]⟩,
      ⟨show p.1 ≤ 1 by nlinarith [sq_nonneg p.2],show p.2 ≤ 1 by nlinarith [sq_nonneg p.1]⟩⟩
  · have ho : IsOpen {x : Point | FanMotion.sq x < 1} :=
      isOpen_lt (by unfold FanMotion.sq; fun_prop) continuous_const
    exact ⟨0,interior_maximal (s := roundDisk) (t := {x : Point | FanMotion.sq x < 1})
      (fun p h => show FanMotion.sq p ≤ (1 : ℝ) from le_of_lt h) ho (by simp [FanMotion.sq])⟩

theorem Body.disk (hs : Body S) : Disk S := by
  obtain ⟨e⟩ := hs.square
  obtain ⟨f⟩ := round_body.square
  exact ⟨e.trans f.symm⟩

theorem centered (hs : Body S) (hp : p ∈ interior S) :
    Convex ℝ (-p +ᵥ S) ∧ (-p +ᵥ S) ∈ 𝓝 (0 : Point) ∧
    Bornology.IsVonNBounded ℝ (-p +ᵥ S) := by
  have hb := NormedSpace.isVonNBounded_of_isBounded ℝ hs.bounded
  have hc := hs.convex
  refine ⟨?_,?_,?_⟩ <;>
    simp [← mem_interior_iff_mem_nhds,interior_vadd,mem_vadd_set_iff_neg_vadd_mem, *]

theorem common_boundary (hs : Body S) (ht : Body T) (hi : T ⊆ S) :
    ∃ e : Point ≃ₜ Point, e '' S = T ∧ ∀ x ∈ frontier S ∩ T, e x = x := by
  obtain ⟨p,hp⟩ := ht.inside
  obtain ⟨ha,hb,hc⟩ := centered hs (interior_mono hi hp)
  obtain ⟨hd,he,hf⟩ := centered ht hp
  let g := gaugeRescaleHomeomorph _ _ ha hb hc hd he hf
  refine ⟨.trans (.addLeft (-p)) <| g.trans <| .addLeft p,?_,?_⟩
  · change (fun x => p + g (-p + x)) '' S = T
    have hw : g '' closure (-p +ᵥ S) = closure (-p +ᵥ T) :=
      image_gaugeRescaleHomeomorph_closure ha hb hc hd he hf
    rw [closure_vadd,closure_vadd,hs.closed.closure_eq,ht.closed.closure_eq] at hw
    calc
      _ = p +ᵥ g '' (-p +ᵥ S) := by simp_rw [← image_vadd,image_image,vadd_eq_add]
      _ = T := by rw [hw,vadd_neg_vadd]
  · rintro x ⟨hx,htx⟩
    have htx' : x ∈ frontier T :=
      ⟨subset_closure htx,fun h => hx.2 (interior_mono hi h)⟩
    have h₁ : gauge (-p +ᵥ S) (-p+x) = 1 := by
      rw [gauge_eq_one_iff_mem_frontier ha hb,frontier,closure_vadd,interior_vadd]
      exact ⟨vadd_mem_vadd_set hx.1,fun h => hx.2 (by simpa [mem_vadd_set_iff_neg_vadd_mem] using h)⟩
    have h₂ : gauge (-p +ᵥ T) (-p+x) = 1 := by
      rw [gauge_eq_one_iff_mem_frontier hd he,frontier,closure_vadd,interior_vadd]
      exact ⟨vadd_mem_vadd_set htx'.1,fun h => htx'.2 (by simpa [mem_vadd_set_iff_neg_vadd_mem] using h)⟩
    change p + gaugeRescale (-p +ᵥ S) (-p +ᵥ T) (-p+x) = x
    rw [gaugeRescale_def,h₁,h₂,div_one,one_smul,add_neg_cancel_left]

end Prismatoid.Disks

