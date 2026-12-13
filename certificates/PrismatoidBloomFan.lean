import PrismatoidBloomPlane
import PrismatoidFanPatch

/-!
An inward rotation is represented by a planar development based at
an intermediate support direction, lifted into that support plane.
These lemmas locate crossings of the table and give the two tests
against the plane of the other fan of the same petal.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors Coordinates Development ArcTest
open FanChain FanMotion

variable {B : Set Point} {f : Fan} {p : Point} {y h : ℝ}

/-- The physical position of a development based at this fan's first
normal. In a sweep that normal is the current comparison direction. -/
def fanInSpace (f : Fan) (h : ℝ) :=
  onPlane h (proj f.L f.initial) f.L f.b

/-- A nonpivot point crossing the table is on a comparison arc
strictly after the current plane. The initial rib has positive
height away from the pivot. The classification is for entire
triangles, including their edges. -/
theorem fan_table_label (hh : 0 < h) (hw : f.R-f.L ≤ π/2)
    (hb : Supports B f.L f.b) (he : Supports B f.R f.b)
    (hy : f.takes y) (hp : p ∈ f.triangleAt h y) (hn : p ≠ f.b)
    (hz : (fanInSpace f h p).2 = 0) :
    ∃ t, f.interval t ∧ located B (Polygon.body f.s f.ℓ) h t p := by
  rcases f.classify hh hy hb he (f.ordinary hh hw) hp hn with hr | result
  · have hs : p-f.b ∈ rib (tip h f.L f.initial) := by
      simpa only [Fan.attached,add_sub_cancel_left] using rib_eq.mpr hr.1
    obtain ⟨s,hs,eq⟩ := hs
    have ht := (onPlane_height hh).mp hz
    rw [eq,proj_smul] at ht
    exact False.elim (by
      simp only [tip_normal] at ht
      have hsz : s = 0 := (mul_eq_zero.mp ht).resolve_right (H_pos hh _).ne'
      rw [hsz,zero_smul] at eq
      exact hn (sub_eq_zero.mp eq))
  · exact result

/-- In particular a fan crossing the table misses every point of the
base other than its own pivot. -/
theorem fan_table_off_base (hh : 0 < h) (hw : f.R-f.L ≤ π/2)
    (hb : Supports B f.L f.b) (he : Supports B f.R f.b)
    (hy : f.takes y) (hp : p ∈ f.triangleAt h y)
    (hz : (fanInSpace f h p).2 = 0) (hq : (fanInSpace f h p).1 ∈ B) : p = f.b := by
  by_contra hn
  obtain ⟨t,_,ht⟩ := fan_table_label hh hw hb he hy hp hn hz
  have eq : (fanInSpace f h p).1 = p := congrArg Prod.fst (onPlane_on_table hh hz)
  exact ht.outside hh (eq ▸ hq)

theorem fan_table_clear_label (hh : 0 < h) (hw : f.R-f.L ≤ π/2)
    (hb : Supports B f.L f.b) (he : Supports B f.R f.b)
    (hy : f.takes y) (hp : p ∈ f.triangleAt h y) (hn : p ≠ f.b)
    (hz : (fanInSpace f h p).2 = 0)
    (hq : located B (Polygon.body f.s f.ℓ) h t (fanInSpace f h p).1)
    (ht : ∀ v, f.interval v → normal v ≠ normal t) :
    False := by
  obtain ⟨v,hv,hl⟩ := fan_table_label hh hw hb he hy hp hn hz
  have eq : (fanInSpace f h p).1 = p := congrArg Prod.fst (onPlane_on_table hh hz)
  exact ht v hv (hl.unique hh (eq ▸ hq))

/-- Below the table, the moving point lies strictly past the
current fan pivot in the tangential direction of the bottom face.
This also holds at the instant the point passes through the table. -/
theorem below_tangent {L x g : ℝ} {b p : Point}
    (hh : 0 < h) (hl : L ≤ x) (hx : x-L ≤ π/2)
    (hlo : x-π/2 < θ) (hhi : θ < L+π)
    (hp : Polar θ (p-b)) (hz : (onPlane h g x b p).2 ≤ 0) :
    0 < tangent L ((onPlane h g x b p).1-b) := by
  have hu : proj x (p-b) ≤ 0 := by
    by_contra! he
    exact hz.not_gt (mul_pos (div_pos hh (H_pos hh g)) he)
  have hθ : L < θ := by
    by_contra! h
    exact hu.not_gt (hp.positive hlo (by linarith [pi_pos]))
  have ht := hp.left hθ hhi
  have hsin : 0 ≤ sin (x-L) := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hl)
    (by linarith [pi_pos])
  have hg : g / H h g ≤ 1 := (div_le_one (H_pos hh g)).mpr (H_bounds hh g).2.le
  have hge := mul_le_mul_of_nonpos_right hg hu
  have hm := mul_le_mul_of_nonneg_right hge hsin
  change 0 < tangent L (b + _ - b)
  rw [add_sub_cancel_left,tangent_frame]
  have he := congrArg (tangent L) (point_frame x (p-b))
  rw [tangent_frame] at he
  linarith

/-- Above the table, a point on the travel side of the hinged rib
strictly misses the predecessor plane, as soon as the moving plane
has a different normal. The hypotheses give the signed rib-order
test and the support inequality for its upper endpoint. -/
theorem above_predecessor {L x g z : ℝ} {a b p : Point}
    (hh : 0 < h) (hl : L < x) (hx : x-L < π)
    (ha : proj x (a-b) = g) (hb : proj L (a-b) ≤ z)
    (hz : 0 < (onPlane h g x b p).2)
    (ht : proj x (p-b) / H h g * tangent x (a-b) < tangent x (p-b)) :
    proj L ((onPlane h g x b p).1-b) < (onPlane h g x b p).2 / h * z := by
  have hf : (onPlane h g x b p).2 / h = proj x (p-b) / H h g := by
    change (h / H h g * proj x (p-b)) / h = _
    field_simp
  have hf' : 0 < proj x (p-b) / H h g := hf ▸ div_pos hz hh
  have hn : sin (L-x) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have ht' := mul_lt_mul_of_neg_right ht hn
  have hb' := mul_le_mul_of_nonneg_left hb hf'.le
  rw [proj_rotate L x,ha] at hb'
  change proj L (b + _ - b) < _
  rw [add_sub_cancel_left,frame_proj,hf]
  calc
    _ < (proj x (p-b) / H h g) * (g * cos (L-x) + tangent x (a-b)*sin (L-x)) := by
      linear_combination (norm := ring_nf) ht'
      norm_num
    _ ≤ _ := hb'

theorem polar_rib_order {s t x : ℝ} {p q : Point}
    (hp : Polar s p) (hq : Polar t q) (ho : s < t) (hw : t-s < π) :
    proj x q * tangent x p < proj x p * tangent x q := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,rfl⟩ := hq
  simp only [proj_frame,tangent_polar]
  have hsin := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ho) hw
  rw [show t-s = (t-x)-(s-x) by ring,sin_sub] at hsin
  nlinarith only [mul_pos (mul_pos hu hv) hsin]

/-- In a short fan, any point of the moving face at or below the
table, other than the pivot, is past the near endpoint of the
bottom edge in the forward tangential direction. -/
theorem fan_below_tangent {L : ℝ} (hh : 0 < h) (hL : L ≤ f.L)
    (hw : f.R-L ≤ π/2)
    (hy : f.takes y) (hp : p ∈ f.triangleAt h y) (hn : p ≠ f.b)
    (hz : (fanInSpace f h p).2 ≤ 0) :
    0 < tangent L ((fanInSpace f h p).1-f.b) := by
  let G := f.in_sector hh hy
  obtain ⟨θ,hθ,hpolar⟩ := G.polar ((f.triangle_iff hh hy).mp hp) (sub_ne_zero.mpr hn)
  have hl := (test_range h 0 f.L f.initial).1.trans_le hθ.1
  have hr := hθ.2.trans (test_range h 0 f.R f.final).2
  exact below_tangent hh hL (by linarith [f.order]) hl (by linarith) hpolar hz

/-- Above the table, the free side of the moving triangle is
strictly outside the original bottom plane. The first rib is
excluded because the sweep rotates around that rib. -/
theorem fan_above_predecessor {L z : ℝ} (hh : 0 < h) (hL : L < f.L) (hw : f.R-L ≤ π/2)
    (hb : proj L f.initial ≤ z) (hy : f.takes y) (hp : p ∈ f.triangleAt h y)
    (hn : p-f.b ∉ rib (tip h f.L f.initial))
    (hz : 0 < (fanInSpace f h p).2) :
    proj L ((fanInSpace f h p).1-f.b) < (fanInSpace f h p).2 / h * z := by
  let G := f.in_sector hh hy
  have htri := (f.triangle_iff hh hy).mp hp
  have hne : p-f.b ≠ 0 := fun eq => hn ⟨0,by simp,by rw [eq,zero_smul]⟩
  obtain ⟨θ,hθ,hpolar⟩ := G.polar htri hne
  have htip := initial_polar hh f.L f.initial
  have hs : test h 0 f.L f.initial < θ := by
    refine lt_of_le_of_ne hθ.1 ?_
    intro he
    obtain ⟨eq,hrib⟩ := G.near_rib htri (he.symm ▸ hpolar)
    exact hn (f.initial_contact hh hy ⟨eq.symm,hrib⟩).1
  have hu : 0 < proj f.L (p-f.b) := by
    by_contra! he
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (div_pos hh (H_pos hh _)).le he)) hz
  have hnear := hpolar.near
    (by linarith [hθ.1,(test_range h 0 f.L f.initial).1,pi_pos])
    (by linarith [hθ.2,(test_range h 0 f.R f.final).2,hw,hL,pi_pos]) hu
  have ht := polar_rib_order (x := f.L) htip hpolar hs
    (by linarith [hnear.2,(test_range h 0 f.L f.initial).1])
  rw [tip_normal,tip_tangent] at ht
  have ht' : proj f.L (p-f.b) / H h (proj f.L f.initial) * tangent f.L f.initial <
      tangent f.L (p-f.b) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (H_pos hh _)]
    simpa only [mul_comm (tangent f.L (p-f.b))] using ht
  have he : f.b + f.initial - f.b = f.initial := add_sub_cancel_left ..
  refine above_predecessor (a := f.b+f.initial) hh hL (by linarith [f.order,pi_pos]) ?_ ?_ hz ?_
  · rw [he]
  · rwa [he]
  · rwa [he]

/-- The opposite flat fan is in the predecessor plane and stays
on its own side of the pivot at or below the table. An inward
triangle misses that patch except possibly on its fixed rib. -/
theorem fan_clears_predecessor_patch {L g₀ : ℝ} {K : Set Space}
    (hh : 0 < h) (hL : L < f.L) (hw : f.R-L ≤ π/2)
    (hb : proj L f.initial ≤ g₀) (hy : f.takes y) (hp : p ∈ f.triangleAt h y)
    (hn : p-f.b ∉ rib (tip h f.L f.initial))
    (hplane : ∀ q ∈ K, proj L (q.1-f.b) = q.2/h*g₀)
    (hside : ∀ q ∈ K, q.2 ≤ 0 → tangent L (q.1-f.b) ≤ 0) :
    fanInSpace f h p ∉ K := by
  intro he
  rcases le_or_gt (fanInSpace f h p).2 0 with hz | hz
  · have hne : p ≠ f.b := fun e => hn ⟨0,by simp,by rw [e,sub_self,zero_smul]⟩
    exact (hside _ he hz).not_gt (fan_below_tangent hh hL.le hw hy hp hne hz)
  · have h := fan_above_predecessor hh hL hw hb hy hp hn hz
    rw [hplane _ he] at h
    exact (lt_irrefl _) h

end Prismatoid.Bloom
