import PrismatoidBloomTravel

/-!
Swing a flat petal from its supporting wall to the plane of the
base. A normalized interpolation of the two perpendicular
directions gives the ordinary short rotation about the base edge.
In the open step every contact with the solid or the table lies
on the axis.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors Coordinates Development ArcTest
open FanMotion Native

variable {A B : Set Point} {a b p : Point} {q : Space} {x h g t : ℝ}

theorem hull_nonnegative (hh : 0 < h) (hq : q ∈ hull B A h) : 0 ≤ q.2 := by
  obtain ⟨b,a,hb,ha,u,v,hu,hv,he,rfl⟩ := mem_hull.mp hq
  change 0 ≤ u*0+v*h
  positivity

theorem hull_support_bound (hh : 0 < h) (hb : Supports B x b)
    (ha : Supports A x a) (hq : q ∈ hull B A h) :
    proj x (q.1-b) ≤ proj x (a-b)*(q.2/h) := by
  obtain ⟨b',hb',a',ha',u,v,hu,hv,he,rfl⟩ := mem_hull.mp hq
  rw [height_coord _ _ hh,proj_sub,proj_sub]
  change proj x (u • b' + v • a') - proj x b ≤ _
  rw [proj_linear]
  have h₁ := mul_le_mul_of_nonneg_left (hb.2 b' hb') hu
  have h₂ := mul_le_mul_of_nonneg_left (ha.2 a' ha') hv
  linear_combination h₁+h₂+proj x b*he

def swing (h g x t : ℝ) (b p : Point) : Space :=
  onPlane ((1-t)*h) ((1-t)*g+t) x b p

theorem swing_zero : swing h g x 0 b p = onPlane h g x b p := by
  simp [swing]

theorem swing_one : swing h g x 1 b p = Solid.lift 0 p := by
  have he : H 0 1 = 1 := by norm_num [H]
  simp only [swing,sub_self,zero_mul,zero_add,onPlane,he,div_one,one_mul,
    point_frame,add_sub_cancel,lift]

theorem swing_continuous (hh : 0 < h) :
    Continuous (fun z : ℝ × Point => swing h g x z.1 b z.2) := by
  have hp (t : ℝ) : 0 < H ((1-t)*h) ((1-t)*g+t) := by
    unfold H
    apply Real.sqrt_pos.mpr
    by_cases ht : t = 1
    · simp [ht]
    · have hv : (1-t)*h ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) hh.ne'
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv) (sq_nonneg _)
  have hH : Continuous (fun z : ℝ × Point => H ((1-z.1)*h) ((1-z.1)*g+z.1)) := by
    unfold H
    fun_prop
  have hg' : Continuous (fun z : ℝ × Point =>
      ((1-z.1)*g+z.1) / H ((1-z.1)*h) ((1-z.1)*g+z.1)) := by
    apply Continuous.div _ hH (fun z => (hp z.1).ne')
    fun_prop
  have hh' : Continuous (fun z : ℝ × Point =>
      ((1-z.1)*h) / H ((1-z.1)*h) ((1-z.1)*g+z.1)) := by
    apply Continuous.div _ hH (fun z => (hp z.1).ne')
    fun_prop
  have hu : Continuous (fun z : ℝ × Point => proj x (z.2-b)) := by
    unfold proj
    fun_prop
  have hv : Continuous (fun z : ℝ × Point => tangent x (z.2-b)) := by
    unfold tangent proj
    fun_prop
  have hu' := hg'.mul hu
  have hf : Continuous (fun z : ℝ × Point =>
      frame x (((1-z.1)*g+z.1) / H ((1-z.1)*h) ((1-z.1)*g+z.1) * proj x (z.2-b))
        (tangent x (z.2-b))) := by
    unfold frame
    fun_prop
  exact (continuous_const.add hf).prodMk (hh'.mul hu)

theorem swing_rigid (hh : 0 < h) (ht : t ∈ Icc (0 : ℝ) 1) (p p' : Point) :
    square (swing h g x t b p - swing h g x t b p') = FanMotion.sq (p-p') := by
  rcases ht.2.eq_or_lt with eq | hp
  · subst t
    simp [swing_one,square,lift]
  · exact onPlane_isometry (mul_pos (sub_pos.mpr hp) hh)

theorem swing_axis_constant (hu : proj x (p-b) = 0) (t : ℝ) :
    swing h g x t b p = lift 0 p := by
  have he : frame x 0 (tangent x (p-b)) = p-b := hu ▸ point_frame x (p-b)
  simp [swing,onPlane,hu,he,lift]

theorem swing_table_contact (hh : 0 < h) (ht : t < 1)
    (hz : (swing h g x t b p).2 = 0) : proj x (p-b) = 0 :=
  (onPlane_height (mul_pos (sub_pos.mpr ht) hh)).mp hz

theorem swing_hull_contact (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hb : Supports B x b) (ha : Supports A x a) (hg : g = proj x (a-b))
    (hp : swing h g x t b p ∈ hull B A h) : proj x (p-b) = 0 := by
  let s := (1-t)*h
  let c := (1-t)*g+t
  let u := proj x (p-b)
  have hs : 0 < s := mul_pos (sub_pos.mpr ht.2) hh
  have hu : 0 ≤ u := by
    by_contra! he
    exact (hull_nonnegative hh hp).not_gt (mul_neg_of_pos_of_neg (div_pos hs (H_pos hs c)) he)
  have e := hull_support_bound hh hb ha hp
  rw [← hg] at e
  change proj x (b + frame x (c / H s c * u) (tangent x (p-b)) - b) ≤
    g * (s / H s c * u / h) at e
  simp only [add_sub_cancel_left,frame_proj,sub_self,cos_zero,sin_zero,mul_one,
    mul_zero,add_zero] at e
  have er := mul_le_mul_of_nonneg_right e (H_pos hs c).le
  have hn : H s c ≠ 0 := (H_pos hs c).ne'
  have hr : c / H s c * u * H s c = c*u := by field_simp
  have hr' : g * (s / H s c * u / h) * H s c = g*(1-t)*u := by
    have he : s = (1-t)*h := rfl
    field_simp
    rw [he]
    ring
  rw [hr,hr'] at er
  change u = 0
  by_contra hne
  have hu' := lt_of_le_of_ne hu (Ne.symm hne)
  unfold c at er
  nlinarith only [er,mul_pos ht.1 hu']

theorem native_relative_projection (hh : 0 < h) (hb : Supports B x b)
    (hq : q ∈ wall B A h x) :
    proj x (nativeMap B A h x q-b) = (q.2/h) * H h (score B A x) := by
  rw [proj_sub,nativeMap,proj_plus,proj_frame,sub_self,cos_zero,mul_one,
    wall_plane hh hq,support_eq hb,offset]
  ring

/-- Original points of a wall on the base edge stay at exactly
their original positions for the entire swing. -/
theorem native_swing_fixed (hh : 0 < h) (hb : Supports B x b)
    (hq : q ∈ wall B A h x) (hz : q.2 = 0) (t : ℝ) :
    swing h (score B A x) x t b (nativeMap B A h x q) = q := by
  have he : proj x (nativeMap B A h x q-b) = 0 := by
    rw [native_relative_projection hh hb hq,hz,zero_div,zero_mul]
  rw [swing_axis_constant he]
  obtain ⟨w,z⟩ := q
  change z = 0 at hz
  subst z
  rw [show (w,0) = lift 0 w from rfl,native_zero]

/-- If the swing meets the table before landing, the original
point was already on the base edge. -/
theorem native_swing_not_land (hh : 0 < h) (ht : t < 1) (hb : Supports B x b)
    (hq : q ∈ wall B A h x)
    (hz : (swing h (score B A x) x t b (nativeMap B A h x q)).2 = 0) :
    q.2 = 0 := by
  have he := swing_table_contact hh ht hz
  rw [native_relative_projection hh hb hq] at he
  have h0 := (mul_eq_zero.mp he).resolve_right (H_pos hh _).ne'
  exact (div_eq_zero_iff.mp h0).resolve_right hh.ne'

theorem native_swing_original_contact (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hb : Supports B x b) (ha : Supports A x a) (hq : q ∈ wall B A h x)
    (hz : swing h (score B A x) x t b (nativeMap B A h x q) ∈ hull B A h) :
    q.2 = 0 := by
  have he := swing_hull_contact hh ht hb ha (by rw [score_eq hb ha,difference,proj_sub]) hz
  rw [native_relative_projection hh hb hq] at he
  have h0 := (mul_eq_zero.mp he).resolve_right (H_pos hh _).ne'
  exact (div_eq_zero_iff.mp h0).resolve_right hh.ne'

theorem native_swing_over_base (hh : 0 < h) (hb : Supports B x b) (hq : q ∈ wall B A h x)
    (hp : nativeMap B A h x q ∈ B) : q.2 = 0 := by
  have hm := mem_image_of_mem (nativeMap B A h x) hq
  rw [native_image B A hh] at hm
  have hs := Native.base_contact hh hm hp
  have he : proj x (nativeMap B A h x q-b) = 0 := by
    rw [proj_sub,(hs.2 _ hb.1).antisymm (hb.2 _ hs.1),sub_self]
  rw [native_relative_projection hh hb hq] at he
  have h0 := (mul_eq_zero.mp he).resolve_right (H_pos hh _).ne'
  exact (div_eq_zero_iff.mp h0).resolve_right hh.ne'

end Prismatoid.Bloom
