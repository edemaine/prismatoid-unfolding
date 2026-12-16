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

theorem square_sub_comm (p q : Space) : square (p-q) = square (q-p) := by
  simp only [square,FanMotion.sq,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem rate_scale (h g : ℝ) {c : ℝ} (hc : 0 < c) :
    rate (c*h) (c*g) = rate h g := by
  have scale : H (c*h) (c*g) = c * H h g := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hc.le (Real.sqrt_nonneg _))).mp
    change H (c*h) (c*g) ^ 2 = (c * H h g) ^ 2
    rw [H_sq (c*h) (c*g),mul_pow c (H h g),H_sq h g]
    ring
  rw [rate,rate,scale,mul_div_mul_left _ _ hc.ne']

private theorem rate_blend_monotone (h g k : ℝ) (hh : 0 < h) (hk : 0 < k) :
    MonotoneOn (fun t => rate ((1-t)*h) ((1-t)*g+t*k)) (Icc (0 : ℝ) 1) := by
  have rateAt (s : ℝ) (hs : s < 1) :
      rate ((1-s)*h) ((1-s)*g+s*k) = rate h (g + s*k/(1-s)) := by
    have eq : (1-s)*g+s*k = (1-s)*(g+s*k/(1-s)) := by
      field_simp [sub_ne_zero.mpr hs.ne']
    rw [eq,rate_scale _ _ (sub_pos.mpr hs)]
  intro s hs t ht hst
  change rate ((1-s)*h) ((1-s)*g+s*k) ≤ rate ((1-t)*h) ((1-t)*g+t*k)
  rcases ht.2.eq_or_lt with rfl | ht'
  · rcases hs.2.eq_or_lt with rfl | hs'
    · exact le_rfl
    rw [rateAt s hs']
    have endRate : rate ((1-1)*h) ((1-1)*g+1*k) = 1 := by
      simp [rate,H,Real.sqrt_sq hk.le,hk.ne']
    rw [endRate]
    exact (rate_bounds hh _).2.le
  · rw [rateAt s (hst.trans_lt ht'),rateAt t ht']
    apply (rate_mono hh).monotone
    apply add_le_add_right
    rw [div_le_div_iff₀ (sub_pos.mpr (hst.trans_lt ht')) (sub_pos.mpr ht')]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hst) hk.le]

/-- The component toward the final horizontal direction increases along the swing. -/
theorem swing_rate_monotone (h g : ℝ) (hh : 0 < h) :
    MonotoneOn (fun t => rate ((1-t)*h) ((1-t)*g+t)) (Icc (0 : ℝ) 1) := by
  simpa only [mul_one] using rate_blend_monotone h g 1 hh one_pos

/-- The squared distance is the law of cosines in the plane perpendicular to the hinge,
plus the squared separation parallel to it. -/
private theorem onPlane_distance_sq (a c a' c' : ℝ) (p q : Point)
    (nonzero : H a c ≠ 0) (nonzero' : H a' c' ≠ 0) :
    square (onPlane a c x b p - onPlane a' c' x b q) =
      (proj x (p-b))^2 + (proj x (q-b))^2 + (tangent x (p-b)-tangent x (q-b))^2 -
        2*proj x (p-b)*proj x (q-b)*(rate a c*rate a' c'+a/H a c*(a'/H a' c')) := by
  let u := proj x (p-b)
  let v := proj x (q-b)
  let j := tangent x (p-b)
  let k := tangent x (q-b)
  have unit (y z : ℝ) (hn : H y z ≠ 0) : (z/H y z)^2 + (y/H y z)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,add_comm (z^2),← H_sq]
    exact div_self (pow_ne_zero _ hn)
  have horizontal : b + frame x (c/H a c*u) j - (b + frame x (c'/H a' c'*v) k) =
      frame x (c/H a c*u-c'/H a' c'*v) (j-k) := by
    rw [add_sub_add_left_eq_sub]
    ext <;> simp [frame] <;> ring
  change FanMotion.sq (b + frame x (c/H a c*u) j - (b + frame x (c'/H a' c'*v) k)) +
    (a/H a c*u - a'/H a' c'*v)^2 = u^2 + v^2 + (j-k)^2 -
      2*u*v*(rate a c*rate a' c'+a/H a c*(a'/H a' c'))
  rw [horizontal,sq_frame,rate,rate]
  nlinarith only [congrArg (fun z : ℝ => u^2*z) (unit a c nonzero),
    congrArg (fun z : ℝ => v^2*z) (unit a' c' nonzero')]

/-- Distances across a hinge on the table increase as a petal swings flat. -/
theorem swing_table_distance_monotone (hh : 0 < h) (p q : Point)
    (hp : 0 ≤ proj x (p-b)) (hq : proj x (q-b) ≤ 0) :
    MonotoneOn (fun t => square (swing h g x t b p - lift 0 q)) (Icc (0 : ℝ) 1) := by
  let u := proj x (p-b)
  let v := proj x (q-b)
  let w := tangent x (p-b) - tangent x (q-b)
  have formula (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      square (swing h g x t b p - lift 0 q) =
        u^2 + v^2 + w^2 - 2*u*v*rate ((1-t)*h) ((1-t)*g+t) := by
    let a := (1-t)*h
    let c := (1-t)*g+t
    have nonzero : H a c ≠ 0 := by
      rcases ht.2.eq_or_lt with rfl | ht'
      · norm_num [a,c,H]
      · exact (H_pos (mul_pos (sub_pos.mpr ht') hh) c).ne'
    have table : onPlane 0 1 x b q = lift 0 q := by
      simpa only [swing,sub_self,zero_mul,zero_add] using
        (swing_one (h := h) (g := g) (x := x) (b := b) (p := q))
    rw [← table]
    change square (onPlane a c x b p - onPlane 0 1 x b q) = u^2 + v^2 + w^2 - 2*u*v*rate a c
    rw [onPlane_distance_sq a c 0 1 p q nonzero (by norm_num [H])]
    norm_num [u,v,w,show rate 0 1 = 1 by norm_num [rate,H]]
  intro s hs t ht hst
  change square (swing h g x s b p - lift 0 q) ≤ square (swing h g x t b p - lift 0 q)
  rw [formula s hs,formula t ht]
  have le := swing_rate_monotone h g hh hs ht hst
  have sign : 0 ≤ -(2*u*v) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) hp) hq)
  linarith only [mul_le_mul_of_nonneg_left le sign]

/-- The same swing in reverse opens a hinge with a fixed face in the inclined plane. -/
theorem swing_inclined_distance_monotone (hh : 0 < h) (p q : Point)
    (opposite : proj x (p-b) * proj x (q-b) ≤ 0) :
    MonotoneOn (fun t => square (swing h g x (1-t) b p - onPlane h g x b q)) (Icc (0 : ℝ) 1) := by
  let L := H h g
  have hL : 0 < L := H_pos hh g
  have lengthSq : L^2 = h^2 + g^2 := H_sq h g
  have formula (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      square (swing h g x (1-t) b p - onPlane h g x b q) =
      (proj x (p-b))^2 + (proj x (q-b))^2 + (tangent x (p-b)-tangent x (q-b))^2 -
        2*proj x (p-b)*proj x (q-b)*rate ((1-t)*h) ((1-t)*g+t*L^2) := by
    rw [swing,show 1-(1-t) = t by ring]
    let a := t*h
    let c := t*g+(1-t)
    let A := (1-t)*h
    let C := (1-t)*g+t*L^2
    have hN : 0 < H a c := by
      rcases ht.1.eq_or_lt with e | e
      · norm_num [a,c,← e,H]
      · exact H_pos (mul_pos e hh) c
    have scale : H A C = L * H a c := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hL.le hN.le)).mp
      change H A C ^ 2 = (L * H a c)^2
      rw [H_sq A C,mul_pow L (H a c),H_sq a c]
      dsimp [A,C,a,c]
      linear_combination (t^2*L^2-(1-t)^2)*lengthSq
    have dotRate : rate a c * rate h g + a/H a c*(h/H h g) = rate A C := by
      change c/H a c*(g/L)+a/H a c*(h/L) = rate A C
      rw [rate,scale]
      field_simp [hL.ne',hN.ne']
      dsimp [C,a,c]
      linear_combination -t*lengthSq
    change square (onPlane a c x b p - onPlane h g x b q) = _
    rw [onPlane_distance_sq a c h g p q hN.ne' hL.ne',dotRate]
  intro s hs t ht hst
  change square (swing h g x (1-s) b p - onPlane h g x b q) ≤
    square (swing h g x (1-t) b p - onPlane h g x b q)
  rw [formula s hs,formula t ht]
  have le := rate_blend_monotone h g (L^2) hh (sq_pos_of_pos hL) hs ht hst
  have sign : 0 ≤ -(2*proj x (p-b)*proj x (q-b)) := by linarith only [opposite]
  linarith only [mul_le_mul_of_nonneg_left le sign]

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
