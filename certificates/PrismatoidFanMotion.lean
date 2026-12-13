import PrismatoidArcSeparation

/-!
An explicit development for a fan. The support set A is the upper
footprint in coordinates relative to the bottom pivot. Turning by
the integral gives the same placed rib at two consecutive events.
No hypothesis on the developed angles or positions is needed.
-/

noncomputable section

namespace Prismatoid.FanMotion

open Set Real Petals Sectors ArcTest Development

variable {A : Set Point} {h L R x y z t : ℝ} {a b : Point}

def support (A : Set Point) (x : ℝ) := sSup (proj x '' A)
def angleAt (h : ℝ) (A : Set Point) (L x : ℝ) := L + turn h (support A) L x
def dir (h : ℝ) (A : Set Point) (L x : ℝ) (a : Point) :=
  angleAt h A L x + tilt h a.1 a.2 x
def place (h : ℝ) (A : Set Point) (L x : ℝ) (a : Point) :=
  spoke h a.1 a.2 (dir h A L x a)

theorem support_continuous (hA : IsCompact A) : Continuous (support A) := by
  apply hA.continuous_sSup (f := proj)
  change Continuous (fun z : ℝ × Point => proj z.1 z.2)
  unfold proj
  fun_prop

theorem support_eq (ha : Supports A x a) : support A x = proj x a := by
  have e : IsGreatest (proj x '' A) (proj x a) :=
    ⟨mem_image_of_mem _ ha.1,fun _ ⟨b,hb,eq⟩ => eq ▸ ha.2 _ hb⟩
  exact e.isLUB.csSup_eq ⟨_,e.1⟩

theorem support_ge (hA : IsCompact A) (ha : a ∈ A) (x : ℝ) : proj x a ≤ support A x := by
  obtain ⟨b,hb⟩ := support_exists hA ⟨a,ha⟩ x
  rw [support_eq hb]
  exact hb.2 a ha

theorem proj_gap (x : ℝ) (a : Point) : proj x a = gap a.1 a.2 x := by
  unfold gap proj
  ring

theorem tang_eq (x : ℝ) (a : Point) : tangent x a = tang a.1 a.2 x := by
  unfold tangent proj tang
  rw [cos_add_pi_div_two,sin_add_pi_div_two]
  ring

theorem projection_interpolation (x y z : ℝ) (a : Point) :
    proj z a * sin (y-x) = proj x a * sin (y-z) + proj y a * sin (z-x) := by
  unfold proj
  simp only [sin_sub]
  ring

theorem exposed_between (hx : Supports A x a) (hy : Supports A y a)
    (hl : x < y) (hw : y-x < π) (hz : z ∈ Icc x y) : Supports A z a := by
  refine ⟨hx.1,?_⟩
  intro b hb
  apply le_of_mul_le_mul_right _ (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) hw)
  rw [projection_interpolation x y z a,projection_interpolation x y z b]
  exact add_le_add (mul_le_mul_of_nonneg_right (hx.2 _ hb)
    (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hz.2) (by linarith [hz.1])))
    (mul_le_mul_of_nonneg_right (hy.2 _ hb)
    (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hz.1) (by linarith [hz.2])))

theorem start_angle (h : ℝ) (A : Set Point) (L : ℝ) : angleAt h A L L = L := by
  simp [angleAt,turn]

theorem angle_diff (hh : 0 < h) (hc : IsCompact A) (L x y : ℝ) :
    angleAt h A L y - angleAt h A L x = turn h (support A) x y := by
  unfold angleAt
  linarith only [turn_add hh (support_continuous hc) L x y]

theorem contraction (hh : 0 < h) (hc : IsCompact A) (L : ℝ) (ho : x < y) :
    -(y-x) < angleAt h A L y - angleAt h A L x ∧
      angleAt h A L y - angleAt h A L x < y-x := by
  rw [angle_diff hh hc]
  exact turn_contraction hh (support_continuous hc) ho

theorem angle_root_bounds (hh : 0 < h) (hc : IsCompact A) (ho : L < x) :
    2*L-x < angleAt h A L x ∧ angleAt h A L x < x := by
  obtain ⟨h₁,h₂⟩ := contraction hh hc L ho
  rw [start_angle] at h₁ h₂
  constructor <;> linarith

/-- The same upward rib described at the ends of an event gap. -/
theorem fixed_dir (hh : 0 < h) (hc : IsCompact A) (L : ℝ)
    (hx : Supports A x a) (hy : Supports A y a)
    (ho : x < y) (hw : y-x < π) :
    dir h A L x a = dir h A L y a := by
  have he (z) (hz : z ∈ Icc x y) : support A z = gap a.1 a.2 z :=
    (support_eq (exposed_between hx hy ho hw hz)).trans (proj_gap _ _)
  have h₁ := turn_compare hh (support_continuous hc) (gap_cont a.1 a.2)
    ho.le (fun z hz => (he _ hz).le)
  have h₂ := turn_compare hh (gap_cont a.1 a.2) (support_continuous hc)
    ho.le (fun z hz => (he _ hz).ge)
  have h₃ := turn_fixed_pair hh a.1 a.2 x y
  unfold bearing at h₃
  unfold dir
  linarith only [h₁,h₂,h₃,angle_diff hh hc L x y]

theorem fixed_place (hh : 0 < h) (hc : IsCompact A) (L : ℝ)
    (hx : Supports A x a) (hy : Supports A y a)
    (ho : x < y) (hw : y-x < π) :
    place h A L x a = place h A L y a := by
  unfold place
  rw [fixed_dir hh hc L hx hy ho hw]

theorem start_dir (hh : 0 < h) (A : Set Point) (L : ℝ) (a : Point) :
    dir h A L L a = test h 0 L a := by
  rw [dir,start_angle,initial_test hh]
  rfl

theorem start_place (hh : 0 < h) (A : Set Point) (L : ℝ) (a : Point) :
    place h A L L a = tip h L a := by
  rw [place,start_dir hh,initial_test hh,Development.native_rib hh,tip_eq]

theorem place_polar (hh : 0 < h) (A : Set Point) (L x : ℝ) (a : Point) :
    Polar (dir h A L x a) (place h A L x a) := by
  refine ⟨ribLength h a.1 a.2,?_,?_⟩
  · unfold ribLength
    positivity
  · simp [place,spoke,frame]

theorem place_frame (hh : 0 < h) (A : Set Point) (L x : ℝ) (a : Point) :
    place h A L x a = frame (angleAt h A L x) (H h (proj x a)) (tangent x a) := by
  rw [place,dir,rib_frame hh,proj_gap,tang_eq]
  rfl

theorem proj_edge (x t : ℝ) (a : Point) :
    proj x (a + frame x 0 t) = proj x a := by simp [proj_plus,frame_proj]

theorem tang_edge (x t : ℝ) (a : Point) :
    tangent x (a + frame x 0 t) = tangent x a+t := by simp [tangent_plus,tangent_frame]

/-- The entire upper edge at x is carried through the correct angle. -/
theorem edge (hh : 0 < h) (A : Set Point) (L : ℝ) (he : b = a + frame x 0 t) :
    place h A L x b = place h A L x a + frame (angleAt h A L x) 0 t := by
  rw [he,place_frame hh,place_frame hh,proj_edge,tang_edge]
  ext <;> simp [frame] <;> ring

theorem jump (hh : 0 < h) (A : Set Point) (L : ℝ) (he : b = a + frame x 0 t)
    (ht : 0 < t) :
    dir h A L x a < dir h A L x b ∧ dir h A L x b - dir h A L x a < π := by
  have h₁ : tilt h a.1 a.2 x < tilt h b.1 b.2 x := by
    unfold tilt
    simp only [← proj_gap x a,← proj_gap x b,← tang_eq x a,← tang_eq x b]
    rw [he,tang_edge,proj_edge]
    exact arctan_strictMono (div_lt_div_of_pos_right (by linarith) (H_pos hh _))
  unfold dir
  refine ⟨by linarith,?_⟩
  have h₂ : -(π/2) < tilt h a.1 a.2 x := neg_pi_div_two_lt_arctan _
  have h₃ : tilt h b.1 b.2 x < π/2 := arctan_lt_pi_div_two _
  linarith

theorem wedge (hh : 0 < h) (A : Set Point) (L : ℝ) (he : b = a + frame x 0 t)
    (ht : 0 < t) :
    Wedge (dir h A L x a) (dir h A L x b) (place h A L x a) (place h A L x b) :=
  ⟨place_polar hh _ _ _ _,place_polar hh _ _ _ _,(jump hh A L he ht).1,(jump hh A L he ht).2⟩

theorem below_native (hh : 0 < h) (hc : IsCompact A) (ha : L < x) (a : Point) :
    dir h A L x a < test h 0 x a := by
  rw [dir,initial_test hh,bearing]
  exact add_lt_add_left (angle_root_bounds hh hc ha).2 _

/-- Cartesian envelope, with the comparison parameter strictly
before the exposing angle unless the latter is the root itself. -/
theorem envelope (hh : 0 < h) (hc : IsCompact A) (ha : Supports A x a) (hl : L ≤ x) :
    ∃ t ∈ Icc L x, place h A L x a = tip h t a ∧ (t = x → L = x) := by
  have he := (support_eq ha).trans (proj_gap x a)
  obtain ⟨s,hs,heq,hf,_⟩ :=
    fan_tip hh a.1 a.2 (support_continuous hc) he
      (y := L) (fun t _ => by rw [← proj_gap t a]; exact support_ge hc ha.1 _)
  rw [uIcc_of_ge hl] at hs
  exact ⟨s,hs,heq.trans (tip_eq _ _ _).symm,hf⟩

theorem endpoint (hh : 0 < h) (hc : IsCompact A) (ha : Supports A x a)
    (hb : Supports A R b) (hl : L ≤ x) (hr : x ≤ R) (hw : L < R)
    (hend : x = R → tangent R a ≤ tangent R b) :
    Rays.Endpoint L R b (place h A L x a) := by
  obtain ⟨t,ht,he,hq⟩ := envelope hh hc ha hl
  have hs : t < R := by
    rcases hr.eq_or_lt with ho | ho
    · subst R
      exact ht.2.lt_of_ne fun g => hw.ne (hq g)
    · exact ht.2.trans_lt ho
  exact Rays.from_native hh ht.1 ht.2 hr hs (he.trans (tip_eq _ _ _))
    (ha.2 _ hb.1) (hb.2 _ ha.1) hend

theorem endpoint_of_outgoing (hh : 0 < h) (hc : IsCompact A) (ha : Supports A x a)
    (hb : Outgoing A R b) (hl : L ≤ x) (hr : x ≤ R) (hw : L < R) :
    Rays.Endpoint L R b (place h A L x a) :=
  endpoint hh hc ha hb.1 hl hr hw (fun g => hb.2 a (g ▸ ha))

/-- For a fan on the far side, an offset entirely in the opposite
semicircle cannot increase projection along the reference normal. -/
theorem far (hh : 0 < h) (hc : IsCompact A) (ha : Supports A x a)
    (hl : L ≤ x) {d : ℝ} (h₁ : d+π/2 ≤ L) (h₂ : x ≤ d+3*π/2) :
    proj d (place h A L x a) ≤ proj d a := by
  obtain ⟨s,hs,he,_⟩ := envelope hh hc ha hl
  rw [he,tip,proj_plus,proj_frame]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (Development.offset_pos hh _).le
    (cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1]) (by linarith [hs.2])))

/-- The map onto each triangle preserves the metric on the two ribs
and its upper side. The height of each upward rib is h. -/
def sq (p : Point) := p.1^2+p.2^2

theorem sq_frame (x u v : ℝ) : sq (frame x u v) = u^2 + v^2 := by
  unfold sq frame
  simp only
  linarith only [congrArg (fun t => (u^2+v^2)*t) (sin_sq_add_cos_sq x)]

theorem sq_place (hh : 0 < h) (A : Set Point) (L x : ℝ) (a : Point) :
    sq (place h A L x a) = sq a + h^2 := by
  rw [place_frame hh,sq_frame,Development.H_sq,proj_gap,tang_eq]
  unfold sq
  linarith only [gap_tang_sq a.1 a.2 x]

theorem sq_edge (hh : 0 < h) (A : Set Point) (L : ℝ) (he : b = a + frame x 0 t) :
    sq (place h A L x b - place h A L x a) = sq (b-a) := by
  rw [edge hh A L he,add_sub_cancel_left,he,add_sub_cancel_left,sq_frame,sq_frame]

theorem edge_altitude (hh : 0 < h) (A : Set Point) (L x : ℝ) (a : Point) :
    proj (angleAt h A L x) (place h A L x a) = H h (proj x a) := by
  rw [place_frame hh,Assembly.proj_own]

theorem first_turn (hh : 0 < h) (hc : IsCompact A)
    (hx : Supports A 0 a) (hy : Supports A y a)
    (ho : 0 < y) (hw : y < π) :
    tilt h a.1 a.2 0 = angleAt h A 0 y + tilt h a.1 a.2 y := by
  have he := fixed_dir hh hc 0 hx hy ho (by linarith)
  simpa [dir,start_angle] using he


end Prismatoid.FanMotion
