import PrismatoidRun

/-!
Reversing a travel chart. Reflect in a horizontal line, allowing
a vertical shift at a shared hinge. The same formulas also transport
locations more than a quarter-turn away from the start.
-/

noncomputable section

namespace Prismatoid.Reversal

open Set Real Petals Sectors ArcTest FanMotion Coordinates Native

variable {B A : Set Point} {x y k h t u v d : ℝ} {p a b : Point}

def mirror (k : ℝ) (p : Point) : Point := (p.1,k-p.2)
def back (x : ℝ) := 2*π-x

theorem back_back (x : ℝ) : back (back x) = x := sub_sub_cancel _ _
theorem back_zero : back 0 = 2*π := sub_zero _
theorem back_end : back (2*π) = 0 := sub_self _
theorem back_lt : back x < back y ↔ y < x := sub_lt_sub_iff_left _
theorem back_le : back x ≤ back y ↔ y ≤ x := sub_le_sub_iff_left _
theorem back_cos (x : ℝ) : cos (back x) = cos x := by simp [back,cos_sub]
theorem back_sin (x : ℝ) : sin (back x) = -sin x := by simp [back,sin_sub]

theorem twice (k : ℝ) (p : Point) : mirror k (mirror k p) = p := by simp [mirror]

theorem image_twice (k : ℝ) (A : Set Point) : mirror k '' (mirror k '' A) = A := by
  rw [image_image]
  simp [twice]

theorem member : mirror k p ∈ mirror k '' A ↔ p ∈ A := by
  constructor
  · rintro ⟨a,ha,he⟩
    rwa [← twice k p,← he,twice]
  · exact fun hp => mem_image_of_mem _ hp

theorem inv_member : mirror k p ∈ A ↔ p ∈ mirror k '' A := by
  constructor
  · intro h
    exact ⟨_,h,twice k p⟩
  · rintro ⟨a,ha,rfl⟩
    rwa [twice]

theorem mirror_sq (k : ℝ) (a b : Point) :
    FanMotion.sq (mirror k a - mirror k b) = FanMotion.sq (a-b) := by
  simp [FanMotion.sq,mirror]
  ring

theorem affine (k : ℝ) (a b : Point) (he : u+v = 1) :
    mirror k (u • a + v • b) = u • mirror k a + v • mirror k b := by
  rw [show v = 1-u by linarith]
  ext <;> simp [mirror]
  ring

theorem segment_image (k : ℝ) (a b : Point) :
    mirror k '' segment ℝ a b = segment ℝ (mirror k a) (mirror k b) := by
  ext p
  constructor
  · rintro ⟨_,⟨u,v,hu,hv,he,rfl⟩,rfl⟩
    exact ⟨u,v,hu,hv,he,(affine _ _ _ he).symm⟩
  · rintro ⟨u,v,hu,hv,he,rfl⟩
    exact ⟨_,⟨u,v,hu,hv,he,rfl⟩,affine _ _ _ he⟩

theorem seg_mem :
    mirror k p ∈ segment ℝ (mirror k a) (mirror k b) ↔ p ∈ segment ℝ a b := by
  rw [← segment_image,member]

theorem compact (hc : IsCompact A) (k : ℝ) : IsCompact (mirror k '' A) :=
  hc.image (by unfold mirror; fun_prop)

theorem convex (hc : Convex ℝ A) (k : ℝ) : Convex ℝ (mirror k '' A) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv he
  exact ⟨_,hc ha hb hu hv he,affine _ _ _ he⟩

theorem projection (x k : ℝ) (p : Point) :
    proj (back x) (mirror k p) = proj x p - k*sin x := by
  simp only [proj,mirror,back_cos,back_sin]
  ring

theorem negative (x k : ℝ) (p : Point) :
    proj (-x) (mirror k p) = proj x p - k*sin x := by
  simp only [proj,mirror,cos_neg,sin_neg]
  ring

theorem tangent_projection (x k : ℝ) (p : Point) :
    tangent (back x) (mirror k p) = k*cos x - tangent x p := by
  simp only [tangent,proj,mirror,cos_add_pi_div_two,sin_add_pi_div_two,back_cos,back_sin]
  ring

theorem supports :
    Supports (mirror k '' A) (back x) (mirror k a) ↔ Supports A x a := by
  constructor
  · intro ha
    refine ⟨member.mp ha.1,fun b hb => ?_⟩
    have he := ha.2 _ (mem_image_of_mem _ hb)
    rwa [projection,projection,sub_le_sub_iff_right] at he
  · intro ha
    refine ⟨member.mpr ha.1,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    rw [projection,projection]
    exact sub_le_sub_right (ha.2 _ hb) _

theorem incoming :
    Incoming (mirror k '' A) (back x) (mirror k a) ↔ Outgoing A x a := by
  constructor
  · intro ha
    refine ⟨supports.mp ha.1,fun b hb => ?_⟩
    have he := ha.2 _ (supports.mpr hb)
    rwa [tangent_projection,tangent_projection,sub_le_sub_iff_left] at he
  · intro ha
    refine ⟨supports.mpr ha.1,?_⟩
    rintro _ ⟨⟨b,hb,rfl⟩,he⟩
    rw [tangent_projection,tangent_projection]
    exact sub_le_sub_left (ha.2 _ (supports.mp ⟨member.mpr hb,he⟩)) _

theorem outgoing :
    Outgoing (mirror k '' A) (back x) (mirror k a) ↔ Incoming A x a := by
  rw [← incoming (k := k),image_twice,back_back,twice]

theorem shift (k x d : ℝ) (a : Point) :
    mirror k (a+frame x d 0) = mirror k a + frame (back x) d 0 := by
  ext <;> simp [mirror,frame,back_sin,back_cos]
  ring

theorem diff (k x : ℝ) (b a : Point) :
    difference (back x) (mirror k b) (mirror k a) = difference x b a := by
  rw [difference,projection,projection,difference]
  ring

theorem map_location (k : ℝ) (w : Location B A h x b a p t d) :
    Location (mirror k '' B) (mirror k '' A) h (back x)
      (mirror k b) (mirror k a) (mirror k p) t d := by
  refine ⟨supports.mpr w.base,supports.mpr w.lid,w.pos,w.le,?_,?_,?_⟩
  · rw [w.place,shift,affine k _ _ (show 1-t+t=1 by ring)]
  · rw [diff]
    exact w.amount
  · rw [diff]
    exact w.exact

theorem map_located (k : ℝ) (w : located B A h x p) :
    located (mirror k '' B) (mirror k '' A) h (back x) (mirror k p) := by
  obtain ⟨_,_,_,_,w⟩ := w
  exact ⟨_,_,_,_,map_location k w⟩

theorem score_eq (k : ℝ) (hb : Supports B x b) (ha : Supports A x a) :
    score (mirror k '' B) (mirror k '' A) (back x) = score B A x := by
  rw [Native.score_eq (supports.mpr hb) (supports.mpr ha),diff,Native.score_eq hb ha]

theorem top_eq (k h : ℝ) (hb : Supports B x b) (ha : Supports A x a) :
    top (mirror k '' B) (mirror k '' A) h (back x) (mirror k a) =
      mirror k (top B A h x a) := by
  rw [top,score_eq k hb ha,top,shift]

theorem in_face (k : ℝ) (hp : p ∈ face B A h x) :
    mirror k p ∈ face (mirror k '' B) (mirror k '' A) h (back x) := by
  obtain ⟨b,a,hb,ha,hp⟩ := mem_face.mp hp
  exact mem_face.mpr ⟨_,_,supports.mpr hb,supports.mpr ha,by rw [top_eq k h hb ha,seg_mem]; exact hp⟩

theorem face_image (k h x : ℝ) (B A : Set Point) :
    face (mirror k '' B) (mirror k '' A) h (back x) = mirror k '' face B A h x := by
  ext p
  constructor
  · intro hp
    apply inv_member.mp
    simpa only [image_twice,back_back] using in_face k hp
  · rintro ⟨q,hq,rfl⟩
    exact in_face _ hq

theorem clear (k : ℝ) (hc : Clears A B) : Clears (mirror k '' A) (mirror k '' B) := by
  obtain ⟨φ,hw,hm⟩ := hc
  refine ⟨-φ,by rwa [cos_neg],?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [negative,negative]
  exact sub_le_sub_right (hm _ ha _ hb) _

theorem strict (k : ℝ) (hc : StrictlyClears A B) :
    StrictlyClears (mirror k '' A) (mirror k '' B) := by
  obtain ⟨φ,hw,hm⟩ := hc
  refine ⟨-φ,by rwa [cos_neg],?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [negative,negative]
  exact sub_lt_sub_right (hm _ ha _ hb) _

theorem proj_end (p : Point) : proj (2*π) p = proj 0 p := by simp [proj]

theorem frame_end (u v : ℝ) : frame (2*π) u v = frame 0 u v := by simp [frame]

theorem support_end (A : Set Point) : support A (2*π) = support A 0 := by
  simp [support,show proj (2*π) = proj 0 by exact funext proj_end]

theorem score_end (B A : Set Point) : score B A (2*π) = score B A 0 := by
  simp [score,support_end]

theorem supports_end : Supports A (2*π) p ↔ Supports A 0 p := by
  simp only [Supports,proj_end]

theorem top_end (B A : Set Point) (h : ℝ) :
    top B A h (2*π) = top B A h 0 := by
  ext
  all_goals simp [top,score_end,frame_end]

theorem face_end (B A : Set Point) (h : ℝ) : face B A h (2*π) = face B A h 0 := by
  simp only [face,supports_end,top_end]

theorem normal_end : normal (2*π) = normal 0 := frame_end 1 0

theorem normal_neq (hx : x ∈ Ioo 0 (2*π)) : normal x ≠ normal 0 :=
  fun e => hx.1.ne' (normal_unique e (by linarith [hx.1,pi_pos]) (by linarith [hx.2]))

theorem backward_tip (hc : SmallTip B A h d v x) (k : ℝ)
    (hb : Supports B x b) (hk : k*sin d = 0) :
    SmallTip (mirror k '' B) (mirror k '' A) h (-d) v (back x) := by
  rintro _ ⟨⟨a,ha,rfl⟩,hw⟩
  have ha' := supports.mp (show Supports (mirror k '' A) (back x) (mirror k a)
    from ⟨member.mpr ha,hw⟩)
  rw [top_eq k h hb ha',negative,hk,sub_zero,cos_neg]
  exact hc _ ha'

end Prismatoid.Reversal

