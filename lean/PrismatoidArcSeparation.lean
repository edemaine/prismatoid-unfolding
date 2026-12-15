import PrismatoidArcTest

/-!
Disjointness of the arcs by two planar projection inequalities.
This avoids using any global partition of the exterior. It also
applies when a direction supports parallel edges on both caps.
-/

noncomputable section

namespace Prismatoid.ArcTest

open Real Set Petals Sectors Development

variable {A B : Set Point} {x y t s d e h : ℝ} {a b p a' b' : Point}

def normal (x : ℝ) := frame x 1 0

theorem normal_polar (x : ℝ) : Polar x (normal x) := ⟨1,zero_lt_one,rfl⟩

theorem normal_unique (he : normal x = normal y)
    (hl : y-2*π < x) (hr : x < y+2*π) : x = y :=
  (normal_polar x).unique (he.symm ▸ normal_polar y) hl hr

theorem normal_cos (he : cos (y-x) = 1) : normal x = normal y := by
  have h₁ : sin (y-x) = 0 := by
    have ht := sin_sq_add_cos_sq (y-x)
    rw [he] at ht
    nlinarith
  apply point_equal (x := x)
  · simp [normal,proj_frame,he]
  · simp [normal,tangent_polar,h₁]

def difference (x : ℝ) (b a : Point) := proj x a - proj x b

/-- Coordinates of a point on the native arc for a support pair. -/
structure Location (B A : Set Point) (h x : ℝ) (b a p : Point) (t d : ℝ) : Prop where
  base : Supports B x b
  lid : Supports A x a
  pos : 0 < t
  le : t ≤ 1
  place : p = (1-t) • b + t • a + frame x d 0
  amount : t * offset h (difference x b a) ≤ d
  exact : t < 1 → d = t * offset h (difference x b a)

def located (B A : Set Point) (h x : ℝ) (p : Point) : Prop :=
  ∃ b a t d, Location B A h x b a p t d

theorem Location.distance (hh : 0 < h) (w : Location B A h x b a p t d) : 0 < d :=
  lt_of_lt_of_le (mul_pos w.pos (Development.offset_pos hh _)) w.amount

theorem Location.projection (w : Location B A h x b a p t d) :
    proj x p = proj x b + t * difference x b a + d := by
  rw [w.place,proj_plus,proj_linear,proj_frame,sub_self,cos_zero,difference]
  ring

theorem Location.outside (hh : 0 < h) (w : Location B A h x b a p t d) :
    p ∉ B := by
  intro hp
  have hp' := w.base.2 p hp
  rw [w.projection] at hp'
  have hd := w.amount
  unfold offset at hd
  linarith only [hp',hd,mul_pos w.pos (H_pos hh (difference x b a))]

theorem Location.compare (w : Location B A h x b a p t d)
    (w' : Location B A h y b' a' p s e) :
    d - (s-t)*difference x b a ≤ e*cos (y-x) := by
  have hz := w.projection
  rw [w'.place,proj_plus,proj_linear,proj_frame] at hz
  unfold difference at hz ⊢
  linarith only [hz, mul_le_mul_of_nonneg_left (w.base.2 _ w'.base.1) (sub_nonneg.mpr w'.le),
    mul_le_mul_of_nonneg_left (w.lid.2 _ w'.lid.1) w'.pos.le]

theorem Location.compare_le (hh : 0 < h) (w : Location B A h x b a p t d)
    (w' : Location B A h y b' a' p s e) :
    d - (s-t)*difference x b a ≤ e :=
  (w.compare w').trans (mul_le_of_le_one_right (w'.distance hh).le (cos_le_one _))

theorem Location.no_earlier (hh : 0 < h) (w : Location B A h x b a p t d)
    (w' : Location B A h y b' a' p s e) : s ≤ t := by
  by_contra! ht
  exact arc_obstruction hh w.pos ht (w.exact (ht.trans_le w'.le)) w'.amount
    (by linarith only [w'.compare_le hh w]) (w.compare_le hh w')

/-- Equality of the normal is enough for separation of distinct
events. The height and the excess distance are unique as well. -/
theorem Location.unique (hh : 0 < h) (w : Location B A h x b a p t d)
    (w' : Location B A h y b' a' p s e) :
    t = s ∧ d = e ∧ normal x = normal y := by
  have ht := le_antisymm (w'.no_earlier hh w) (w.no_earlier hh w')
  subst s
  have hd := w.compare_le hh w'
  have he := w'.compare_le hh w
  simp only [sub_self,zero_mul,sub_zero] at hd he
  have eq := le_antisymm hd he
  subst e
  have hx := w.compare w'
  simp only [sub_self,zero_mul,sub_zero] at hx
  refine ⟨rfl,rfl,normal_cos (le_antisymm (cos_le_one _) ?_)⟩
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (w.distance hh)

theorem located.outside (hh : 0 < h) (w : located B A h x p) : p ∉ B := by
  obtain ⟨b,a,t,d,h'⟩ := w
  exact h'.outside hh

theorem located.unique (hh : 0 < h) (w : located B A h x p) (w' : located B A h y p) :
    normal x = normal y := by
  obtain ⟨_,_,_,_,h₁⟩ := w
  obtain ⟨_,_,_,_,h₂⟩ := w'
  exact (h₁.unique hh h₂).2.2

theorem onArc.located (hb : Supports B x 0) (ha : Supports A x a)
    (w : onArc h x a p) : located B A h x p := by
  have h₀ : difference x 0 a = proj x a := by simp [difference,proj]
  rcases w with ⟨t,ht,rfl⟩ | ⟨u,hu,rfl⟩
  · refine ⟨0,a,t,t * offset h (proj x a),hb,ha,ht.1,ht.2,?_,by rw [h₀],fun _ => by rw [h₀]⟩
    rw [smul_zero,zero_add,tip,smul_add]
    ext <;> simp [frame,mul_assoc]
  · refine ⟨0,a,1,offset h (proj x a)+u,hb,ha,zero_lt_one,le_rfl,?_,?_,fun e => (lt_irrefl 1 e).elim⟩
    · ext <;> simp [tip,frame] <;> ring
    · rw [h₀,one_mul]
      exact le_add_of_nonneg_right hu.le

theorem Assigned.tag {L R : ℝ}
    (hs : ∀ x ∈ Icc L R, Supports B x 0)
    (w : Assigned A h L R b p) : ∃ x ∈ Ioc L R, located B A h x p := by
  obtain ⟨x,hx,a,ha,w,_⟩ := w
  exact ⟨x,hx,w.located (hs x ⟨hx.1.le,hx.2⟩) ha⟩

theorem Assigned.tag_open {L R : ℝ}
    (hs : ∀ x ∈ Icc L R, Supports B x 0)
    (w : Assigned A h L R b p) (hb : Incoming A R b) :
    ∃ x ∈ Ioo L R, located B A h x p := by
  obtain ⟨x,hx,a,ha,w⟩ := w.open_end hb
  exact ⟨x,hx,w.located (hs x ⟨hx.1.le,hx.2.le⟩) ha⟩

end Prismatoid.ArcTest
