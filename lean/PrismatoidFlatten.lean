import PrismatoidSolid

/-!
Affine maps from the physical support walls to the plane.
The native map uses height as the interpolation coefficient.
Turning the wall inside a fan adds only a planar rotation.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Development

variable {B A : Set Point} {x y z h k : ℝ} {a b : Point} {p q : Space}

def nativeMap (B A : Set Point) (h x : ℝ) (p : Space) : Point :=
  p.1 + frame x ((p.2 / h)*offset h (score B A x)) 0

theorem native_aff (B A : Set Point) (h x : ℝ) : Aff (nativeMap B A h x) := by
  intro p q u v _
  ext <;> simp [nativeMap,frame] <;> ring

theorem native_zero (B A : Set Point) (h x : ℝ) (b : Point) :
    nativeMap B A h x (lift 0 b) = b := by
  ext <;> simp [nativeMap,frame,lift]

theorem native_high (B A : Set Point) (hh : 0 < h) (x : ℝ) (a : Point) :
    nativeMap B A h x (lift h a) = top B A h x a := by
  simp [nativeMap,lift,div_self hh.ne',top]

theorem native_end (B A : Set Point) (h : ℝ) :
    nativeMap B A h (2*π) = nativeMap B A h 0 := by
  funext p
  rw [nativeMap,score_end,frame_end]
  rfl

theorem native_image (B A : Set Point) (hh : 0 < h) (x : ℝ) :
    nativeMap B A h x '' wall B A h x = face B A h x := by
  rw [wall,hull,(native_aff _ _ _ _).join,layer,layer,image_image,image_image]
  simp only [native_zero,native_high B A hh]
  change convexJoin ℝ (id '' exposed B x) _ = _
  rw [image_id]
  rfl

theorem sq_shift (a : Point) (x u : ℝ) :
    FanMotion.sq (a + frame x u 0) = FanMotion.sq a + 2*u*proj x a + u^2 := by
  unfold FanMotion.sq proj
  simp only [Prod.fst_add,Prod.snd_add,frame]
  linarith only [congrArg (fun t => u^2*t) (sin_sq_add_cos_sq x)]

theorem native_rigid (B A : Set Point) (hh : 0 < h) (x : ℝ) :
    Rigid (nativeMap B A h x) (wall B A h x) := by
  intro p hp q hq
  let g := score B A x
  let u := offset h g
  let r := p.2/h-q.2/h
  have he : u^2+2*u*g = h^2 := by unfold u offset; linarith only [H_sq h g]
  have hz : r*h = p.2-q.2 := by unfold r; rw [sub_mul,div_mul_cancel₀ _ hh.ne',div_mul_cancel₀ _ hh.ne']
  have hd : proj x (p.1-q.1) = r*g := by
    rw [proj_sub,wall_plane hh hp,wall_plane hh hq,add_sub_add_left_eq_sub,← sub_mul]
  have ha : nativeMap B A h x p - nativeMap B A h x q = p.1-q.1 + frame x (r*u) 0 := by
    rw [nativeMap,nativeMap,add_sub_add_comm]
    congr 1
    change frame x (p.2/h*u) 0 - frame x (q.2/h*u) 0 = _
    ext <;> simp [frame,r] <;> ring
  rw [ha,sq_shift,hd,square,Prod.fst_sub,Prod.snd_sub,← hz]
  linarith only [congrArg (fun t => r^2*t) he]

def twist (b : Point) (x y : ℝ) (a : Point) : Point :=
  b + frame y (proj x (a-b)) (tangent x (a-b))

theorem twist_aff (b : Point) (x y : ℝ) : Aff (twist b x y) := by
  intro p q u v he
  rw [show v = 1-u by linarith]
  ext <;> simp [twist,frame,tangent,proj] <;> ring

theorem twist_sq (b : Point) (x y : ℝ) (p q : Point) :
    FanMotion.sq (twist b x y p - twist b x y q) = FanMotion.sq (p-q) := by
  have ht : twist b x y p - twist b x y q =
      frame y (proj x (p-q)) (tangent x (p-q)) := by
    rw [twist,twist,add_sub_add_left_eq_sub,proj_sub,tangent_sub,proj_sub,tangent_sub,
      proj_sub,tangent_sub]
    ext <;> simp [frame] <;> ring
  rw [ht,sq_frame,← sq_frame x,point_frame]

theorem twist_center (b : Point) (x y : ℝ) : twist b x y b = b := by
  ext <;> simp [twist,tangent,proj,frame]

theorem turn_top (hb : Supports B x b) (ha : Supports A x a) (hh : 0 < h)
    (C : Set Point) (L : ℝ) :
    twist b x (angleAt h C L x) (top B A h x a) = b + place h C L x (a-b) := by
  rw [twist,Native.top_eq hb ha,add_sub_cancel_left,tip_normal,tip_tangent,place_frame hh]

theorem fst_aff : Aff (Prod.fst : Space → Point) := fun _ _ _ _ _ => rfl

theorem fst_rigid (A : Set Point) (z : ℝ) :
    Rigid Prod.fst (layer A z) := by
  rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩
  simp [square,lift]

theorem fst_image (A : Set Point) (z : ℝ) : Prod.fst '' layer A z = A := by
  rw [layer,image_image]
  exact image_id _

theorem lid_aff (σ v : ℝ) : Aff (reflect σ v ∘ (Prod.fst : Space → Point)) :=
  Aff.comp (fun _ _ _ _ he => Reflection.affine _ _ _ _ he) fst_aff

theorem lid_rigid (A : Set Point) (z σ v : ℝ) :
    Rigid (reflect σ v ∘ Prod.fst) (layer A z) := by
  intro p hp q hq
  rw [Function.comp_apply,Function.comp_apply,Reflection.reflected_sq]
  exact fst_rigid A z p hp q hq

end Prismatoid.Solid

