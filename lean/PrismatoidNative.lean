import PrismatoidFanLid

/-!
The entire native face (a trapezoid if both supports are edges).
All points are either on the base edge or have a unique normal.
No genericity assumptions on the two exposed sets are needed.
-/

noncomputable section

namespace Prismatoid.Native

open Set Real Petals Sectors ArcTest FanMotion Coordinates Development

variable {B A : Set Point} {x y h t d v : ℝ} {a b p : Point}

/-- Our sign convention here is upper support minus lower. -/
def score (B A : Set Point) (x : ℝ) := support A x - support B x

def top (B A : Set Point) (h x : ℝ) (a : Point) :=
  a + frame x (offset h (score B A x)) 0

def face (B A : Set Point) (h x : ℝ) :=
  convexJoin ℝ {b | Supports B x b} (top B A h x '' {a | Supports A x a})

theorem score_eq (hb : Supports B x b) (ha : Supports A x a) :
    score B A x = difference x b a := by
  rw [score,support_eq hb,support_eq ha,difference]

theorem mem_face :
    p ∈ face B A h x ↔ ∃ b a, Supports B x b ∧ Supports A x a ∧
        p ∈ segment ℝ b (top B A h x a) := by
  rw [face,mem_convexJoin]
  constructor
  · rintro ⟨b,hb,_,⟨a,ha,rfl⟩,hp⟩
    exact ⟨b,a,hb,ha,hp⟩
  · rintro ⟨b,a,hb,ha,hp⟩
    exact ⟨b,hb,_,⟨a,ha,rfl⟩,hp⟩

theorem convex_top (ha : Convex ℝ A) (B : Set Point) (h x : ℝ) :
    Convex ℝ (top B A h x '' {a | Supports A x a}) := by
  rintro _ ⟨a,ha',rfl⟩ _ ⟨b,hb,rfl⟩ u w hu hw he
  refine ⟨_,support_convex ha x ha' hb hu hw he,?_⟩
  rw [show w = 1-u by linarith]
  ext <;> simp [top] <;> ring

theorem face_eq (hb : Convex ℝ B) (ha : Convex ℝ A)
    (bl : Supports B x b) (au : Supports A x a) (h : ℝ) :
    face B A h x =
      convexHull ℝ ({b | Supports B x b} ∪ (top B A h x '' {a | Supports A x a})) := by
  exact ((support_convex hb x).convexHull_union (convex_top ha B h x)
    ⟨b,bl⟩ ⟨_,a,au,rfl⟩).symm

theorem classify (hp : p ∈ face B A h x) :
    Supports B x p ∨ located B A h x p := by
  obtain ⟨b,a,hb,ha,u,w,hu,hw,he,rfl⟩ := mem_face.mp hp
  rcases hw.eq_or_lt with e | e
  · rw [← e,show u = 1 by linarith,one_smul,zero_smul,add_zero]
    exact Or.inl hb
  · refine Or.inr ⟨b,a,w,w*offset h (difference x b a),hb,ha,e,
      by linarith,?_,le_rfl,fun _ => rfl⟩
    rw [top,score_eq hb ha,show u = 1-w by linarith,smul_add,← add_assoc]
    ext <;> simp [frame,mul_assoc]

theorem base_contact (hh : 0 < h) (hp : p ∈ face B A h x) (hb : p ∈ B) :
    Supports B x p := by
  rcases classify hp with h | h
  · exact h
  exact (h.outside hh hb).elim

theorem separate (hh : 0 < h) (hp : p ∈ face B A h x) (hp' : p ∈ face B A h y)
    (hn : normal x ≠ normal y) : Supports B x p ∧ Supports B y p := by
  have hb : p ∈ B := by
    rcases classify hp with h₁ | h₁
    · exact h₁.1
    rcases classify hp' with h₂ | h₂
    · exact h₂.1
    exact (hn (h₁.unique hh h₂)).elim
  exact ⟨base_contact hh hp hb,base_contact hh hp' hb⟩

theorem top_eq (hb : Supports B x b) (ha : Supports A x a) (h : ℝ) :
    top B A h x a = b + tip h x (a-b) := by
  rw [top,score_eq hb ha,difference,tip,proj_sub]
  abel

theorem flat_height (hb : Supports B x b) (ha : Supports A x a) (h : ℝ) :
    proj x (top B A h x a) = proj x b + H h (score B A x) := by
  rw [top,proj_plus,proj_frame,sub_self,cos_zero,mul_one,offset,score_eq hb ha,difference]
  ring

theorem rib_length (hb : Supports B x b) (ha : Supports A x a) (h : ℝ) :
    FanMotion.sq (top B A h x a-b) = h^2 + FanMotion.sq (a-b) := by
  rw [top,score_eq hb ha,difference,add_sub_right_comm,← proj_sub]
  generalize a-b = z
  let u := offset h (proj x z)
  have he := H_sq h (proj x z)
  change FanMotion.sq (z + frame x u 0) = h^2 + FanMotion.sq z
  have hu : u^2+2*u*proj x z = h^2 := by unfold u offset; linarith only [he]
  unfold FanMotion.sq
  simp only [Prod.fst_add,Prod.snd_add,frame]
  unfold proj at hu
  linarith only [hu,congrArg (fun t => u^2*t) (sin_sq_add_cos_sq x)]

theorem attached {f : FanChain.Fan} (hb : Supports B f.L f.b) (h : ℝ) :
    top B (Polygon.body f.s f.ℓ) h f.L (Assembly.afterVertex f.s f.ℓ f.L) =
       f.attached h := by
  rw [top_eq hb (f.cap.outgoing ⟨f.start,f.order.trans_le f.stop⟩).1]
  rfl

theorem attached_in {f : FanChain.Fan} (hb : Supports B f.L f.b)
    (hp : p ∈ segment ℝ f.b (f.attached h)) :
    p ∈ face B (Polygon.body f.s f.ℓ) h f.L := by
  exact mem_face.mpr ⟨_,_,hb,(f.cap.outgoing ⟨f.start,f.order.trans_le f.stop⟩).1,
    (attached hb h).symm ▸ hp⟩

end Prismatoid.Native

