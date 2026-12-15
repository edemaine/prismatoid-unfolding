import PrismatoidEmbed

/-!
The physical hull in coordinates (p,z) with p in the horizontal
plane. The height coordinate is the actual z coordinate. Squared
length is the Euclidean sum of squares, not the product sup norm.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

abbrev Space := Point × ℝ

namespace Solid

variable {E F G : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  [AddCommMonoid G] [Module ℝ G] {f : E → F} {g : F → G}

def Aff (f : E → F) := ∀ (a b : E) (u v : ℝ), u+v = 1 →
  f (u • a + v • b) = u • f a + v • f b

theorem Aff.comp (hg : Aff g) (hf : Aff f) : Aff (g ∘ f) := by
  intro a b u v he
  rw [Function.comp_apply,hf _ _ _ _ he,hg _ _ _ _ he]
  rfl

theorem Aff.segment (h : Aff f) (a b : E) :
    f '' _root_.segment ℝ a b = _root_.segment ℝ (f a) (f b) := by
  ext x
  constructor
  · rintro ⟨_,⟨u,v,hu,hv,he,rfl⟩,rfl⟩
    exact ⟨u,v,hu,hv,he,(h _ _ _ _ he).symm⟩
  · rintro ⟨u,v,hu,hv,he,rfl⟩
    exact ⟨_,⟨u,v,hu,hv,he,rfl⟩,h _ _ _ _ he⟩

theorem Aff.join (hf : Aff f) (s t : Set E) :
    f '' convexJoin ℝ s t = convexJoin ℝ (f '' s) (f '' t) := by
  ext x
  rw [mem_convexJoin]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨a,ha,b,hb,hp⟩ := mem_convexJoin.mp hp
    exact ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,by
      rw [← hf.segment]; exact mem_image_of_mem _ hp⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,hp⟩
    rw [← hf.segment] at hp
    obtain ⟨p,hp,rfl⟩ := hp
    exact ⟨p,mem_convexJoin.mpr ⟨a,ha,b,hb,hp⟩,rfl⟩

variable {B A : Set Point} {x y z h k d : ℝ} {a b : Point} {p q : Space} {W : Set Space}

def lift (h : ℝ) (p : Point) : Space := (p,h)
def layer (A : Set Point) (z : ℝ) := lift z '' A
def exposed (A : Set Point) (x : ℝ) := {p | Supports A x p}
def hull (B A : Set Point) (h : ℝ) := convexJoin ℝ (layer B 0) (layer A h)
def wall (B A : Set Point) (h x : ℝ) := hull (exposed B x) (exposed A x) h

def square (p : Space) := FanMotion.sq p.1 + p.2^2

def Rigid (f : Space → Point) (W : Set Space) :=
  ∀ p ∈ W, ∀ q ∈ W, FanMotion.sq (f p-f q) = square (p-q)

theorem sq_zero {p : Point} : FanMotion.sq p = 0 ↔ p = 0 := by
  unfold FanMotion.sq
  constructor
  · intro h
    exact Prod.ext (show p.1 = 0 by nlinarith [sq_nonneg p.2])
      (show p.2 = 0 by nlinarith [sq_nonneg p.1])
  · rintro rfl; simp

theorem square_zero {p : Space} : square p = 0 ↔ p = 0 := by
  unfold square
  constructor
  · intro h
    have ht : 0 ≤ FanMotion.sq p.1 := by unfold FanMotion.sq; positivity
    have he : p.2 = 0 := by nlinarith
    exact Prod.ext (sq_zero.mp (by rw [he] at h; linarith)) he
  · rintro rfl; simp [FanMotion.sq]

theorem Rigid.inj {f : Space → Point} (hr : Rigid f W) : Set.InjOn f W := by
  intro p hp q hq he
  have hz := hr p hp q hq
  rw [he,sub_self,show FanMotion.sq 0 = 0 by simp [FanMotion.sq]] at hz
  exact sub_eq_zero.mp (square_zero.mp hz.symm)

theorem lift_aff (z : ℝ) : Aff (lift z) := by
  intro a b u v he
  apply Prod.ext
  · rfl
  · simp only [lift,Prod.snd_add,Prod.smul_snd,smul_eq_mul,← add_mul,he,one_mul]

theorem layer_mem : p ∈ layer A z ↔ p.1 ∈ A ∧ p.2 = z := by
  constructor
  · rintro ⟨a,ha,rfl⟩; exact ⟨ha,rfl⟩
  · rintro ⟨ha,e⟩; exact ⟨_,ha,by rw [← e]; rfl⟩

theorem convex_layer (hv : Convex ℝ A) (z : ℝ) : Convex ℝ (layer A z) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv' he
  exact ⟨_,hv ha hb hu hv' he,lift_aff z _ _ _ _ he⟩

theorem compact_layer (hc : IsCompact A) (z : ℝ) : IsCompact (layer A z) :=
  hc.image (by unfold lift; fun_prop)

theorem hull_eq (hb : Convex ℝ B) (ha : Convex ℝ A) (hb' : B.Nonempty) (ha' : A.Nonempty)
    (h : ℝ) : hull B A h = convexHull ℝ (layer B 0 ∪ layer A h) :=
  ((convex_layer hb _).convexHull_union (convex_layer ha _) (hb'.image _) (ha'.image _)).symm

theorem mem_hull : p ∈ hull B A h ↔ ∃ b ∈ B, ∃ a ∈ A, p ∈ segment ℝ (lift 0 b) (lift h a) := by
  rw [hull,mem_convexJoin]
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,_,⟨a,ha,rfl⟩,hp⟩
    exact ⟨b,hb,a,ha,hp⟩
  · rintro ⟨b,hb,a,ha,hp⟩
    exact ⟨_,⟨b,hb,rfl⟩,_,⟨a,ha,rfl⟩,hp⟩

theorem mem_wall : p ∈ wall B A h x ↔
    ∃ b a, Supports B x b ∧ Supports A x a ∧ p ∈ segment ℝ (lift 0 b) (lift h a) := by
  rw [wall,mem_hull]
  exact ⟨fun ⟨b,hb,a,ha,hp⟩ => ⟨b,a,hb,ha,hp⟩,fun ⟨b,a,hb,ha,hp⟩ => ⟨b,hb,a,ha,hp⟩⟩

theorem wall_end (B A : Set Point) (h : ℝ) : wall B A h (2*π) = wall B A h 0 := by
  ext p
  simp only [mem_wall,supports_end]

theorem in_hull (hp : p ∈ wall B A h x) : p ∈ hull B A h := by
  obtain ⟨b,a,hb,ha,he⟩ := mem_wall.mp hp
  exact mem_hull.mpr ⟨b,hb.1,a,ha.1,he⟩

theorem height_coord {u v : ℝ} (b a : Point) (hh : 0 < h) :
    ((u • lift 0 b + v • lift h a : Space).2)/h = v := by
  simp [lift,hh.ne']

theorem wall_plane (hh : 0 < h) (hp : p ∈ wall B A h x) :
    proj x p.1 = support B x + (p.2/h)*score B A x := by
  obtain ⟨b,a,hb,ha,u,v,hu,hv,he,rfl⟩ := mem_wall.mp hp
  rw [height_coord _ _ hh,score,support_eq hb,support_eq ha]
  change proj x (u • b + v • a) = _
  rw [proj_linear,show u = 1-v by linarith]
  ring

theorem wall_base (hh : 0 < h) (hp : p ∈ wall B A h x) (hz : p.2 = 0) :
    Supports B x p.1 := by
  obtain ⟨b,a,hb,ha,u,v,hu,hv,he,rfl⟩ := mem_wall.mp hp
  have ht := height_coord (u := u) (v := v) b a hh
  rw [hz,zero_div] at ht
  rw [← ht,show u = 1 by linarith,zero_smul,one_smul,add_zero]
  exact hb

theorem wall_top (hh : 0 < h) (hp : p ∈ wall B A h x) (hz : p.2 = h) :
    Supports A x p.1 := by
  obtain ⟨b,a,hb,ha,u,v,hu,hv,he,rfl⟩ := mem_wall.mp hp
  have ht := height_coord (u := u) (v := v) b a hh
  rw [hz,div_self hh.ne'] at ht
  rw [← ht,show u = 0 by linarith,zero_smul,one_smul,zero_add]
  exact ha

end Solid

end Prismatoid

