import PrismatoidClassify

/-!
Explicit exposing functionals for both caps and all genuine side
faces. A two-dimensional side face determines its angular normal
uniquely from its intersection with at least one cap.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions

variable {B A : Set Point} {h x y k : ℝ} {a b : Point}

theorem in_low (hb : b ∈ B) (ha : A.Nonempty) (h : ℝ) :
    lift 0 b ∈ hull B A h := subset_convexJoin_left (ha.image _) ⟨_,hb,rfl⟩

theorem in_high (hb : B.Nonempty) (ha : a ∈ A) (h : ℝ) :
    lift h a ∈ hull B A h := subset_convexJoin_right (hb.image _) ⟨_,ha,rfl⟩

theorem base_facet (hh : 0 < h) (hb : Full B) (ha : A.Nonempty) :
    Facet (hull B A h) (layer B 0) := by
  obtain ⟨b,hb',_⟩ := hb 0
  obtain ⟨a,ha⟩ := ha
  refine ⟨not_thin_layer hb _,?_,fun p => -p.2,?_,?_⟩
  · intro he
    have hx := in_high ⟨_,hb'⟩ ha h
    rw [← he] at hx
    exact hh.ne' (layer_mem.mp hx).2
  · intro p q u v _
    simp [add_comm]
  · let f (p : Space) := -p.2
    have hf : Aff f := by intro p q u v _; simp [f,add_comm]
    have he : ∀ p z, f (lift z p) = -z := fun _ _ => rfl
    have hl : lift 0 b ∈ peak (layer B 0) f := by
      rw [constant_peak (g := fun z => -z) he]
      exact ⟨_,hb',rfl⟩
    have ht : lift h a ∈ peak (layer A h) f := by
      rw [constant_peak (g := fun z => -z) he]
      exact ⟨_,ha,rfl⟩
    exact ((peak_strict hf hl ht (neg_lt_neg hh)).trans
      (constant_peak (g := fun z => -z) he _ _)).symm

theorem lid_facet (hh : 0 < h) (hb : B.Nonempty) (ha : Full A) :
    Facet (hull B A h) (layer A h) := by
  obtain ⟨a,ha',_⟩ := ha 0
  obtain ⟨b,hb⟩ := hb
  refine ⟨not_thin_layer ha _,?_,Prod.snd,?_,?_⟩
  · intro he
    have hx := in_low hb ⟨_,ha'⟩ h
    rw [← he] at hx
    exact hh.ne (layer_mem.mp hx).2
  · exact fun _ _ _ _ _ => rfl
  · have hf : Aff (Prod.snd : Space → ℝ) := fun _ _ _ _ _ => rfl
    have he : ∀ p z, (lift z p).2 = id z := fun _ _ => rfl
    have hl : lift 0 b ∈ peak (layer B 0) Prod.snd := by
      rw [constant_peak he]; exact ⟨_,hb,rfl⟩
    have ht : lift h a ∈ peak (layer A h) Prod.snd := by
      rw [constant_peak he]; exact ⟨_,ha',rfl⟩
    rw [hull,convexJoin_comm]
    exact ((peak_strict hf ht hl hh).trans (constant_peak he _ _)).symm

def slope (x k : ℝ) (p : Space) := proj x p.1 + k*p.2

theorem slope_aff (x k : ℝ) : Aff (slope x k) := by
  intro p q u v _
  simp only [slope,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    proj_linear,smul_eq_mul]
  ring

theorem slope_peak (A : Set Point) (x k z : ℝ) :
    peak (layer A z) (slope x k) = layer (exposed A x) z :=
  planar_peak (r := 1) (g := fun t => k*t) (fun _ _ => by rw [one_mul]; rfl) zero_lt_one _ _

theorem wall_facet (hh : 0 < h) (hf : Full B) (hb : Supports B x b) (ha : Supports A x a)
    (ht : ¬Thin (wall B A h x)) : Facet (hull B A h) (wall B A h x) := by
  let k := (proj x b-proj x a)/h
  refine ⟨ht,?_,slope x k,slope_aff _ _,?_⟩
  · intro he
    obtain ⟨d,hd,e,he',ht⟩ := hf x
    have hw := in_low hd ⟨_,ha.1⟩ h
    rw [← he] at hw
    exact ht.not_ge ((wall_base hh hw rfl).2 _ he')
  · have hl : lift 0 b ∈ peak (layer B 0) (slope x k) := by
      rw [slope_peak]; exact ⟨_,hb,rfl⟩
    have hu : lift h a ∈ peak (layer A h) (slope x k) := by
      rw [slope_peak]; exact ⟨_,ha,rfl⟩
    have he : slope x k (lift 0 b) = slope x k (lift h a) := by
      simp [slope,lift,k,div_mul_cancel₀ _ hh.ne']
    rw [hull,peak_tie (slope_aff _ _) hl hu he,slope_peak,slope_peak]
    rfl

theorem common_normal (hf : Full B) (hw : Supports B x b) (hw' : Supports B y b)
    (he : Edge A x)
    (hm : ∀ p, Supports A x p → Supports A y p) : normal x = normal y := by
  obtain ⟨a,b,ha,hb,ht⟩ := he.endpoints
  have ha' := hm _ ha.1
  have hb' := hm _ hb.1
  have h₁ := (ha.1.2 _ hb.1.1).antisymm (hb.1.2 _ ha.1.1)
  have h₂ := (ha'.2 _ hb'.1).antisymm (hb'.2 _ ha'.1)
  rw [proj_rotate y x b,proj_rotate y x a,h₁,add_right_inj] at h₂
  have hs : sin (y-x) = 0 := (mul_eq_zero.mp
    (show (tangent x b-tangent x a)*sin (y-x) = 0 by rw [sub_mul,h₂,sub_self])).resolve_left
      (sub_pos.mpr ht).ne'
  have hc : cos (y-x) = 1 ∨ cos (y-x) = -1 := by
    have h := sin_sq_add_cos_sq (y-x)
    rw [hs] at h
    rcases mul_eq_zero.mp (show (cos (y-x)-1)*(cos (y-x)+1) = 0 by linarith) with k | k
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hc with h | h
  · exact normal_cos h
  · have neg (p : Point) : proj y p = -proj x p := by rw [proj_rotate y x p,hs,h]; ring
    obtain ⟨u,hu,v,hv,hlt⟩ := hf x
    have h' := hw'.2 _ hu
    rw [neg,neg] at h'
    linarith [hw.2 _ hv]

theorem edge_normal (hf : Full A) (he : Edge A x)
    (hm : ∀ p, Supports A x p → Supports A y p) : normal x = normal y := by
  obtain ⟨p,_,hp,_⟩ := he.endpoints
  exact common_normal hf hp.1 (hm p hp.1) he hm

theorem same_wall_low (hh : 0 < h) (hf : Full B) (he : Edge B x) (ha : Supports A x a)
    (hm : wall B A h x ⊆ wall B A h y) : normal x = normal y :=
  edge_normal hf he fun _ hb => wall_base hh (hm (wall_low hb ha h)) rfl

theorem same_wall_high (hh : 0 < h) (hf : Full B) (he : Edge A x) (hb : Supports B x b)
    (hm : wall B A h x ⊆ wall B A h y) : normal x = normal y := by
  obtain ⟨_,_,ha,_⟩ := he.endpoints
  exact common_normal hf hb (wall_base hh (hm (wall_low hb ha.1 h)) rfl) he
    fun _ ha => wall_top hh (hm (wall_high hb ha h)) rfl

end Prismatoid.Solid

