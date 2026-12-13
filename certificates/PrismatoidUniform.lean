import PrismatoidTransport

/-!
Uniformity in height. Every indexed face is fixed at height 1,
then stretched vertically in the original coordinates. The parent
relation and the indexing are quantified before the height.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

namespace Solid

def stretch (h : ℝ) (p : Space) : Space := (p.1,h*p.2)

theorem stretch_aff (h : ℝ) : Aff (stretch h) := by
  intro p q u v _
  apply Prod.ext
  · rfl
  · simp only [stretch,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    ring

theorem stretch_layer (A : Set Point) (h z : ℝ) :
    stretch h '' layer A z = layer A (h*z) := by
  rw [layer,image_image]
  rfl

theorem stretch_hull (B A : Set Point) (h : ℝ) :
    stretch h '' hull B A 1 = hull B A h := by
  rw [hull,(stretch_aff h).join,stretch_layer,stretch_layer,mul_zero,mul_one]
  rfl

theorem stretch_wall (B A : Set Point) (h x : ℝ) :
    stretch h '' wall B A 1 x = wall B A h x := stretch_hull _ _ _

theorem stretch_source (c : Chart) (h : ℝ) (i : FaceId) :
    stretch h '' c.source 1 i = c.source h i := by
  cases i with
  | base => exact (stretch_layer _ _ _).trans (by rw [mul_zero]; rfl)
  | lid => exact (stretch_layer _ _ _).trans (by rw [mul_one]; rfl)
  | bottom _ | upper _ => exact stretch_wall _ _ _ _

theorem stretch_pull (m : Motion) (h : ℝ) (S : Set Space) :
    stretch h '' (m.over ⁻¹' S) = m.over ⁻¹' (stretch h '' S) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,hq,rfl⟩
  · rintro ⟨q,hq,he⟩
    obtain ⟨s,rfl⟩ := m.over_onto q
    exact ⟨s,hq,m.over_inj he⟩

/-- The same physical facets and hinges work for every height.
The placement maps can depend on the height. -/
def UniformNet (B A : Set Point) : Prop :=
  ∃ (valid : FaceId → Prop) (V : FaceId → Set Space) (R : FaceId → FaceId → Prop),
    CapTree valid R .base .lid ∧
    ∀ h : ℝ, 0 < h → ∃ F : FaceId → Space → Point,
      PetalNet B A h valid (fun i => stretch h '' V i) R .base .lid F

end Solid

theorem uniform_petal {B A : Set Point} (hb : Footprint B) (ha : Footprint A) :
    UniformNet B A := by
  obtain ⟨m,c,hb',ha',hf,⟨w⟩⟩ := hb.normalize ha
  refine ⟨c.valid,fun i => m.over ⁻¹' c.source 1 i,w.parent,w.cap_tree,?_⟩
  intro h hh
  have hn := w.net hh hf
  rw [← hb',← ha'] at hn
  refine ⟨fun i => w.placeMap h i ∘ m.over,?_⟩
  simp only [stretch_pull,stretch_source]
  exact m.net_pull hn

/-- Start with two arbitrary finite sets in the plane with
full-dimensional convex hulls. No cyclic order is part of the input. -/
theorem prescribed_base (b a : Finset Point)
    (hb : (interior (convexHull ℝ (b : Set Point))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Point))).Nonempty) :
    UniformNet (convexHull ℝ (b : Set Point)) (convexHull ℝ (a : Set Point)) :=
  uniform_petal (Footprint.of_interior b hb) (Footprint.of_interior a ha)

theorem either_cap (b a : Finset Point)
    (hb : (interior (convexHull ℝ (b : Set Point))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Point))).Nonempty) :
    UniformNet (convexHull ℝ (b : Set Point)) (convexHull ℝ (a : Set Point)) ∧
    UniformNet (convexHull ℝ (a : Set Point)) (convexHull ℝ (b : Set Point)) :=
  ⟨prescribed_base b a hb ha,prescribed_base a b ha hb⟩

end Prismatoid

