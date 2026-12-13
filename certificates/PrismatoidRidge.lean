import PrismatoidQuotient

/-!
Polyhedral edges are nondegenerate exposed segments. The whole
intersection at each retained adjacency is such an edge. We also
identify the hull with the convex hull of the input points themselves.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {K S T : Set Space} {f g : Space → ℝ} {p : Space} {B A : Set Point}
  {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j : I}

def Ridge (K S : Set Space) := EdgeSegment S ∧ ∃ f, Aff f ∧ S = peak K f

theorem peak_inter (hp : p ∈ peak K f ∩ peak K g) :
    peak K f ∩ peak K g = peak K (f + g) := by
  have ht : p ∈ peak K (f + g) :=
    ⟨hp.1.1,fun q hq => add_le_add (hp.1.2 q hq) (hp.2.2 q hq)⟩
  ext q
  rw [mem_inter_iff,peak_iff hp.1,peak_iff hp.2,peak_iff ht,Pi.add_apply,Pi.add_apply]
  constructor
  · exact fun h => ⟨h.1.1,congrArg₂ (· + ·) h.1.2 h.2.2⟩
  · rintro ⟨hq,he⟩
    have hf := hp.1.2 q hq
    have hg := hp.2.2 q hq
    exact ⟨⟨hq,by linarith only [he,hf,hg]⟩,⟨hq,by linarith only [he,hf,hg]⟩⟩

theorem Facet.ridge (hs : Facet K S) (ht : Facet K T) (he : EdgeSegment (S ∩ T)) :
    Ridge K (S ∩ T) := by
  obtain ⟨_,_,f,hf,rfl⟩ := hs
  obtain ⟨_,_,g,hg,rfl⟩ := ht
  refine ⟨he,f+g,?_,?_⟩
  · intro a b u v h
    simp only [Pi.add_apply,hf _ _ _ _ h,hg _ _ _ _ h,smul_eq_mul]
    ring
  · obtain ⟨p,q,_,e⟩ := he
    exact peak_inter (p := p) (by rw [e]; exact left_mem_segment ℝ _ _)

theorem Embedded.ridge (he : Embedded valid V R F) (ht : Tree valid R r)
    (hc : Catalog K valid V) (h : R j i) :
    Ridge K (V i ∩ V j) ∧ EqOn (F i) (F j) (V i ∩ V j) := by
  obtain ⟨hj,hi⟩ := ht.endpoints h
  obtain ⟨hs,ha⟩ := he.uncut h
  exact ⟨(hc.facets hi).ridge (hc.facets hj) hs,ha⟩

theorem layer_convexHull (A : Set Point) (z : ℝ) :
    layer (convexHull ℝ A) z = convexHull ℝ (layer A z) := by
  apply Set.Subset.antisymm
  · rintro p ⟨a,ha,rfl⟩
    suffices convexHull ℝ A ⊆ lift z ⁻¹' convexHull ℝ (layer A z) from this ha
    apply convexHull_min
    · exact fun x hx => subset_convexHull ℝ (layer A z) (mem_image_of_mem (lift z) hx)
    intro p hp q hq u v hu hv he
    change lift z (u • p + v • q) ∈ convexHull ℝ (layer A z)
    rw [lift_aff z p q u v he]
    exact (convex_convexHull ℝ _) hp hq hu hv he
  · exact convexHull_min (image_mono (subset_convexHull ℝ A))
      (convex_layer (convex_convexHull ℝ _) _)

theorem hull_points (hb : B.Nonempty) (ha : A.Nonempty) (h : ℝ) :
    hull (convexHull ℝ B) (convexHull ℝ A) h = convexHull ℝ (layer B 0 ∪ layer A h) := by
  rw [hull_eq (convex_convexHull ℝ B) (convex_convexHull ℝ A)
    (hb.mono (subset_convexHull ℝ B)) (ha.mono (subset_convexHull ℝ A)),
    layer_convexHull,layer_convexHull,convexHull_convexHull_union_left,convexHull_convexHull_union_right]

end Prismatoid.Solid

