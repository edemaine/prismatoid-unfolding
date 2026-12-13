import PrismatoidPlane

/-!
Construct a transverse segment whose union with the common edge
has convex hull inside the two incident faces. The crossing can
always be moved into the edge by scaling toward its midpoint.
-/

noncomputable section

namespace Prismatoid.Disks

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions AffineMap

open scoped Topology

variable {S T U : Set Point} {a b p q m : Point} {x r e : ℝ}

theorem proj_line (x : ℝ) (a b : Point) (t : ℝ) :
    proj x (lineMap a b t) = proj x a + t*(proj x b-proj x a) := by
  rw [lineMap_apply_module,proj_linear]
  ring

theorem through_line (a b : Point) (x r : ℝ) (h : proj x a ≠ proj x b) :
    ∃ t : ℝ, proj x (lineMap a b t) = r := by
  exact ⟨(r-proj x a)/(proj x b-proj x a),by
    rw [proj_line,div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]; ring⟩

theorem on_line (hn : a ≠ b) (he : proj x a = proj x b) (hp : proj x p = proj x a) :
    ∃ t : ℝ, lineMap a b t = p := by
  have ht : tangent x a ≠ tangent x b := fun e => hn (point_equal he e)
  obtain ⟨t,h⟩ := through_line a b (x+π/2) (tangent x p) ht
  exact ⟨t,point_equal (by rw [proj_line,he,hp,he]; ring) h⟩

theorem small (s : ℝ) : ∃ e ∈ Ioo (0 : ℝ) 1, (1-e)/2 + e*s ∈ Icc (0 : ℝ) 1 := by
  let f (e : ℝ) := (1-e)/2 + e*s
  have hc : Continuous f := by unfold f; fun_prop
  have ho : f ⁻¹' Ioo (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by norm_num [f]) (by norm_num [f]))
  have h₁ : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨e,he,hf⟩ := Filter.nonempty_of_mem (Filter.inter_mem h₁ (nhdsWithin_le_nhds ho))
  exact ⟨e,he,Ioo_subset_Icc_self hf⟩

theorem line_commute (m p q : Point) (e t : ℝ) :
    lineMap (lineMap m p e) (lineMap m q e) t = lineMap m (lineMap p q t) e := by
  simp only [lineMap_apply_module]
  module

theorem line_combine (a b : Point) (e t : ℝ) :
    lineMap (lineMap a b (1/2 : ℝ)) (lineMap a b t) e = lineMap a b ((1-e)/2+e*t) := by
  simp only [lineMap_apply_module]
  module

theorem still_off (hm : proj x m = r) (hp : proj x p ≠ r) (he : 0 < e) :
    proj x (lineMap m p e) ≠ r := by
  rw [proj_line,hm]
  exact fun h => (mul_ne_zero he.ne' (sub_ne_zero.mpr hp)) (by linarith)

theorem segment_through (hs : Convex ℝ S) (ht : Convex ℝ T) (hp : p ∈ S) (hq : q ∈ T)
    (hm : m ∈ S ∩ T) (he : m ∈ Set.range (lineMap p q : ℝ → Point)) :
    segment ℝ p q ⊆ S ∪ T := by
  rw [← openSegment_subset_iff_segment_subset (show p ∈ S ∪ T from Or.inl hp) (Or.inr hq)]
  apply (openSegment_subset_union p q he).trans
  refine insert_subset_iff.mpr ⟨Or.inl hm.1,union_subset ?_ ?_⟩
  · exact (openSegment_subset_segment _ _ _).trans
      ((hs.segment_subset hp hm.1).trans subset_union_left)
  · exact (openSegment_subset_segment _ _ _).trans
      ((ht.segment_subset hm.2 hq).trans subset_union_right)

theorem different_off (ht : Body T) (ha : a ∈ T) (p : Point) (x : ℝ) :
    ∃ q ∈ T, proj x q ≠ proj x a ∧ proj x p ≠ proj x q := by
  obtain ⟨q,hq,he⟩ := off_line (full_of_interior ht.inside) x (proj x a)
  by_cases h : proj x p = proj x q
  · refine ⟨lineMap a q (1/2 : ℝ),ht.convex.segment_subset ha hq
      (lineMap_mem_segment ℝ _ _ (by constructor <;> norm_num)),?_,?_⟩
    · exact still_off rfl he (by norm_num)
    · rw [proj_line,h]; intro e; exact he (by linarith)
  · exact ⟨q,hq,he,h⟩

theorem transverse (hs : Body S) (ht : Body T) (hn : a ≠ b)
    (he : proj x a = proj x b) (hu : segment ℝ a b ⊆ S ∩ T) :
    ∃ p ∈ S, ∃ q ∈ T, proj x p ≠ proj x a ∧ proj x q ≠ proj x a ∧ segment ℝ p q ⊆ S ∪ T := by
  obtain ⟨p,hp,hp'⟩ := off_line (full_of_interior hs.inside) x (proj x a)
  obtain ⟨q,hq,hq',hne⟩ := different_off ht (hu (left_mem_segment _ _ _)).2 p x
  obtain ⟨t,hz⟩ := through_line p q x (proj x a) hne
  obtain ⟨s,hw⟩ := on_line hn he hz
  obtain ⟨e,he',hw'⟩ := small s
  let m : Point := lineMap a b (1/2 : ℝ)
  have hm : m ∈ segment ℝ a b := lineMap_mem_segment ℝ _ _ (by constructor <;> norm_num)
  have hm' : proj x m = proj x a := (flat_projection he hm).trans he.symm
  have h₁ := hs.convex.segment_subset (hu hm).1 hp
    (lineMap_mem_segment ℝ _ _ (Ioo_subset_Icc_self he'))
  have h₂ := ht.convex.segment_subset (hu hm).2 hq
    (lineMap_mem_segment ℝ _ _ (Ioo_subset_Icc_self he'))
  refine ⟨_,h₁,_,h₂,still_off hm' hp' he'.1,still_off hm' hq' he'.1,?_⟩
  apply segment_through hs.convex ht.convex h₁ h₂ (hu (lineMap_mem_segment ℝ _ _ hw'))
  exact ⟨t,by rw [line_commute,← hw]; exact line_combine _ _ _ _⟩

end Prismatoid.Disks

