import PrismatoidBloomPyramid
import PrismatoidBloomForward
import PrismatoidBloomPanel
import PrismatoidBloomRoll

/-!
Public statements for convex prismatoids. See the definition
of `EdgeUnfolding.Blooms` in PrismatoidBloomSpec for the motion
conditions. Lean checks the coordinate construction through the
imported proofs.
-/

noncomputable section

namespace Prismatoid.Spec

/-- A pyramid is a full-dimensional convex hull of finitely many
coplanar points and one point off their plane. -/
def IsPyramid (K : Set Space) : Prop :=
  (interior K).Nonempty ∧
    ∃ (base : Finset Space) (apex v : Space) (c : ℝ),
      K = convexHull ℝ ((base : Set Space) ∪ {apex}) ∧
      v ≠ 0 ∧ inner ℝ v apex ≠ c ∧ ∀ x ∈ base, inner ℝ v x = c

end Prismatoid.Spec

namespace Prismatoid

open Set Solid Euclid Petals Sectors ArcTest Coordinates Events

namespace Bloom

theorem graph_blooms {c : Chart} (w : Plan c) {h : ℝ} {valid : FaceId → Prop}
    {R : FaceId → FaceId → Prop} (hh : 0 < h)
    (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (M : Layout (hull c.B c.A h) valid (c.source h) R .base (w.placeMap h))
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j) :
    (M.graphNet g).Blooms := by
  obtain ⟨E,hE,⟨m⟩⟩ := w.chart_opening hh hV hR
    (fun _ hi => ((M.faces.facets hi).compact M.compact).isClosed) (fun _ hi => M.subset hi)
  exact layout_blooms_in M g E hE m

theorem normalized_body {B A : Set Point} {c : Chart} {h : ℝ} (m : Motion)
    (eB : m.f '' B = c.B) (eA : m.f '' A = c.A)
    (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    Layout.restore ((chartIso m).symm.trans g) '' hull c.B c.A h =
      Layout.restore g '' hull B A h := by
  rw [← eB,← eA,← m.hull_image,image_image]
  apply image_congr
  intro p _
  change g ((chartIso m).symm (xyz (m.over p))) = g (xyz p)
  rw [← chartIso_apply,AffineIsometryEquiv.symm_apply_apply]

theorem normalized_layer {B C : Set Point} (m : Motion) (eB : m.f '' B = C) (h : ℝ)
    (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    Layout.restore ((chartIso m).symm.trans g) '' layer C h =
      Layout.restore g '' layer B h := by
  simp only [← eB,layer,image_image]
  apply image_congr
  intro p _
  change g ((chartIso m).symm (xyz (m.over (lift h p)))) = g (xyz (lift h p))
  rw [← chartIso_apply,AffineIsometryEquiv.symm_apply_apply]

theorem horizontal_both_caps {B A : Set Point} {h : ℝ} (hb : Footprint B) (ha : Footprint A)
    (hh : 0 < h) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    ∃ D : Spec.EdgeUnfolding (Layout.restore g '' hull B A h),
      D.PetalChoice (Layout.restore g '' layer B 0) (Layout.restore g '' layer A h) ∧
        D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  obtain ⟨m,c,eB,eA,hA,⟨w⟩⟩ := hb.normalize ha
  let g' := (chartIso m).symm.trans g
  have hi := hull_inside (Disks.full_inside c.base.convex c.base.full)
    (Disks.full_inside (Polygon.convex c.s c.ℓ) hA) hh
  let M : Layout (hull c.B c.A h) c.valid (c.source h) w.parent .base (w.placeMap h) := by
    let n := w.net hh hA
    have hBoundary : (⋃ i ∈ {i | c.valid i}, c.source h i) = frontier (hull c.B c.A h) := by
      ext p
      constructor
      · rintro hp
        obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
        exact (n.catalog.facets hi).frontier hp
      · intro hp
        obtain ⟨i,hi,hp⟩ := c.boundary_member hi hp
        exact mem_iUnion₂.mpr ⟨i,hi,hp⟩
    exact ⟨hull_compact c.base.compact (Polygon.compact _ _) h,
      hull_convex c.base.convex (Polygon.convex _ _) h,hi,w.tree,n.catalog,hBoundary,n.embedded⟩
  have e : ∃ D : Spec.EdgeUnfolding (Layout.restore g' '' hull c.B c.A h),
      D.PetalChoice (Layout.restore g' '' layer c.B 0) (Layout.restore g' '' layer c.A h) ∧
        D.Folds ∧ D.NoExtraContacts ∧ D.Blooms :=
    ⟨M.graphNet g',M.choice g' w.cap_tree (fun _ hv => w.keeps hh hA hv),M.folds g',M.exact_contacts g',
      graph_blooms w hh g' M (fun _ e => e) (fun _ _ e => e)⟩
  rwa [normalized_body m eB eA g,normalized_layer m eB 0 g,normalized_layer m eA h g] at e

theorem horizontal_thin_lid {B A : Set Point} {h : ℝ} (hb : Footprint B) (ha : CapSet A)
    (ht : ¬Full A) (hh : 0 < h) (hi : (interior (hull B A h)).Nonempty)
    (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    ∃ D : Spec.EdgeUnfolding (Layout.restore g '' hull B A h), D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  obtain ⟨m,c,eB,eA,hs,⟨w⟩⟩ := hb.flat_chart ha ht
  let g' := (chartIso m).symm.trans g
  have e : m.spatial '' hull B A h = hull c.B c.A h := by
    change m.over '' hull B A h = _
    rw [m.hull_image,eB,eA]
  have hi' : (interior (hull c.B c.A h)).Nonempty := by
    rw [← e,← Homeomorph.image_interior]
    exact hi.image _
  let M : Layout (hull c.B c.A h) (Plan.sideLabel c) (c.source h) w.sideParent .base (w.placeMap h) :=
    ⟨hull_compact c.base.compact (Polygon.compact _ _) h,
      hull_convex c.base.convex (Polygon.convex _ _) h,hi',w.side_tree,
      c.side_catalog hs hh,c.side_boundary hs hh hi',w.side_embedded hh⟩
  rw [← normalized_body m eB eA g]
  exact ⟨M.graphNet g',M.folds g',M.exact_contacts g',
    graph_blooms w hh g' M (fun _ e => e.1) (fun _ _ e => e.1)⟩

theorem unfold_or_segment {K B A : Set Spec.Space} (hp : Geometry.Layers K B A) :
    (∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts ∧ D.Blooms) ∨
      ∃ p q : Spec.Space, B = segment ℝ p q := by
  obtain ⟨g,b,a,h,hb,ha,hh,ek,eb,_⟩ := hp.position
  by_cases hB : Full b
  · left
    rw [ek]
    by_cases hA : Full a
    · obtain ⟨D,_,he⟩ := horizontal_both_caps ⟨hb,hB⟩ ⟨ha,hA⟩ hh g
      exact ⟨D,he⟩
    · have hi := hp.inside
      rw [ek,← (Layout.restore g).image_interior,image_nonempty] at hi
      exact horizontal_thin_lid ⟨hb,hB⟩ ha hA hh hi g
  · right
    obtain ⟨p,q,he⟩ := hb.flat hB
    rw [eb,he,layer,(lift_aff 0).segment,Layout.restore_segment]
    exact ⟨_,_,rfl⟩

end Bloom

/-- A convex pyramid has a continuous edge unfolding with a
closed disk as its endpoint and no new contacts during opening. -/
theorem pyramid_blooms {K : Set Spec.Space} (hp : Spec.IsPyramid K) :
    ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  obtain ⟨hi,b,s,v,c,hK,hv,hn,hc⟩ := hp
  apply Bloom.pyramid_of_layers (B := convexHull ℝ (b : Set Spec.Space)) (s := s)
  refine ⟨hi,by rw [convexHull_convexHull_union_left,hK],⟨_,b.finite_toSet,rfl⟩,
    ⟨{s},Set.finite_singleton _, (convexHull_singleton _).symm⟩,
    v,c,inner ℝ v s,hv,hn.symm,Geometry.keep_level (fun p hp => hc p hp),?_⟩
  intro p hp
  rw [Set.mem_singleton_iff.mp hp]

/-- Continuous opening with either polygonal cap chosen as the base. -/
theorem parallel_planes_bloom {K B A : Set Spec.Space} (hp : Spec.IsPrismatoid K B A) :
    ∃ D : Spec.EdgeUnfolding K, D.PetalChoice B A ∧ D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  obtain ⟨g,b,a,h,hb,ha,hh,rfl,rfl,rfl⟩ := Geometry.frame hp
  obtain ⟨s,hs,hs'⟩ := points_of_euclidean b hb
  obtain ⟨t,ht,ht'⟩ := points_of_euclidean a ha
  have hB := Footprint.of_interior s hs'
  have hA := Footprint.of_interior t ht'
  have e := Bloom.horizontal_both_caps hB hA hh g
  have he := hull_points (convexHull_nonempty_iff.mp hB.nonempty)
    (convexHull_nonempty_iff.mp hA.nonempty) h
  rw [Layout.restore_image,Layout.restore_image,Layout.restore_image,xyz_layer,xyz_layer,
    xy_aff.convex_hull,xy_aff.convex_hull,hs,ht] at e
  have hk : xyz '' hull (convexHull ℝ (s : Set Point)) (convexHull ℝ (t : Set Point)) h =
      Spec.prism b a h := by
    rw [he,xyz_aff.convex_hull,image_union,xyz_layer,xyz_layer,hs,ht]
    rfl
  rwa [hk] at e

/-- Every full-dimensional convex prismatoid has a continuous edge
unfolding. Point and segment sections are included. -/
theorem two_planes_bloom {K : Set Spec.Space} (hp : Spec.OnTwoPlanes K) :
    ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  obtain ⟨B,A,h⟩ := Geometry.levels_of_vertices hp
  rcases Bloom.unfold_or_segment h with e | ⟨p,q,rfl⟩
  · exact e
  rcases Bloom.unfold_or_segment h.swap with e | ⟨r,s,rfl⟩
  · exact e
  have he : K = convexHull ℝ (({p,q,r} : Set Spec.Space) ∪ {s}) := by
    rw [h.body,← convexHull_pair,← convexHull_pair,
      convexHull_convexHull_union_left,convexHull_convexHull_union_right]
    congr 1
    ext
    simp
    tauto
  obtain ⟨v,c,hn,hc⟩ := Geometry.common_plane p q r
  have hne : inner ℝ v s ≠ c := by
    intro e
    have hi := h.inside
    rw [he] at hi
    apply Geometry.one_level_impossible hi hn (c := c)
    apply Geometry.keep_level
    rintro x (hx | hx)
    · exact hc _ hx
    · exact (mem_singleton_iff.mp hx).symm ▸ e
  apply pyramid_blooms
  classical
  refine ⟨h.inside,{p,q,r},s,v,c,?_,hn,hne,?_⟩
  · simpa only [Finset.coe_insert,Finset.coe_singleton] using he
  · simpa only [← Finset.mem_coe,Finset.coe_insert,Finset.coe_singleton] using hc

end Prismatoid
