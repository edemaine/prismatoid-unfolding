import PrismatoidHeight
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Transfer to the formal abstract

Expose the hinge graph and maps as ordinary witnesses. For the all-height
theorem, identify exposed polygonal pieces with supporting sections so that
both statements use exactly the same notion of face.
-/

noncomputable section

namespace Prismatoid.AbstractBridge

open Spec Set

def hullPolygon (Q : Set Plane) : Prop :=
  (interior Q).Nonempty ∧ ∃ q : Finset Plane, Q = convexHull ℝ q

/-- The tight inequalities distinguish extreme points. If x and y have
the same tight inequalities, the line from x through y can continue
a little beyond y without leaving Q, contradicting extremality. -/
theorem polygon_of_halfplanes {Q : Set Plane} (h : Spec.Polygon Q) : hullPolygon Q := by
  obtain ⟨hc,hi,n,L,eq⟩ := h
  have mem (x : Plane) : x ∈ Q ↔ ∀ i, 0 ≤ L i x := Set.ext_iff.mp eq x
  have cv : Convex ℝ Q := by
    have e : Q = ⋂ i, (L i) ⁻¹' Ici 0 := by ext x; simp [mem]
    rw [e]
    exact convex_iInter fun i => (convex_Ici _).affine_preimage (L i)
  let tight (x : Plane) := {i | L i x = 0}
  have inj : InjOn tight (Q.extremePoints ℝ) := by
    intro x hx y hy he
    by_contra hn
    let line : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x y
    have near : ∀ᶠ t in nhds (1 : ℝ), line t ∈ Q := by
      simp only [mem,Filter.eventually_all]
      intro i
      rcases ((mem y).mp hy.1 i).eq_or_lt with h | h
      · have hx' : L i x = 0 := (Set.ext_iff.mp he i).mpr h.symm
        exact Filter.Eventually.of_forall fun t => by
          simp [line,AffineMap.apply_lineMap,hx',h.symm]
      · have cont : Continuous (fun t => L i (line t)) :=
          (L i).continuous_of_finiteDimensional.comp line.continuous_of_finiteDimensional
        exact (cont.continuousAt.eventually (lt_mem_nhds (by simpa [line] using h))).mono
          fun _ ht => le_of_lt ht
    obtain ⟨t,ht,hq⟩ := (Filter.Eventually.and
      (show ∀ᶠ t in nhdsWithin (1 : ℝ) (Ioi 1), 1 < t from self_mem_nhdsWithin)
      (near.filter_mono nhdsWithin_le_nhds)).exists
    have hs : Sbtw ℝ x y (line t) :=
      sbtw_iff_left_ne_and_right_mem_image_Ioi.mpr ⟨hn,t,ht,rfl⟩
    exact hn ((mem_extremePoints.mp hy).2 _ hx.1 _ hq
      (mem_openSegment_of_ne_left_right hs.left_ne hs.right_ne hs.wbtw.mem_segment)).1
  have hf : (Q.extremePoints ℝ).Finite :=
    (finite_univ : (univ : Set (Set (Fin n))).Finite).of_injOn (mapsTo_univ tight _) inj
  refine ⟨hi,hf.toFinset,?_⟩
  rw [hf.coe_toFinset]
  exact (closure_convexHull_extremePoints hc cv).symm.trans
    (hf.isCompact_convexHull ℝ).isClosed.closure_eq

def hullNet (K : Set Spec.Space) (U : Set Plane) (f : Plane → Spec.Space) : Prop :=
  Nonempty (U ≃ₜ Metric.closedBall (0 : Plane) 1) ∧
  ContinuousOn f U ∧ f '' U = frontier K ∧ InjOn f (interior U) ∧
  (∃ S : Set (Set Plane), S.Finite ∧ ⋃₀ S = U ∧ S.PairwiseDisjoint interior ∧
    BijOn (Set.image f) S {F | SupportingFace K F} ∧
    ∀ Q ∈ S, hullPolygon Q ∧ ∃ g : Plane →ᵃⁱ[ℝ] Spec.Space, EqOn f g Q) ∧
  ∃ n : ℕ, ∃ a b : Fin n → Plane, frontier U = ⋃ i, segment ℝ (a i) (b i)

/-- Extend the fold arbitrarily off the disk. The whole-facet partition
supplies both the rigid pieces and their bijection with supporting faces. -/
theorem hull_net {K : Set Spec.Space} {U : Set Plane} {f : U → Spec.Space}
    (hi : (interior K).Nonempty) (h : IsNetOf (frontier K) U f) (whole : WholeFacets K U f) :
    ∃ g : Plane → Spec.Space, hullNet K U g ∧ ∀ x : U, g x = f x := by
  obtain ⟨disk,cont,surf,inj,_,bdry⟩ := h
  obtain ⟨n,Q,emb,poly,disj,cover,iso,faces,all⟩ := whole
  let g := Function.extend (Subtype.val : U → Plane) f (fun _ => 0)
  have eq (x : U) : g x = f x := Subtype.val_injective.extend_apply f _ x
  have res : U.domRestrict g = f := funext eq
  have rigid (i : Fin n) : EqOn g (emb i) (Q i) := by
    intro x hx
    obtain ⟨hu,hg⟩ := iso i ⟨x,hx⟩
    exact (eq ⟨x,hu⟩).trans hg
  have image (i : Fin n) : g '' Q i = emb i '' Q i := image_congr (rigid i)
  refine ⟨g, ⟨disk,?_,?_,?_,?_,bdry⟩,eq⟩
  · rwa [continuousOn_iff_continuous_domRestrict,res]
  · rwa [← Set.range_domRestrict,res]
  · intro x hx y hy e
    have a := interior_subset hx
    have b := interior_subset hy
    have he : f ⟨x,a⟩ = f ⟨y,b⟩ := by rw [← eq,← eq]; exact e
    exact congrArg Subtype.val (inj (show (⟨x,a⟩ : U) ∈ _ from hx)
      (show (⟨y,b⟩ : U) ∈ _ from hy) he)
  · refine ⟨range Q,finite_range Q,(sUnion_range Q).trans cover,?_,⟨?_,?_,?_⟩,?_⟩
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
      exact disj (fun h => ne (congrArg Q h))
    · rintro _ ⟨i,rfl⟩
      change SupportingFace K (g '' Q i)
      rw [image]
      exact Geometry.to_support (faces i) (Geometry.dimension_plane (poly i).2.1 (emb i))
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
      rw [image,image] at e
      exact congrArg Q ((all _ (faces j)).unique e rfl)
    · intro S hS
      obtain ⟨i,he,_⟩ := all S (Geometry.of_support hS hi)
      exact ⟨Q i,mem_range_self i,(image i).trans he⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨polygon_of_halfplanes (poly i),emb i,rigid i⟩

def placement {K : Set Spec.Space} {X : Type} [MetricSpace X]
    (T : SimpleGraph (Faces K)) (p : Faces K → Spec.Space → X) : Prop :=
  (∀ i, ∀ x ∈ i.val, ∀ y ∈ i.val, dist (p i x) (p i y) = dist x y) ∧
  (∀ i j, T.Adj i j → ∀ x ∈ i.val ∩ j.val, p i x = p j x)

def flat {K : Set Spec.Space} (T : SimpleGraph (Faces K)) (p : Faces K → Spec.Space → Plane) : Prop :=
  T.IsTree ∧
  (∀ i j, T.Adj i j → (affineSpan ℝ (i.val ∩ j.val)).finDim = 1) ∧
  placement T p ∧
  (∀ i j, i ≠ j → Disjoint (interior (p i '' i.val)) (interior (p j '' j.val))) ∧
  (∀ i j : Faces K, ∀ x ∈ i.val, ∀ y ∈ j.val, p i x = p j y ↔ x = y ∧
    Relation.EqvGen (fun a b : Faces K => T.Adj a b ∧ x ∈ a.val ∩ b.val) i j) ∧
  ∃ (U : Set Plane) (f : Plane → Spec.Space), hullNet K U f ∧
    U = ⋃ i, p i '' i.val ∧ ∀ i, ∀ x ∈ i.val, f (p i x) = x

def motion {K : Set Spec.Space} (T : SimpleGraph (Faces K)) (p : Faces K → Spec.Space → Plane) : Prop :=
  ∃ f : ℝ → Faces K → Spec.Space → Spec.Space, ∃ e : Plane →ᵃⁱ[ℝ] Spec.Space,
    (∀ i, ContinuousOn (fun z : ℝ × Spec.Space => f z.1 i z.2) (Icc 0 1 ×ˢ i.val)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, placement T (f t)) ∧
    (∀ i, ∀ x ∈ i.val, f 0 i x = x ∧ f 1 i x = e (p i x)) ∧
    ContactsDecrease (P := fun i => i.val) f

theorem flatten {K : Set Spec.Space} (hi : (interior K).Nonempty)
    (D : EdgeUnfolding K) (h : D.Folds) (c : D.NoExtraContacts) : flat D.hinges D.place := by
  obtain ⟨U,f,net,whole,cover,fold⟩ := h
  obtain ⟨g,hg,eq⟩ := hull_net hi net whole
  refine ⟨D.tree,D.original_edges,⟨D.rigid,D.joined⟩,D.nonoverlap,c,U,g,hg,cover,?_⟩
  intro i x hx
  obtain ⟨hu,he⟩ := fold i x hx
  exact (eq ⟨_,hu⟩).trans he

theorem bloom {K : Set Spec.Space} (D : EdgeUnfolding K) (h : D.Blooms) :
    motion D.hinges D.place := by
  obtain ⟨f,e,cont,rigid,joined,ends,contacts⟩ := h
  exact ⟨f,e,cont,fun t ht => ⟨rigid t ht,joined t ht⟩,ends,contacts⟩

/-- A rigid image of horizontal levels has a common unit normal. -/
theorem normal (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    ∃ (v : Spec.Space) (c : ℝ), v ≠ 0 ∧ ∀ x, inner ℝ v (g x) = c + x 2 := by
  let e : Spec.Space := EuclideanSpace.single 2 1
  let L := g.linearIsometryEquiv
  have he : e ≠ 0 := by simp [e]
  refine ⟨L e,inner ℝ (L e) (g 0),fun h => he (L.injective (h.trans (map_zero L).symm)),?_⟩
  intro x
  have hx : L x = g x - g 0 := by simpa [L,vsub_eq_sub] using g.map_vsub x 0
  have h := L.inner_map_map e x
  rw [hx,inner_sub_right] at h
  have hv : inner ℝ e x = x 2 := by simp [e,EuclideanSpace.inner_single_left]
  rw [hv] at h
  linarith

theorem hull_caps (b a : Finset Plane) (h : ℝ) :
    convexHull ℝ (cap b 0 ∪ cap a h) = prism b a h := by
  rw [cap,cap,(Geometry.level_aff _).convex_hull,(Geometry.level_aff _).convex_hull,
    convexHull_convexHull_union_left,convexHull_convexHull_union_right]
  rfl

/-- Every solid in the vertex formulation has finite horizontal footprints
after an isometry, including when either footprint has zero area. -/
theorem vertex_iff {K : Set Spec.Space} :
    OnTwoPlanes K ↔ (interior K).Nonempty ∧
      ∃ (b a : Finset Plane) (h : ℝ) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space),
        0 < h ∧ K = g '' prism b a h := by
  constructor
  · intro hp
    obtain ⟨B,A,l⟩ := Geometry.levels_of_vertices hp
    obtain ⟨v,c,d,hv,hd,hB,hA⟩ := l.orient
    obtain ⟨g,hg⟩ := Geometry.axis v hv c
    let t := (d-c)/‖v‖
    have project (S : Set Spec.Space) (hs : Geometry.finiteHull S) (z : ℝ)
        (hz : ∀ p ∈ S, (g p) 2 = z) : ∃ b : Finset Plane, g '' S = cap b z := by
      obtain ⟨s,hf,rfl⟩ := hs
      let f : Spec.Space → Plane := fun p => !₂[(g p) 0,(g p) 1]
      refine ⟨(hf.image f).toFinset,?_⟩
      rw [Geometry.image_hull,cap,(Geometry.level_aff _).convex_hull,
        (hf.image f).coe_toFinset,image_image]
      apply congrArg (convexHull ℝ)
      apply image_congr
      intro x hx
      exact (Euclid.inverse3 (g x)).symm.trans (by rw [← hz x (subset_convexHull ℝ _ hx)]; rfl)
    obtain ⟨b,eb⟩ := project B l.bottom 0 (fun x hx => by rw [hg,hB x hx,sub_self,zero_div])
    obtain ⟨a,ea⟩ := project A l.top t (fun x hx => by rw [hg,hA x hx])
    refine ⟨l.inside,b,a,t,g.symm,div_pos (sub_pos.mpr hd) (norm_pos_iff.mpr hv),?_⟩
    have eq : g '' K = prism b a t := by
      rw [l.body,Geometry.image_hull,image_union,eb,ea,hull_caps]
    rw [← eq,image_image]
    simp
  · rintro ⟨hi,b,a,h,g,hh,rfl⟩
    obtain ⟨v,c,hv,hg⟩ := normal g
    have fin := (((b.finite_toSet.image (level 0)).union (a.finite_toSet.image (level h))).image g)
    refine ⟨hi,⟨fin.toFinset,by rw [fin.coe_toFinset,prism,Geometry.image_hull]⟩,
      v,c,c+h,hv,lt_add_of_pos_right c hh,?_⟩
    rw [prism,Geometry.image_hull]
    intro x hx
    obtain ⟨p,hp,rfl⟩ := extremePoints_convexHull_subset hx
    rw [hg]
    rcases hp with ⟨y,_,rfl⟩ | ⟨y,_,rfl⟩
    · exact Or.inl (add_zero c)
    · exact Or.inr rfl

theorem on_two_planes {b a : Finset Plane} {h : ℝ} (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (hh : 0 < h) (hi : (interior (convexHull ℝ (cap b 0 ∪ cap a h))).Nonempty) :
    OnTwoPlanes (g '' convexHull ℝ (cap b 0 ∪ cap a h)) := by
  rw [hull_caps] at hi ⊢
  refine vertex_iff.mpr ⟨?_,b,a,h,g,hh,rfl⟩
  change (interior (g.toHomeomorph '' prism b a h)).Nonempty
  rw [← g.toHomeomorph.image_interior]
  exact hi.image _

theorem prismatoids_edge_unfold {b a : Finset Plane} {h : ℝ} {g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space}
    (hh : 0 < h := by assumption)
    (hi : (interior (convexHull ℝ (cap b 0 ∪ cap a h))).Nonempty := by assumption) :
    ∃ U f, hullNet (g '' convexHull ℝ (cap b 0 ∪ cap a h)) U f := by
  have hp := on_two_planes g hh hi
  obtain ⟨_,⟨U,_,net,whole,_⟩,_⟩ := two_planes hp
  obtain ⟨f,hf,_⟩ := hull_net hp.1 net whole
  exact ⟨U,f,hf⟩

theorem prismatoids_bloom {b a : Finset Plane} {h : ℝ} {g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space}
    (hh : 0 < h := by assumption)
    (hi : (interior (convexHull ℝ (cap b 0 ∪ cap a h))).Nonempty := by assumption) :
    ∃ (T : SimpleGraph (Faces (g '' convexHull ℝ (cap b 0 ∪ cap a h)))), ∃ p, flat T p ∧ motion T p := by
  have hp := on_two_planes g hh hi
  obtain ⟨D,f,c,m⟩ := two_planes_bloom hp
  exact ⟨D.hinges,D.place,flatten hp.1 D f c,bloom D m⟩

/-- The polygonal version of the coordinate change is Geometry.frame.
Here is the converse for the specified base and lid. -/
theorem positioned {b a : Finset Plane} {h : ℝ} (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (hb : (interior (convexHull ℝ (b : Set Plane))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Plane))).Nonempty) (hh : 0 < h) :
    IsPrismatoid (g '' prism b a h) (g '' cap b 0) (g '' cap a h) := by
  have polygon (s : Finset Plane) (t : ℝ)
      (hs : (interior (convexHull ℝ (s : Set Plane))).Nonempty) :
      (∃ V : Finset Spec.Space, g '' cap s t = convexHull ℝ (V : Set Spec.Space)) ∧
      (affineSpan ℝ (g '' cap s t)).finDim = 2 := by
    constructor
    · have fin := (s.finite_toSet.image (level t)).image g
      exact ⟨fin.toFinset,by rw [fin.coe_toFinset,cap,(Geometry.level_aff _).convex_hull,
        Geometry.image_hull]⟩
    · rw [Geometry.finDim_eq_two,Geometry.dimension_motion]
      exact (Geometry.dimension_image (Geometry.level_aff t).map (Geometry.level_injective t) _).trans
        ((Geometry.full_rank hs).trans finrank_euclideanSpace_fin)
  obtain ⟨fb,db⟩ := polygon b 0 hb
  obtain ⟨fa,da⟩ := polygon a h ha
  obtain ⟨v,c,hv,hg⟩ := normal g
  refine ⟨?_,fb,fa,db,da,v,c,c+h,hv,lt_add_of_pos_right c hh,?_,?_⟩
  · rw [← image_union,← Geometry.image_hull,hull_caps]
  · rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
    exact (hg _).trans (add_zero c)
  · rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
    exact hg _

open Solid Euclid in
theorem inside {b a : Finset Spec.Plane} {h : ℝ}
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty) (hh : 0 < h) :
    (interior (Spec.prism b a h)).Nonempty := by
  obtain ⟨s,hs,hs'⟩ := points_of_euclidean b hb
  obtain ⟨t,ht,ht'⟩ := points_of_euclidean a ha
  have he := hull_points (convexHull_nonempty_iff.mp (Footprint.of_interior s hs').nonempty)
    (convexHull_nonempty_iff.mp (Footprint.of_interior t ht').nonempty) h
  have hi := (hull_inside hs' ht' hh).image xyz
  rw [xyz.image_interior,he,xyz_aff.convex_hull,image_union,xyz_layer,xyz_layer,hs,ht] at hi
  exact hi

theorem prismatoids_bloom_with_prescribed_base
    {b a : Finset Plane} {h : ℝ} {g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space}
    (hb : (interior (convexHull ℝ (b : Set Plane))).Nonempty := by assumption)
    (ha : (interior (convexHull ℝ (a : Set Plane))).Nonempty := by assumption)
    (hh : 0 < h := by assumption) :
    let B := g '' cap b 0
    let A := g '' cap a h
    let K := g '' convexHull ℝ (cap b 0 ∪ cap a h)
    ∃ (T : SimpleGraph (Faces K)), ∃ p, flat T p ∧ motion T p ∧
      ∃ b a : Faces K, b.val = B ∧ a.val = A ∧
        (∀ i, T.Adj b i ↔ (affineSpan ℝ (B ∩ i.val)).finDim = 1) ∧
        (∃! i, T.Adj i a) ∧
        ∃ i, T.Adj i a ∧ (T.Adj b i ∨ ∃ j, T.Adj b j ∧ T.Adj j i) := by
  rw [hull_caps]
  obtain ⟨D,t,f,c,m⟩ := parallel_planes_bloom (positioned g hb ha hh)
  have hi : (interior (g '' prism b a h)).Nonempty := by
    change (interior (g.toHomeomorph '' prism b a h)).Nonempty
    rw [← g.toHomeomorph.image_interior]
    exact (inside hb ha hh).image _
  exact ⟨D.hinges,D.place,flatten hi D f c,bloom D m,t⟩

theorem prismatoids_admit_same_cutting_at_all_heights
    {b a : Finset Plane} {t : ℝ}
    (ht : 0 < t := by assumption)
    (hi : (interior (convexHull ℝ (cap b 0 ∪ cap a t))).Nonempty := by assumption) :
    let K := fun h => convexHull ℝ (cap b 0 ∪ cap a h)
    ∃ T : SimpleGraph (Faces (K t)), T.IsTree ∧ ∀ h : ℝ, 0 < h →
      ∃ e : Faces (K t) ≃ Faces (K h),
        (∀ i, (e i).val = stretch (h/t) '' i.val) ∧
        ∃ p, flat (T.comap e.symm) p := by
  rw [hull_caps] at hi
  rw [funext (hull_caps b a)]
  obtain ⟨⟨R,works⟩,ins⟩ := Height.horizontal ht hi
  obtain ⟨D,_,_,adj⟩ := works t ht
  refine ⟨D.hinges,D.tree,fun h hh => ?_⟩
  obtain ⟨E,f,c,adj'⟩ := works h hh
  obtain ⟨e,he⟩ := Height.correspondence ht hh ins
  refine ⟨e,he,E.place,?_⟩
  have eq : D.hinges.comap e.symm = E.hinges := by
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    change D.hinges.Adj (e.symm (e i)) (e.symm (e j)) ↔ _
    rw [e.symm_apply_apply,e.symm_apply_apply,adj,adj',he,he,Height.ratio t hh,Height.ratio t hh]
  rw [eq]
  exact flatten (ins h hh) E f c

/-- On a compact convex body, a one-dimensional exposed set is a whole
segment. Its farthest pair of points must be its two endpoints. -/
theorem edge_iff {K E : Set Spec.Space} (hc : IsCompact K) (hv : Convex ℝ K) :
    Spec.Edge K E ↔ IsExposed ℝ K E ∧ (affineSpan ℝ E).finDim = 1 := by
  rw [Geometry.finDim_eq_one]
  constructor
  · rintro ⟨he,p,q,hne,rfl⟩
    exact ⟨he,Geometry.dimension_segment hne⟩
  rintro ⟨he,hd⟩
  have nt : E.Nontrivial := by
    by_contra hn
    rw [Geometry.dimension_small (Set.not_nontrivial_iff.mp hn)] at hd
    contradiction
  have line : Collinear ℝ E := by
    rw [collinear_iff_finrank_le_one,← direction_affineSpan]
    exact le_of_eq hd
  have compact := he.isCompact hc
  obtain ⟨⟨p,q⟩,⟨hp,hq⟩,hm⟩ := (compact.prod compact).exists_isMaxOn
    (nt.nonempty.prod nt.nonempty) (continuous_fst.dist continuous_snd).continuousOn
  have far {x y} (hx : x ∈ E) (hy : y ∈ E) : dist x y ≤ dist p q := hm (a := (x,y)) ⟨hx,hy⟩
  obtain ⟨u,hu,v,hv',hne⟩ := nt
  refine ⟨he,p,q,dist_pos.mp ((dist_pos.mpr hne).trans_le (far hu hv')),
    Subset.antisymm ?_ ((he.convex hv).segment_subset hp hq)⟩
  intro x hx
  have col : Collinear ℝ ({p,x,q} : Set Spec.Space) :=
    Collinear.subset (by
      intro y hy
      simp only [mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl <;> assumption) line
  rcases col.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact h.mem_segment
  · have eq := h.dist_add_dist
    rw [dist_comm q p] at eq
    have e : x = q := dist_eq_zero.mp
      (le_antisymm (add_le_iff_nonpos_left.mp (eq.trans_le (far hx hp))) dist_nonneg)
    rw [e]
    exact right_mem_segment _ _ _
  · have eq := h.dist_add_dist
    rw [dist_comm q p,add_comm] at eq
    have e : p = x := dist_eq_zero.mp
      (le_antisymm (add_le_iff_nonpos_left.mp (eq.trans_le (far hq hx))) dist_nonneg)
    rw [← e]
    exact left_mem_segment _ _ _

/-- Moving the unit-height cuts first to t and then to h gives the same
edges as moving them directly to h. -/
theorem rescale (C : Set (Set Spec.Space)) {t : ℝ} (ht : 0 < t) (h : ℝ) :
    (fun E => Spec.stretch (h / t) '' E) '' ((fun E => Spec.stretch t '' E) '' C) =
    (fun E => Spec.stretch h '' E) '' C := by
  have eq : Spec.stretch (h / t) ∘ Spec.stretch t = Spec.stretch h := by
    funext x
    change !₂[x 0, x 1, h / t * (t * x 2)] = Spec.stretch h x
    rw [← mul_assoc, div_mul_cancel₀ h ht.ne']
    rfl
  rw [Set.image_image]
  apply Set.image_congr
  intro E _
  rw [Set.image_image]
  exact congrArg (fun f : Spec.Space → Spec.Space => f '' E) eq

/-- Expose the path, its leaves, and the fold without the implementation records. -/
theorem prismatoids_admit_caterpillar_cuts_at_all_heights
    {b a : Finset Spec.Plane} {t : ℝ} (ht : 0 < t := by assumption)
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty := by assumption)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty := by assumption) :
    ∃ C : Set (Set Spec.Space), C.Finite ∧ ∀ h : ℝ, 0 < h →
      let B := Spec.cap b 0
      let A := Spec.cap a h
      let K := convexHull ℝ (B ∪ A)
      let D := (fun E => Spec.stretch (h / t) '' E) '' C
      (Disjoint B A ∧ K.extremePoints ℝ = B.extremePoints ℝ ∪ A.extremePoints ℝ ∧
        ∃ n : ℕ, ∃ path : Fin (n+1) → Spec.Space, Function.Injective path ∧
          Set.range path = A.extremePoints ℝ ∧
          ∃ tip : Spec.Space → Spec.Space, (∀ x ∈ B.extremePoints ℝ, tip x ∈ A.extremePoints ℝ) ∧
          D = Set.range (fun i : Fin n => segment ℝ (path i.castSucc) (path i.succ)) ∪
            (fun x => segment ℝ x (tip x)) '' B.extremePoints ℝ) ∧
      (∀ E ∈ D, ¬ E ⊆ B) ∧ (∃! E, (IsExposed ℝ K E ∧ (affineSpan ℝ E).finDim = 1) ∧ E ⊆ A ∧ E ∉ D) ∧
      ∃ (U : Set Spec.Plane) (f : Spec.Plane → Spec.Space), hullNet K U f ∧
        (∀ x ∈ interior U, ∀ y ∈ U, f x = f y → x = y) ∧
        (∀ E ∈ D, IsExposed ℝ K E ∧ (affineSpan ℝ E).finDim = 1) ∧
        f '' frontier U = ⋃₀ D ∧
        ∀ E ∈ D, ∃ p q : Spec.Space, p ≠ q ∧ E = segment ℝ p q ∧
          ∀ z ∈ openSegment ℝ p q, ∃ x ∈ frontier U, ∃ y ∈ frontier U,
            x ≠ y ∧ f x = z ∧ f y = z := by
  simp only [hull_caps]
  obtain ⟨C,hC,works⟩ := caterpillar_unfolding b a hb ha
  refine ⟨(fun E => Spec.stretch t '' E) '' C,hC.image _,fun h hh => ?_⟩
  simp only [rescale C ht h]
  obtain ⟨tree,U,f,net⟩ := works h hh
  have hc : IsCompact (prism b a h) :=
    ((b.finite_toSet.image (level 0)).union (a.finite_toSet.image (level h))).isCompact_convexHull ℝ
  have hv : Convex ℝ (prism b a h) := convex_convexHull ℝ _
  simp_rw [← edge_iff hc hv]
  obtain ⟨g,hg,eq⟩ := hull_net (inside hb ha hh) net.net net.pieces
  refine ⟨⟨tree.separate,tree.vertices,tree.cuts⟩,net.base,net.lid,U,g,hg,?_,net.edges,?_,?_⟩
  · intro x hx y hy he
    let u : U := ⟨x,interior_subset hx⟩
    let v : U := ⟨y,hy⟩
    exact congrArg Subtype.val (net.unique u v hx ((eq u).symm.trans (he.trans (eq v))))
  · have closed : IsClosed U :=
      (isCompact_iff_compactSpace.mpr net.net.1.some.symm.compactSpace).isClosed
    rw [← net.boundary]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      let u : U := ⟨x,closed.frontier_subset hx⟩
      exact ⟨u,hx,(eq u).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,eq x⟩
  · intro E hE
    obtain ⟨p,q,hpq,e,split⟩ := net.split E hE
    refine ⟨p,q,hpq,e,fun z hz => ?_⟩
    obtain ⟨x,y,hne,hx,hy,ex,ey⟩ := split z hz
    exact ⟨x.val,hx,y.val,hy,fun h => hne (Subtype.ext h),(eq x).trans ex,(eq y).trans ey⟩

end Prismatoid.AbstractBridge
