import PrismatoidHeight
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Transfer to the formal abstract

Assemble the edge nets and translate the hinge, blooming, and cut
claims to the statements in the formal abstract.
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

def netRegion {P : Set Spec.Space} (place : Faces P → Spec.Space → Plane) : Set Plane :=
  ⋃ F, place F '' F.val

structure Net (P : Set Spec.Space) where
  place : Faces P → Spec.Space → Plane
  fold : Plane → Spec.Space
  disk : Nonempty (netRegion place ≃ₜ Metric.closedBall (0 : Plane) 1)
  surface : fold '' netRegion place = frontier P
  injective : Set.InjOn fold (interior (netRegion place))
  finite : Finite (Faces P)
  rigid : ∀ F, let Q := place F '' F.val
    hullPolygon Q ∧ (∀ x ∈ F.val, fold (place F x) = x) ∧
      ∃ g : Plane →ᵃⁱ[ℝ] Spec.Space, Set.EqOn fold g Q

def Net.U {P : Set Spec.Space} (N : Net P) : Set Plane :=
  netRegion N.place

/-- If interiors overlap, a supporting functional for either facet is
constant on an open patch of the other copy, hence on the entire copy. -/
theorem Net.disjoint {P : Set Spec.Space} (N : Net P) :
    Pairwise (fun F G =>
      Disjoint (interior (N.place F '' F.val)) (interior (N.place G '' G.val))) := by
  intro F G hne
  by_contra hd
  have overlap : (interior (N.place F '' F.val) ∩ interior (N.place G '' G.val)).Nonempty :=
    Set.not_disjoint_iff_nonempty_inter.mp hd
  have subset (i j : Faces P)
      (h : (interior (N.place i '' i.val) ∩ interior (N.place j '' j.val)).Nonempty) :
      j.val ⊆ i.val := by
    let Qi := N.place i '' i.val
    let Qj := N.place j '' j.val
    let R := interior Qi ∩ interior Qj
    have openR : IsOpen R := isOpen_interior.inter isOpen_interior
    obtain ⟨a,ha⟩ := (N.rigid i).2.2
    obtain ⟨b,hb⟩ := (N.rigid j).2.2
    have ai : a '' Qi = i.val :=
      (image_congr ha.symm).trans (LeftInvOn.image_image (N.rigid i).2.1)
    have bj : b '' Qj = j.val :=
      (image_congr hb.symm).trans (LeftInvOn.image_image (N.rigid j).2.1)
    obtain ⟨x,hx⟩ := h
    have xi : a x ∈ i.val := ai ▸ mem_image_of_mem a (interior_subset hx.1)
    obtain ⟨l,he⟩ := i.property.1 ⟨a x,xi⟩
    have max (y : Spec.Space) (hy : y ∈ i.val) : ∀ z ∈ P, l z ≤ l y :=
      ((Set.ext_iff.mp he y).mp hy).2
    have constOn :
        EqOn (l.toLinearMap.toAffineMap.comp b.toAffineMap)
          (AffineMap.const ℝ Plane (l (a x))) R := by
      intro y hy
      have yi : a y ∈ i.val := ai ▸ mem_image_of_mem a (interior_subset hy.1)
      have e := (hb (interior_subset hy.2)).symm.trans (ha (interior_subset hy.1))
      change l (b y) = l (a x)
      rw [e]
      exact le_antisymm (max _ xi _ (i.property.1.subset yi))
        (max _ yi _ (i.property.1.subset xi))
    have equal := AffineMap.ext_on (openR.affineSpan_eq_top ⟨x,hx⟩) constOn
    intro y hy
    obtain ⟨q,hq,rfl⟩ := bj.symm ▸ hy
    have eql : l (b q) = l (a x) := DFunLike.congr_fun equal q
    rw [he]
    exact ⟨j.property.1.subset (bj ▸ mem_image_of_mem b hq), fun z hz => eql ▸ max _ xi z hz⟩
  exact hne (Subtype.ext ((subset G F (inter_comm _ _ ▸ overlap)).antisymm (subset F G overlap)))

/-- The fold is continuous because it is rigid on each of finitely many
closed polygons. -/
theorem Net.continuous {K : Set Spec.Space} (N : Net K) : ContinuousOn N.fold N.U := by
  let _ := N.finite
  change ContinuousOn N.fold (⋃ F, N.place F '' F.val)
  apply (locallyFinite_of_finite _).continuousOn_iUnion
  · intro F
    obtain ⟨_,q,hq⟩ := (N.rigid F).1
    rw [hq]
    exact q.finite_toSet.isClosed_convexHull ℝ
  · intro F
    obtain ⟨g,hg⟩ := (N.rigid F).2.2
    exact g.continuous.continuousOn.congr hg

/-- Build the net from the fold and the polygons indexed by facet. -/
theorem net_of_placements {K : Set Spec.Space} {U : Set Plane} {f : U → Spec.Space}
    (p : Faces K → Spec.Space → Plane) (net : IsNetOf (frontier K) U f)
    (finite : Finite (Faces K)) (cover : U = netRegion p)
    (inverse : ∀ i, ∀ x ∈ i.val, ∃ hx : p i x ∈ U, f ⟨p i x,hx⟩ = x)
    (pieces : ∀ i, Polygon (p i '' i.val) ∧
      ∃ g : Plane →ᵃⁱ[ℝ] Spec.Space, ∀ x : ↥(p i '' i.val),
        ∃ hx : x.val ∈ U, f ⟨x.val,hx⟩ = g x.val) :
    ∃ N : Net K, N.U = U ∧ N.place = p ∧ ∀ x : U, N.fold x = f x := by
  obtain ⟨disk,_,surf,inj,_,_⟩ := net
  let g := Function.extend (Subtype.val : U → Plane) f (fun _ => 0)
  have eq (x : U) : g x = f x := Subtype.val_injective.extend_apply f _ x
  have res : U.domRestrict g = f := funext eq
  refine ⟨{
    fold := g
    place := p
    disk := cover ▸ disk
    surface := ?_
    injective := ?_
    finite := finite
    rigid := ?_
  },cover.symm,rfl,eq⟩
  · rwa [← cover,← Set.range_domRestrict,res]
  · rw [← cover]
    intro x hx y hy e
    let u : U := ⟨x,interior_subset hx⟩
    let v : U := ⟨y,interior_subset hy⟩
    exact congrArg Subtype.val (inj (show u.val ∈ interior U from hx)
      (show v.val ∈ interior U from hy) ((eq u).symm.trans (e.trans (eq v))))
  · intro i
    refine ⟨polygon_of_halfplanes (pieces i).1,?_,?_⟩
    · intro x hx
      obtain ⟨hu,hf⟩ := inverse i x hx
      exact (eq ⟨p i x,hu⟩).trans hf
    · obtain ⟨a,ha⟩ := (pieces i).2
      refine ⟨a,fun x hx => ?_⟩
      obtain ⟨hu,hf⟩ := ha ⟨x,hx⟩
      exact (eq ⟨x,hu⟩).trans hf

/-- Index the polygons of a cut net by their spatial facets. -/
theorem net_of_whole {K : Set Spec.Space} {U : Set Plane} {f : U → Spec.Space}
    (hi : (interior K).Nonempty) (net : IsNetOf (frontier K) U f)
    (whole : WholeFacets K U f) :
    ∃ N : Net K, N.U = U ∧ ∀ x : U, N.fold x = f x := by
  obtain ⟨n,Q,emb,poly,_,cover,iso,faces,all⟩ := whole
  let facet (i : Fin n) : Faces K :=
    ⟨emb i '' Q i,Geometry.to_support (faces i) (Geometry.dimension_plane (poly i).2.1 (emb i))⟩
  have bijective : Function.Bijective facet := by
    constructor
    · intro i j he
      exact (all _ (faces j)).unique (congrArg Subtype.val he) rfl
    · intro F
      obtain ⟨i,he,_⟩ := all F.val (Geometry.of_support F.property hi)
      exact ⟨i,Subtype.ext he⟩
  let e := Equiv.ofBijective facet bijective
  let p (i : Faces K) := Function.invFunOn (emb (e.symm i)) (Q (e.symm i))
  have image (i : Faces K) : emb (e.symm i) '' Q (e.symm i) = i.val :=
    congrArg Subtype.val (e.apply_symm_apply i)
  have piece (i : Faces K) : p i '' i.val = Q (e.symm i) := by
    rw [← image i]
    exact (emb (e.symm i)).injective.injOn.leftInvOn_invFunOn.image_image
  have union_eq : U = ⋃ i, p i '' i.val := by
    simp only [piece,← cover,e.symm.surjective.iUnion_comp]
  have inverse (i : Faces K) (x : Spec.Space) (hx : x ∈ i.val) :
      ∃ hu : p i x ∈ U, f ⟨p i x,hu⟩ = x := by
    rw [← image i] at hx
    obtain ⟨hu,hf⟩ := iso (e.symm i) ⟨p i x,Function.invFunOn_mem hx⟩
    exact ⟨hu,hf.trans (Function.invFunOn_eq hx)⟩
  have rigid (i : Faces K) : Polygon (p i '' i.val) ∧
      ∃ g : Plane →ᵃⁱ[ℝ] Spec.Space, ∀ x : ↥(p i '' i.val),
        ∃ hu : x.val ∈ U, f ⟨x.val,hu⟩ = g x.val := by
    rw [piece]
    exact ⟨poly _,emb _,iso _⟩
  obtain ⟨N,hu,_,hf⟩ := net_of_placements p net (e.finite_iff.mp inferInstance)
    union_eq inverse rigid
  exact ⟨N,hu,hf⟩

def hasHinges {K : Set Spec.Space} (N : Net K) (T : SimpleGraph (Faces K)) : Prop :=
  T.IsTree ∧
  (∀ i j, T.Adj i j → (affineSpan ℝ (i.val ∩ j.val)).finDim = 1) ∧
  ∀ i j, ∀ x ∈ i.val ∩ j.val, N.place i x = N.place j x ↔
    Relation.EqvGen (fun a b : Faces K => T.Adj a b ∧ x ∈ a.val ∩ b.val) i j

def placement {K : Set Spec.Space} {X : Type} [MetricSpace X]
    (T : SimpleGraph (Faces K)) (p : Faces K → Spec.Space → X) : Prop :=
  (∀ i, ∀ x ∈ i.val, ∀ y ∈ i.val, dist (p i x) (p i y) = dist x y) ∧
  (∀ i j, T.Adj i j → ∀ x ∈ i.val ∩ j.val, p i x = p j x)

def motion {K : Set Spec.Space} (T : SimpleGraph (Faces K)) (p : Faces K → Spec.Space → Plane) : Prop :=
  ∃ f : ℝ → Faces K → Spec.Space → Spec.Space, ∃ e : Plane →ᵃⁱ[ℝ] Spec.Space,
    (∀ i, ContinuousOn (fun z : ℝ × Spec.Space => f z.1 i z.2) (Icc 0 1 ×ˢ i.val)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, placement T (f t)) ∧
    (∀ i, ∀ x ∈ i.val, f 0 i x = x ∧ f 1 i x = e (p i x)) ∧
    ContactsDecrease (P := fun i => i.val) f

theorem edge_net {K : Set Spec.Space} (D : EdgeUnfolding K)
    (h : D.Folds) (c : D.NoExtraContacts) :
    ∃ N : Net K, N.place = D.place ∧ hasHinges N D.hinges := by
  obtain ⟨U,f,net,finite,cover,inverse,pieces⟩ := h
  obtain ⟨N,_,place,_⟩ := net_of_placements D.place net finite cover inverse pieces
  refine ⟨N,place,D.tree,D.original_edges,?_⟩
  intro i j x hx
  rw [place]
  exact (c i j x hx.1 x hx.2).trans (and_iff_right rfl)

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

abbrev edge_unfold_result (b a : Finset Plane) (h : ℝ) : Prop :=
    Nonempty (Net (convexHull ℝ (cap b 0 ∪ cap a h)))

theorem edge_unfold_witness {b a : Finset Plane} {h : ℝ}
    (hh : 0 < h := by assumption)
    (hi : (interior (convexHull ℝ (cap b 0 ∪ cap a h))).Nonempty := by assumption) :
    edge_unfold_result b a h := by
  unfold edge_unfold_result
  have hp := on_two_planes (AffineIsometryEquiv.refl ℝ Spec.Space) hh hi
  simp only [AffineIsometryEquiv.coe_refl,image_id] at hp
  obtain ⟨D,f,c⟩ := two_planes hp
  obtain ⟨N,_,_⟩ := edge_net D f c
  exact ⟨N⟩

abbrev bloom_result (b a : Finset Plane) (h : ℝ) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) : Prop :=
    ∃ N : Net (g '' convexHull ℝ (cap b 0 ∪ cap a h)), ∃ T,
      hasHinges N T ∧ motion T N.place

theorem bloom_witness {b a : Finset Plane} {h : ℝ} {g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space}
    (hh : 0 < h := by assumption)
    (hi : (interior (convexHull ℝ (cap b 0 ∪ cap a h))).Nonempty := by assumption) :
    bloom_result b a h g := by
  unfold bloom_result
  have hp := on_two_planes g hh hi
  obtain ⟨D,f,c,m⟩ := two_planes_bloom hp
  obtain ⟨N,place,hinges⟩ := edge_net D f c
  exact ⟨N,D.hinges,hinges,place ▸ bloom D m⟩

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

abbrev bloom_with_prescribed_base_result (b a : Finset Plane) (h : ℝ) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) : Prop :=
    let B := g '' cap b 0
    let A := g '' cap a h
    let K := g '' convexHull ℝ (cap b 0 ∪ cap a h)
    ∃ N : Net K, ∃ T, hasHinges N T ∧ motion T N.place ∧
      ∃ b a : Faces K, b.val = B ∧ a.val = A ∧
        (∀ i, T.Adj b i ↔ (affineSpan ℝ (B ∩ i.val)).finDim = 1) ∧
        (∃! i, T.Adj i a) ∧
        ∃ i, T.Adj i a ∧ (T.Adj b i ∨ ∃ j, T.Adj b j ∧ T.Adj j i)

theorem bloom_with_prescribed_base_witness
    {b a : Finset Plane} {h : ℝ} {g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space}
    (hb : (interior (convexHull ℝ (b : Set Plane))).Nonempty := by assumption)
    (ha : (interior (convexHull ℝ (a : Set Plane))).Nonempty := by assumption)
    (hh : 0 < h := by assumption) :
    bloom_with_prescribed_base_result b a h g := by
  unfold bloom_with_prescribed_base_result
  rw [hull_caps]
  obtain ⟨D,t,f,c,m⟩ := parallel_planes_bloom (positioned g hb ha hh)
  obtain ⟨N,place,hinges⟩ := edge_net D f c
  exact ⟨N,D.hinges,hinges,place ▸ bloom D m,t⟩

abbrev admit_same_cutting_at_all_heights_result (b a : Finset Plane) (t : ℝ) : Prop :=
    let K := fun h => convexHull ℝ (cap b 0 ∪ cap a h)
    ∃ T : SimpleGraph (Faces (K t)), T.IsTree ∧ ∀ h : ℝ, 0 < h →
      ∃ e : Faces (K t) ≃ Faces (K h),
        (∀ i, (e i).val = stretch (h/t) '' i.val) ∧
        ∃ N : Net (K h), hasHinges N (T.comap e.symm)

theorem admit_same_cutting_at_all_heights_witness
    {b a : Finset Plane} {t : ℝ}
    (ht : 0 < t := by assumption)
    (hi : (interior (convexHull ℝ (cap b 0 ∪ cap a t))).Nonempty := by assumption) :
    admit_same_cutting_at_all_heights_result b a t := by
  unfold admit_same_cutting_at_all_heights_result
  rw [hull_caps] at hi
  rw [funext (hull_caps b a)]
  obtain ⟨⟨_,works⟩,ins⟩ := Height.horizontal ht hi
  obtain ⟨D,_,_,adj⟩ := works t ht
  refine ⟨D.hinges,D.tree,fun h hh => ?_⟩
  obtain ⟨E,f,c,adj'⟩ := works h hh
  obtain ⟨e,he⟩ := Height.correspondence ht hh ins
  refine ⟨e,he,?_⟩
  have eq : D.hinges.comap e.symm = E.hinges := by
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    change D.hinges.Adj (e.symm (e i)) (e.symm (e j)) ↔ _
    rw [e.symm_apply_apply,e.symm_apply_apply,adj,adj',he,he,Height.ratio t hh,Height.ratio t hh]
  rw [eq]
  obtain ⟨N,_,hinges⟩ := edge_net E f c
  exact ⟨N,hinges⟩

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
abbrev admit_caterpillar_cuts_at_all_heights_result (b a : Finset Spec.Plane) (t : ℝ) : Prop :=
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
      ∃ N : Net K,
        let U := N.U
        let f := N.fold
        (∀ x ∈ interior U, ∀ y ∈ U, f x = f y → x = y) ∧
        (∀ E ∈ D, IsExposed ℝ K E ∧ (affineSpan ℝ E).finDim = 1) ∧
        f '' frontier U = ⋃₀ D ∧
        ∀ E ∈ D, ∃ p q : Spec.Space, p ≠ q ∧ E = segment ℝ p q ∧
          ∀ z ∈ openSegment ℝ p q, ∃ x ∈ frontier U, ∃ y ∈ frontier U,
            x ≠ y ∧ f x = z ∧ f y = z

theorem admit_caterpillar_cuts_at_all_heights_witness
    {b a : Finset Spec.Plane} {t : ℝ} (ht : 0 < t := by assumption)
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty := by assumption)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty := by assumption) :
    admit_caterpillar_cuts_at_all_heights_result b a t := by
  unfold admit_caterpillar_cuts_at_all_heights_result
  obtain ⟨C,hC,works⟩ := caterpillar_unfolding b a hb ha
  refine ⟨(fun E => Spec.stretch t '' E) '' C,hC.image _,fun h hh => ?_⟩
  dsimp only
  rw [hull_caps]
  simp only [rescale C ht h]
  obtain ⟨tree,U,f,net⟩ := works h hh
  have hc : IsCompact (prism b a h) :=
    ((b.finite_toSet.image (level 0)).union (a.finite_toSet.image (level h))).isCompact_convexHull ℝ
  have hv : Convex ℝ (prism b a h) := convex_convexHull ℝ _
  simp_rw [← edge_iff hc hv]
  obtain ⟨N,hU,eq⟩ := net_of_whole (inside hb ha hh) net.net net.pieces
  refine ⟨⟨tree.separate,tree.vertices,tree.cuts⟩,net.base,net.lid,N,?_⟩
  rw [hU]
  refine ⟨?_,net.edges,?_,?_⟩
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

/-- Copy a bridge witness into the record expected by the abstract. -/
macro "prismatoid_edge_net%" n:term : term => `({
  fold := ($n).fold
  place := ($n).place
  disk := ($n).disk
  surface := ($n).surface
  injective := ($n).injective
  finite := ($n).finite
  rigid := ($n).rigid
})

/-- Transfer the checked witnesses to the public theorem statements. -/
theorem prismatoids_edge_unfold {b a : Finset Plane} {h : ℝ}
    {Goal : Prop}
    (transfer : edge_unfold_result b a h → Goal := by
      rintro ⟨N⟩
      exact ⟨prismatoid_edge_net% N, trivial⟩)
    (hh : 0 < h := by assumption)
    (hi : (interior (convexHull ℝ (cap b 0 ∪ cap a h))).Nonempty := by assumption) : Goal :=
  transfer (edge_unfold_witness hh hi)

theorem prismatoids_bloom {b a : Finset Plane} {h : ℝ} {g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space}
    {Goal : Prop}
    (transfer : bloom_result b a h g → Goal := by
      rintro ⟨N,T,hinges,motion⟩
      exact ⟨prismatoid_edge_net% N,T,hinges,motion⟩)
    (hh : 0 < h := by assumption)
    (hi : (interior (convexHull ℝ (cap b 0 ∪ cap a h))).Nonempty := by assumption) : Goal :=
  transfer (bloom_witness hh hi)

theorem prismatoids_bloom_with_prescribed_base {b a : Finset Plane} {h : ℝ} {g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space}
    {Goal : Prop}
    (transfer : bloom_with_prescribed_base_result b a h g → Goal := by
      rintro ⟨N,T,hinges,motion,petals⟩
      exact ⟨prismatoid_edge_net% N,T,hinges,motion,petals⟩)
    (hb : (interior (convexHull ℝ (b : Set Plane))).Nonempty := by assumption)
    (ha : (interior (convexHull ℝ (a : Set Plane))).Nonempty := by assumption)
    (hh : 0 < h := by assumption) : Goal :=
  transfer (bloom_with_prescribed_base_witness hb ha hh)

theorem prismatoids_admit_same_cutting_at_all_heights {b a : Finset Plane} {t : ℝ}
    {Goal : Prop}
    (transfer : admit_same_cutting_at_all_heights_result b a t → Goal := by
      rintro ⟨T,tree,all⟩
      refine ⟨T,tree,fun h hh => ?_⟩
      obtain ⟨e,stretchFacet,N,hinges⟩ := all h hh
      exact ⟨e,stretchFacet,prismatoid_edge_net% N,hinges⟩)
    (ht : 0 < t := by assumption)
    (hi : (interior (convexHull ℝ (cap b 0 ∪ cap a t))).Nonempty := by assumption) : Goal :=
  transfer (admit_same_cutting_at_all_heights_witness ht hi)

theorem prismatoids_admit_caterpillar_cuts_at_all_heights {b a : Finset Spec.Plane} {t : ℝ}
    {Goal : Prop}
    (transfer : admit_caterpillar_cuts_at_all_heights_result b a t → Goal := by
      rintro ⟨C,finite,all⟩
      refine ⟨C,finite,fun h hh => ?_⟩
      obtain ⟨caterpillar,base,lid,N,cuts⟩ := all h hh
      exact ⟨caterpillar,base,lid,prismatoid_edge_net% N,cuts⟩)
    (ht : 0 < t := by assumption)
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty := by assumption)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty := by assumption) : Goal :=
  transfer (admit_caterpillar_cuts_at_all_heights_witness ht hb ha)

end Prismatoid.AbstractBridge
