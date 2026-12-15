import PrismatoidHeight

/-!
# Transfer to the formal abstract

Expose the hinge graph and maps as ordinary witnesses. For the all-height
theorem, identify exposed polygonal pieces with supporting sections so that
both statements use exactly the same notion of face.
-/

noncomputable section

namespace Prismatoid.AbstractBridge

open Spec Set

def flat {K : Set Spec.Space} (T : SimpleGraph (Faces K)) (p : Faces K → Spec.Space → Plane) : Prop :=
  T.IsTree ∧
  (∀ i j, T.Adj i j → (affineSpan ℝ (i.val ∩ j.val)).finDim = 1) ∧
  (∀ i, ∀ x ∈ i.val, ∀ y ∈ i.val, dist (p i x) (p i y) = dist x y) ∧
  (∀ i j, T.Adj i j → ∀ x ∈ i.val ∩ j.val, p i x = p j x) ∧
  (∀ i j, i ≠ j → Disjoint (interior (p i '' i.val)) (interior (p j '' j.val))) ∧
  (∀ i j : Faces K, ∀ x ∈ i.val, ∀ y ∈ j.val, p i x = p j y ↔ x = y ∧
    Relation.EqvGen (fun a b : Faces K => T.Adj a b ∧ x ∈ a.val ∩ b.val) i j) ∧
  ∃ (U : Set Plane) (f : U → Spec.Space), IsNetOf (frontier K) U f ∧
    U = ⋃ i, p i '' i.val ∧ ∀ i, ∀ x ∈ i.val, ∃ hx : p i x ∈ U, f ⟨p i x,hx⟩ = x

def motion {K : Set Spec.Space} (T : SimpleGraph (Faces K)) (p : Faces K → Spec.Space → Plane) : Prop :=
  ∃ f : ℝ → Faces K → Spec.Space → Spec.Space, ∃ e : Plane →ᵃⁱ[ℝ] Spec.Space,
    (∀ i, ContinuousOn (fun z : ℝ × Spec.Space => f z.1 i z.2) (Icc 0 1 ×ˢ i.val)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ i.val, ∀ y ∈ i.val,
      dist (f t i x) (f t i y) = dist x y) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, T.Adj i j → ∀ x ∈ i.val ∩ j.val, f t i x = f t j x) ∧
    (∀ i, ∀ x ∈ i.val, f 0 i x = x ∧ f 1 i x = e (p i x)) ∧
    ContactsDecrease (P := fun i => i.val) f

theorem flatten {K : Set Spec.Space} (D : EdgeUnfolding K) (h : D.Folds) (c : D.NoExtraContacts) :
    flat D.hinges D.place :=
  ⟨D.tree, D.original_edges, D.rigid, D.joined, D.nonoverlap, c, h⟩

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

theorem general {b a : Finset Plane} {h : ℝ} {g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space}
    (hh : 0 < h := by assumption)
    (hi : (interior (convexHull ℝ (cap b 0 ∪ cap a h))).Nonempty := by assumption) :
    ∃ (T : SimpleGraph (Faces (g '' convexHull ℝ (cap b 0 ∪ cap a h)))), ∃ p, flat T p ∧ motion T p := by
  rw [hull_caps] at hi ⊢
  have hp : OnTwoPlanes (g '' prism b a h) := by
    refine vertex_iff.mpr ⟨?_,b,a,h,g,hh,rfl⟩
    change (interior (g.toHomeomorph '' prism b a h)).Nonempty
    rw [← g.toHomeomorph.image_interior]
    exact hi.image _
  obtain ⟨D,f,c,m⟩ := two_planes_bloom hp
  exact ⟨D.hinges,D.place,flatten D f c,m⟩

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

theorem prescribed {b a : Finset Plane} {h : ℝ} {g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space}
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
  exact ⟨D.hinges,D.place,flatten D f c,m,t⟩

def facetPieces (K : Set Spec.Space) (U : Set Spec.Plane) (f : U → Spec.Space) : Prop :=
    ∃ n : ℕ, ∃ P : Fin n → Set Spec.Plane, ∃ G : Fin n → Spec.Plane →ᵃⁱ[ℝ] Spec.Space,
      (∀ i, Spec.Polygon (P i)) ∧
      Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
      (⋃ i, P i) = U ∧
      (∀ i (x : P i), ∃ hx : x.val ∈ U, f ⟨x.val,hx⟩ = G i x.val) ∧
      (∀ i, SupportingFace K (G i '' P i)) ∧
      (∀ S, SupportingFace K S → ∃! i, G i '' P i = S)

theorem pieces {K : Set Spec.Space} {U : Set Spec.Plane} {f : U → Spec.Space}
    (hi : (interior K).Nonempty) (hp : WholeFacets K U f) : facetPieces K U f := by
  obtain ⟨n,P,G,hp,hd,hu,hf,hs,ha⟩ := hp
  exact ⟨n,P,G,hp,hd,hu,hf,fun i => Geometry.to_support (hs i)
    (Geometry.dimension_plane (hp i).2.1 (G i)),fun S h => ha S (Geometry.of_support h hi)⟩

theorem all_heights {b a : Finset Plane} {t : ℝ}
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
  exact flatten E f c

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
theorem caterpillar_all_heights {b a : Finset Spec.Plane} {t : ℝ} (ht : 0 < t := by assumption)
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
      ∃ (U : Set Spec.Plane) (f : U → Spec.Space), IsNetOf (frontier K) U f ∧
        (∀ x y : U, x.val ∈ interior U → f x = f y → x = y) ∧ facetPieces K U f ∧
        (∀ E ∈ D, Spec.Edge K E) ∧ f '' {x : U | x.val ∈ frontier U} = ⋃₀ D ∧
        (∀ E ∈ D, ∃ p q : Spec.Space, p ≠ q ∧ E = segment ℝ p q ∧
          ∀ z ∈ openSegment ℝ p q, ∃ x y : U, x ≠ y ∧ x.val ∈ frontier U ∧
            y.val ∈ frontier U ∧ f x = z ∧ f y = z) ∧
        (∀ E ∈ D, ¬ E ⊆ B) ∧ (∃! E, Spec.Edge K E ∧ E ⊆ A ∧ E ∉ D) := by
  simp only [hull_caps]
  obtain ⟨C,hC,works⟩ := caterpillar_unfolding b a hb ha
  refine ⟨(fun E => Spec.stretch t '' E) '' C,hC.image _,fun h hh => ?_⟩
  simp only [rescale C ht h]
  obtain ⟨tree,U,f,net⟩ := works h hh
  exact ⟨⟨tree.separate,tree.vertices,tree.cuts⟩, U, f, net.net, net.unique,
    pieces (inside hb ha hh) net.pieces,
    net.edges,net.boundary,net.split,net.base,net.lid⟩

end Prismatoid.AbstractBridge
