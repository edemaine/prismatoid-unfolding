import PrismatoidBloomAbstract

/-!
# A fixed hinge tree for all positive heights

Compare facets by returning them to height one. A polygonal base gives
a common indexing of the faces, even without a lid. For two segments,
the base of the pyramid is instead a triangle through three fixed vertices.
-/

noncomputable section

namespace Prismatoid.Height

open Set Solid Euclid Events

variable {B A : Set Point} {h t : ℝ}

def Uniform (K : ℝ → Set Spec.Space) : Prop :=
  ∃ R : Set Spec.Space → Set Spec.Space → Prop, ∀ h : ℝ, 0 < h →
    ∃ D : Spec.EdgeUnfolding (K h), D.Folds ∧ D.NoExtraContacts ∧
      ∀ i j, D.hinges.Adj i j ↔
        R (Spec.stretch h⁻¹ '' i.val) (Spec.stretch h⁻¹ '' j.val)

theorem scale_aff (h : ℝ) : Aff (Spec.stretch h) :=
  xyz_aff.comp ((stretch_aff h).comp space_aff)

theorem cancel (hh : 0 < h) (S : Set Spec.Space) :
    Spec.stretch h⁻¹ '' (Spec.stretch h '' S) = S := by
  rw [image_image]
  have e : (fun p => Spec.stretch h⁻¹ (Spec.stretch h p)) = id := by
    funext p
    change !₂[p 0,p 1,h⁻¹ * (h * p 2)] = p
    rw [inv_mul_cancel_left₀ hh.ne']
    exact inverse3 p
  rw [e,image_id]

def dilation (hh : 0 < h) : Space ≃ₜ Space :=
  let e := Equiv.ofBijective _ (stretch_bijective hh)
  ⟨e,(stretch_aff h).continuous_space,
    ((stretch_aff h).inverse e.left_inv e.right_inv).continuous_space⟩

theorem solid (hi : (interior (hull B A t)).Nonempty) (ht : 0 < t) (hh : 0 < h) :
    (interior (hull B A h)).Nonempty := by
  have e (z : ℝ) (hz : 0 < z) : (interior (hull B A z)).Nonempty ↔
      (interior (hull B A 1)).Nonempty := by
    rw [← stretch_hull B A z]
    change (interior (dilation hz '' _)).Nonempty ↔ _
    rw [← Homeomorph.image_interior,image_nonempty]
  exact (e h hh).mpr ((e t ht).mp hi)

/-- Reverse the order of the two layers by reflection in their midplane. -/
def mirror (h : ℝ) : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space := by
  let f := xyz ∘ Bloom.flipHeight h ∘ xyz.symm
  have hf : Function.Involutive f := by
    intro p
    simp [f,Bloom.flipHeight_involutive]
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro p q
    obtain ⟨p,rfl⟩ := xyz.surjective p
    obtain ⟨q,rfl⟩ := xyz.surjective q
    simp only [f,Function.comp_apply,Homeomorph.symm_apply_apply,dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [xyz_sub,xyz_sub,xyz_sq,xyz_sq,Bloom.flipHeight_rigid]
  let a := hi.affineIsometryOfStrictConvexSpace
  exact ⟨AffineEquiv.ofBijective (φ := a.toAffineMap) hf.bijective,a.norm_map⟩

theorem mirrored (hb : CapSet B) (ha : CapSet A) (h : ℝ) :
    Layout.restore (mirror h) '' hull A B h = xyz '' hull B A h := by
  have e (S : Set Point) (z : ℝ) :
      mirror h '' (xyz '' layer S z) = xyz '' layer S (h-z) := by
    rw [layer,layer,image_image,image_image,image_image]
    rfl
  rw [Layout.restore_image,hull_eq ha.convex hb.convex ha.nonempty hb.nonempty,
    hull_eq hb.convex ha.convex hb.nonempty ha.nonempty,xyz_aff.convex_hull,
    xyz_aff.convex_hull,image_union,image_union,Geometry.image_hull,image_union,
    e,e,sub_zero,sub_self,union_comm]

/-- The parent relation in either layout is independent of height. -/
theorem layouts (hb : Footprint B) (ha : CapSet A) :
    ∃ (valid : FaceId → Prop) (V : FaceId → Set Space) (R : FaceId → FaceId → Prop),
      ∀ h : ℝ, 0 < h → (interior (hull B A h)).Nonempty →
        ∃ F : FaceId → Space → Point, Layout (hull B A h) valid
          (fun i => stretch h '' V i) R .base F := by
  by_cases hf : Full A
  · have ha' : Footprint A := ⟨ha,hf⟩
    obtain ⟨valid,V,R,tree,H⟩ := uniform_petal hb ha'
    refine ⟨valid,V,R,fun h hh hi => ?_⟩
    obtain ⟨F,hn⟩ := H h hh
    exact ⟨F,(hn.realizes tree hb ha' hh).layout (hull_compact hb.compact ha.compact h)
      (hull_convex hb.convex ha.convex h) hi⟩
  exact open_layout hb ha hf

theorem polygon (hb : Footprint B) (ha : CapSet A)
    (hi : ∀ h : ℝ, 0 < h → (interior (hull B A h)).Nonempty)
    (g : ℝ → Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (hg : ∀ h : ℝ, ∀ p, Layout.restore (g h) (stretch h p) =
      Spec.stretch h (Layout.restore (g 1) p)) :
    Uniform (fun h => Layout.restore (g h) '' hull B A h) := by
  obtain ⟨valid,V,R,H⟩ := layouts hb ha
  let S (i : Subtype valid) := Layout.restore (g 1) '' V i.val
  refine ⟨fun X Y => ∃ i j : Subtype valid, X = S i ∧ Y = S j ∧
    (R i.val j.val ∨ R j.val i.val),fun h hh => ?_⟩
  obtain ⟨F,M⟩ := H h hh (hi h hh)
  let e := (M.index (g h)).symm
  have face (i : Subtype valid) : (e i).val = Spec.stretch h '' S i := by
    unfold S
    rw [M.index_inv,image_image,image_image]
    exact image_congr (fun p _ => hg h p)
  have inj : Function.Injective S := by
    intro i j he
    exact e.injective (Subtype.ext (by rw [face,face,he]))
  refine ⟨M.graphNet (g h),M.folds _,M.exact_contacts _,?_⟩
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [M.joined_vertices,face,face,cancel hh,cancel hh]
  constructor
  · exact fun r => ⟨i,j,rfl,rfl,r⟩
  rintro ⟨k,l,hk,hl,r⟩
  rwa [inj hk,inj hl]

def Star (K B : Set Spec.Space) : Prop :=
  ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts ∧
    ∀ i j, D.hinges.Adj i j ↔ i.val ≠ j.val ∧ (i.val = B ∨ j.val = B)

theorem star_layout {K : Set Space} {valid : FaceId → Prop} {V : FaceId → Set Space}
    {R : FaceId → FaceId → Prop} {F : FaceId → Space → Point}
    (M : Layout K valid V R .base F) (root : ∀ ⦃i j⦄, R i j → i = .base)
    (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    Star (Layout.restore g '' K) (Layout.restore g '' V .base) := by
  let b : Subtype valid := ⟨.base,M.tree.root_valid⟩
  let e := (M.index g).symm
  have rule (i j : Subtype valid) : R i.val j.val ↔ i = b ∧ j ≠ b := by
    constructor
    · exact fun r => ⟨Subtype.ext (root r),fun eq => M.tree.root_free i.val (eq ▸ r : R i.val b.val)⟩
    rintro ⟨rfl,hj⟩
    obtain ⟨k,hk,_⟩ := M.tree.unique_parent j.property (fun h => hj (Subtype.ext h))
    rw [root hk] at hk
    exact hk
  have eq (i j : Subtype valid) : (e i).val = (e j).val ↔ i = j :=
    ⟨fun h => e.injective (Subtype.ext h),fun h => by rw [h]⟩
  refine ⟨M.graphNet g,M.folds g,M.exact_contacts g,?_⟩
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  change _ ↔ (e i).val ≠ (e j).val ∧ ((e i).val = (e b).val ∨ (e j).val = (e b).val)
  rw [M.joined_vertices,rule,rule]
  simp only [ne_eq,eq]
  grind

theorem pyramid {K T : Set Spec.Space} {s : Spec.Space}
    (hp : Geometry.Layers K T {s}) : Star K T := by
  obtain ⟨g,b,p,h,hb,hh,hi,ek,eb⟩ := Bloom.pyramid_position hp
  have ha : CapSet ({p} : Set Point) := ⟨⟨{p},by simp⟩,⟨p,rfl⟩⟩
  obtain ⟨m,c,eB,eA,hs,⟨w⟩⟩ := hb.flat_chart ha (Bloom.apex_is_thin p)
  have no := Bloom.no_upper_edges c (show c.A = {m.f p} by rw [← eA,image_singleton])
  have hi' : (interior (hull c.B c.A h)).Nonempty := by
    rw [← eB,← eA,← m.hull_image]
    change (interior (m.spatial '' _)).Nonempty
    rw [← Homeomorph.image_interior]
    exact hi.image _
  have M : Layout (hull c.B c.A h) (Plan.sideLabel c) (c.source h) w.sideParent
      .base (w.placeMap h) :=
    ⟨hull_compact c.base.compact (Polygon.compact _ _) h,
      hull_convex c.base.convex (Polygon.convex _ _) h,hi',w.side_tree,
      c.side_catalog hs hh,c.side_boundary hs hh hi',w.side_embedded hh⟩
  have root : ∀ ⦃i j⦄, w.sideParent i j → i = .base := by
    rintro i j ⟨⟨S,he⟩,hn⟩
    change w.Retain j i S at he
    cases he with
    | bottom => rfl
    | start u y hy => exact (by simpa only [no,Finset.notMem_empty] using
        (u.upper_triangle hy).1 : False).elim
    | next u x y hf => exact (by simpa only [no,Finset.notMem_empty] using
        (u.upper_triangle hf.next).1 : False).elim
    | cap => exact (hn rfl).elim
  have result := star_layout (m.layout_pull M) root g
  change Star _ (Layout.restore g '' (m.over ⁻¹' layer c.B 0)) at result
  rw [← eB,← eA,m.hull_preimage,m.layer_preimage] at result
  rwa [ek,eb]

/-- Three fixed vertices give the base of a pyramid at every nonzero height. -/
theorem tetra_base (hb : CapSet B) (ha : CapSet A) (fb : ¬Full B) (fa : ¬Full A) :
    ∃ T : Set Spec.Space, ∀ h : ℝ, ∀ K : Set Spec.Space, K = xyz '' hull B A h →
      (interior K).Nonempty → ∃ z, Geometry.Layers K (Spec.stretch h '' T) {z} := by
  obtain ⟨p,q,eb⟩ := hb.flat fb
  obtain ⟨r,s,ea⟩ := ha.flat fa
  let u := xyz (lift 0 p)
  let v := xyz (lift 0 q)
  let w := xyz (lift 1 r)
  let z := xyz (lift 1 s)
  let T := ({u,v,w} : Set Spec.Space)
  have unit : xyz '' hull B A 1 = convexHull ℝ (T ∪ {z}) := by
    rw [hull_eq hb.convex ha.convex hb.nonempty ha.nonempty,eb,ea,layer,layer,
      (lift_aff _).segment,(lift_aff _).segment,xyz_aff.convex_hull,image_union,
      xyz_segment,xyz_segment,← convexHull_pair,← convexHull_pair,
      convexHull_convexHull_union_left,convexHull_convexHull_union_right]
    change convexHull ℝ (({u,v} : Set Spec.Space) ∪ {w,z}) = _
    congr 1
    ext; simp [T]; tauto
  refine ⟨convexHull ℝ T,?_⟩
  rintro h _ rfl ins
  have body : xyz '' hull B A h = convexHull ℝ
      (({Spec.stretch h u,Spec.stretch h v,Spec.stretch h w} : Set Spec.Space) ∪
        {Spec.stretch h z}) := by
    have e : xyz '' hull B A h = Spec.stretch h '' (xyz '' hull B A 1) := by
      rw [← stretch_hull B A h,image_image,image_image]
      rfl
    rw [e,unit,(scale_aff h).convex_hull,image_union]
    simp [T]
  have base : Spec.stretch h '' convexHull ℝ T =
      convexHull ℝ ({Spec.stretch h u,Spec.stretch h v,Spec.stretch h w} : Set Spec.Space) := by
    rw [(scale_aff h).convex_hull]
    simp [T]
  rw [base]
  exact ⟨_,Geometry.tetra_layers ins body⟩

/-- With two segments, keep the same three vertices for the triangular
base and the same fourth vertex for the apex at every height. -/
theorem family (hb : CapSet B) (ha : CapSet A)
    (hi : ∀ h : ℝ, 0 < h → (interior (hull B A h)).Nonempty) :
    Uniform (fun h => xyz '' hull B A h) := by
  by_cases fb : Full B
  · exact polygon ⟨hb,fb⟩ ha hi (fun _ => AffineIsometryEquiv.refl ℝ Spec.Space)
      (fun _ _ => rfl)
  by_cases fa : Full A
  · have hi' (h : ℝ) (hh : 0 < h) : (interior (hull A B h)).Nonempty := by
      have e := (hi h hh).image xyz
      rwa [xyz.image_interior,← mirrored hb ha,← Homeomorph.image_interior,image_nonempty] at e
    have eq : (fun h => xyz '' hull B A h) =
        (fun h => Layout.restore (mirror h) '' hull A B h) :=
      funext fun h => (mirrored hb ha h).symm
    rw [eq]
    apply polygon ⟨ha,fa⟩ hb hi'
    intro h p
    change xyz (Bloom.flipHeight h (stretch h p)) =
      xyz (stretch h (Bloom.flipHeight 1 p))
    simp [Bloom.flipHeight,stretch,mul_sub]
  obtain ⟨T,hT⟩ := tetra_base hb ha fb fa
  refine ⟨fun X Y => X ≠ Y ∧ (X = T ∨ Y = T),fun h hh => ?_⟩
  have ins := (hi h hh).image xyz
  rw [xyz.image_interior] at ins
  obtain ⟨_,layers⟩ := hT h _ rfl ins
  have star := pyramid layers
  obtain ⟨D,f,c,adj⟩ := star
  have inj : Function.Injective (Spec.stretch h⁻¹) :=
    fun x y e => xyz.symm.injective ((stretch_bijective (inv_pos.mpr hh)).1
      (congrArg xyz.symm e))
  refine ⟨D,f,c,fun i j => ?_⟩
  have eq (S : Set Spec.Space) : Spec.stretch h⁻¹ '' S = T ↔
      S = Spec.stretch h '' T :=
    by rw [← image_eq_image inj (s := S) (t := Spec.stretch h '' T),cancel hh]
  simp only [adj,ne_eq,image_eq_image inj,eq]

variable {b a : Finset Spec.Plane}

theorem planar_data (hi : (interior (Spec.prism b a t)).Nonempty) :
    ∃ B A : Set Point, CapSet B ∧ CapSet A ∧
      xy '' B = convexHull ℝ (b : Set Spec.Plane) ∧
      xy '' A = convexHull ℝ (a : Set Spec.Plane) ∧
      Spec.prism b a = (fun h => xyz '' hull B A h) := by
  have flat (c : Finset Spec.Plane) (z : ℝ) :
      ¬(interior (convexHull ℝ (Spec.level z '' (c : Set Spec.Plane)))).Nonempty := by
    intro e
    apply Geometry.one_level_impossible e (v := EuclideanSpace.single 2 1) (by simp) (c := z)
    apply Geometry.keep_level
    rintro _ ⟨x,_,rfl⟩
    simp [EuclideanSpace.inner_single_left,Spec.level]
  have nb : (b : Set Spec.Plane).Nonempty := by
    by_contra hn
    rw [Spec.prism,not_nonempty_iff_eq_empty.mp hn,image_empty,empty_union] at hi
    exact flat a t hi
  have na : (a : Set Spec.Plane).Nonempty := by
    by_contra hn
    rw [Spec.prism,not_nonempty_iff_eq_empty.mp hn,image_empty,union_empty] at hi
    exact flat b 0 hi
  let X := xy.symm '' (b : Set Spec.Plane)
  let Y := xy.symm '' (a : Set Spec.Plane)
  have cap (c : Finset Spec.Plane) (hc : (c : Set Spec.Plane).Nonempty) :
      CapSet (convexHull ℝ (xy.symm '' (c : Set Spec.Plane))) :=
    ⟨⟨(c.finite_toSet.image xy.symm).toFinset,by rw [Finite.coe_toFinset]⟩,
      convexHull_nonempty_iff.mpr (hc.image _)⟩
  have e : Spec.prism b a = (fun h => xyz '' hull (convexHull ℝ X) (convexHull ℝ Y) h) := by
    funext h
    rw [hull_points (nb.image xy.symm) (na.image xy.symm),xyz_aff.convex_hull,
      image_union,xyz_layer,xyz_layer]
    simp [Spec.prism,image_image]
  refine ⟨_,_,cap b nb,cap a na,?_,?_,e⟩ <;> rw [xy_aff.convex_hull] <;> simp [image_image]

theorem horizontal (ht : 0 < t) (hi : (interior (Spec.prism b a t)).Nonempty) :
    Uniform (Spec.prism b a) ∧ ∀ h : ℝ, 0 < h → (interior (Spec.prism b a h)).Nonempty := by
  obtain ⟨B,A,hb,ha,_,_,e⟩ := planar_data hi
  rw [e] at hi ⊢
  rw [← xyz.image_interior,image_nonempty] at hi
  refine ⟨family hb ha (fun _ hh => solid hi ht hh),fun h hh => ?_⟩
  rw [← xyz.image_interior]
  exact (solid hi ht hh).image _

theorem scale_prism (ht : 0 < t) (h : ℝ) :
    Spec.stretch (h/t) '' Spec.prism b a t = Spec.prism b a h := by
  have e (z : ℝ) (S : Set Spec.Plane) :
      Spec.stretch (h/t) '' (Spec.level z '' S) = Spec.level (h/t*z) '' S := by
    rw [image_image]
    rfl
  rw [Spec.prism,Spec.prism,(scale_aff _).convex_hull,image_union,e,e,mul_zero,
    div_mul_cancel₀ h ht.ne']

theorem scale_face (hh : 0 < h) {K S : Set Spec.Space} (hi : (interior K).Nonempty)
    (hs : Spec.SupportingFace K S) :
    Spec.SupportingFace (Spec.stretch h '' K) (Spec.stretch h '' S) := by
  apply Geometry.to_support
  · have hf := Geometry.of_support hs hi
    obtain ⟨K,rfl⟩ : ∃ U, xyz '' U = K := ⟨_,xyz.image_preimage K⟩
    obtain ⟨S,rfl⟩ : ∃ U, xyz '' U = S := ⟨_,xyz.image_preimage S⟩
    have e (U : Set Space) : Spec.stretch h '' (xyz '' U) = xyz '' (stretch h '' U) := by
      rw [image_image,image_image]
      rfl
    obtain ⟨inj,sur⟩ := stretch_bijective hh
    rw [e,e,Euclid.facet_iff,← facet_preimage (stretch_aff h) inj sur,
      preimage_image_eq _ inj,preimage_image_eq _ inj]
    exact Euclid.facet_iff.mp hf
  · have inj : Function.Injective (Spec.stretch h) :=
      fun _ _ e => xyz.symm.injective ((stretch_bijective hh).1 (congrArg xyz.symm e))
    exact (Geometry.dimension_image (scale_aff h).map inj S).trans
      (by rw [← direction_affineSpan]; exact Geometry.finDim_eq_two.mp hs.2)

theorem ratio (t : ℝ) (hh : 0 < h) (S : Set Spec.Space) :
    Spec.stretch h⁻¹ '' (Spec.stretch (h/t) '' S) = Spec.stretch t⁻¹ '' S := by
  rw [image_image]
  apply image_congr
  intro p _
  change !₂[p 0,p 1,h⁻¹ * (h/t * p 2)] = Spec.stretch t⁻¹ p
  rw [div_eq_mul_inv,mul_assoc,inv_mul_cancel_left₀ hh.ne']
  rfl

theorem undo (ht : 0 < t) (hh : 0 < h) (S : Set Spec.Space) :
    Spec.stretch (t/h) '' (Spec.stretch (h/t) '' S) = S := by
  rw [← inv_div]
  exact cancel (div_pos hh ht) S

/-- A bijection of the actual supporting sections, including the tilted
triangular faces used when both horizontal sections are segments. -/
theorem correspondence (ht : 0 < t) (hh : 0 < h)
    (hi : ∀ z : ℝ, 0 < z → (interior (Spec.prism b a z)).Nonempty) :
    ∃ e : Spec.Faces (Spec.prism b a t) ≃ Spec.Faces (Spec.prism b a h),
      ∀ i, (e i).val = Spec.stretch (h/t) '' i.val := by
  have send {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (i : Spec.Faces (Spec.prism b a u)) :
      Spec.SupportingFace (Spec.prism b a v) (Spec.stretch (v/u) '' i.val) := by
    have f := scale_face (div_pos hv hu) (hi u hu) i.property
    rwa [scale_prism hu] at f
  exact ⟨⟨fun i => ⟨_,send ht hh i⟩,fun i => ⟨_,send hh ht i⟩,
    fun i => Subtype.ext (undo ht hh i.val),fun i => Subtype.ext (undo hh ht i.val)⟩,
    fun _ => rfl⟩

end Prismatoid.Height
