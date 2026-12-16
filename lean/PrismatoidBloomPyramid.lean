import PrismatoidBloomStar
import PrismatoidBloomTransport
import PrismatoidTwoPlanes

/-!
The native-face sweep gives a complete continuous edge unfolding
of pyramids. We identify the actual supporting faces with the
native sides and use the checked disk construction for the endpoint.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Euclid Petals Sectors ArcTest Coordinates Events

theorem apex_is_thin (a : Point) : ¬Full ({a} : Set Point) := by
  intro h
  obtain ⟨p,hp,q,hq,hne⟩ := h 0
  rw [mem_singleton_iff.mp hp,mem_singleton_iff.mp hq] at hne
  exact (lt_irrefl _ hne)

theorem no_upper_edges (c : Chart) {a : Point} (ha : c.A = {a}) :
    c.s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he : exposed c.A x =
      segment ℝ (Polygon.before c.s c.ℓ x) (Assembly.afterVertex c.s c.ℓ x) :=
    Set.ext fun _ => c.cap.face (Reversal.full c.cap hx)
  have hx₁ : Polygon.before c.s c.ℓ x ∈ exposed c.A x := by
    rw [he]; exact left_mem_segment _ _ _
  have hx₂ : Assembly.afterVertex c.s c.ℓ x ∈ exposed c.A x := by
    rw [he]; exact right_mem_segment _ _ _
  have h₁ : Polygon.before c.s c.ℓ x = a := by
    apply mem_singleton_iff.mp
    rw [← ha]; exact hx₁.1
  have h₂ : Assembly.afterVertex c.s c.ℓ x = a := by
    apply mem_singleton_iff.mp
    rw [← ha]; exact hx₂.1
  rw [Polygon.step hx,h₁] at h₂
  have hne := c.cap.strict x hx
  have hz : frame x 0 (c.ℓ x) = 0 := add_left_cancel (h₂.trans (add_zero a).symm)
  have hz' := congrArg (tangent x) hz
  simp only [tangent_frame,sub_self,sin_zero,cos_zero,mul_zero,mul_one,zero_add,
    show tangent x 0 = 0 by simp [tangent,proj]] at hz'
  exact hne.2.ne' hz'

namespace NativeIndex

variable (c : Chart)

def normals := c.t.image normal
abbrev N := {y : Point // y ∈ c.t.image normal}
abbrev count := Fintype.card (N c)
def enumerate : N c ≃ Fin (count c) := Fintype.equivFin _
def atAngle (i : Fin (count c)) : ℝ := c.angleOf ((enumerate c).symm i).val

theorem atAngle_spec (i : Fin (count c)) :
    atAngle c i ∈ c.t ∧ normal (atAngle c i) = ((enumerate c).symm i).val := by
  obtain ⟨x,hx,h⟩ := Finset.mem_image.mp ((enumerate c).symm i).property
  rw [atAngle,← h]
  exact c.angle_of hx

theorem distinct : Function.Injective (normal ∘ atAngle c) := by
  intro i j h
  apply (enumerate c).symm.injective
  apply Subtype.ext
  exact (atAngle_spec c i).2.symm.trans (h.trans (atAngle_spec c j).2)

variable {c} (ha : c.s = ∅)

def label (f : Subtype (Plan.sideLabel c)) : Option (Fin (count c)) := by
  obtain ⟨f,hf⟩ := f
  cases f with
  | base => exact none
  | bottom y => exact some (enumerate c ⟨y,Finset.mem_image.mpr hf.1⟩)
  | upper x => exact (by simpa only [ha,Finset.notMem_empty] using hf.1.1 : False).elim
  | lid => exact (hf.2 rfl).elim

theorem label_bottom {x : ℝ} (hx : x ∈ c.t) (h : Plan.sideLabel c (.bottom (normal x))) :
    label ha ⟨.bottom (normal x),h⟩ =
      some (enumerate c ⟨normal x,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩) := by
  rfl

theorem atAngle_bottom {y : Point} (hy : y ∈ c.t.image normal) :
    atAngle c (enumerate c ⟨y,hy⟩) = c.angleOf y := by
  rw [atAngle,Equiv.symm_apply_apply]

variable (w : Plan c) (h : ℝ)

theorem sources (i : Subtype (Plan.sideLabel c)) :
    starFaces c.B c.A h (atAngle c) (label ha i) = c.source h i.val := by
  obtain ⟨i,hi⟩ := i
  cases i with
  | base => rfl
  | bottom y =>
    obtain ⟨x,hx,e⟩ := hi.1
    subst y
    rw [label_bottom ha hx]
    change wall c.B c.A h (atAngle c _) = _
    rw [atAngle_bottom]
    rfl
  | upper x => exact (by simpa only [ha,Finset.notMem_empty] using hi.1.1 : False).elim
  | lid => exact (hi.2 rfl).elim

theorem developments (i : Subtype (Plan.sideLabel c)) {p : Space}
    (hp : p ∈ c.source h i.val) :
    starDevelopment c.B c.A h (atAngle c) (label ha i) p = lift 0 (w.placeMap h i.val p) := by
  obtain ⟨i,hi⟩ := i
  cases i with
  | base =>
    change p = (p.1,0)
    exact Prod.ext rfl (layer_mem.mp hp).2
  | bottom y =>
    obtain ⟨x,hx,e⟩ := hi.1
    subst y
    rw [label_bottom ha hx]
    change lift 0 (nativeMap c.B c.A h (atAngle c _) p) = lift 0 (w.placeMap h (.bottom (normal x)) p)
    rw [atAngle_bottom]
    rfl
  | upper x => exact (by simpa only [ha,Finset.notMem_empty] using hi.1.1 : False).elim
  | lid => exact (hi.2 rfl).elim

theorem hinge_to_base {i j : Subtype (Plan.sideLabel c)} (hr : w.sideParent i.val j.val) :
    label ha i = none ∧ ∃ k, label ha j = some k := by
  obtain ⟨⟨S,he⟩,hn⟩ := hr
  rcases i with ⟨i,hi⟩
  rcases j with ⟨j,hj⟩
  change w.Retain j i S at he
  change j ≠ .lid at hn
  cases he with
  | bottom x hx => exact ⟨rfl,_,label_bottom ha hx hj⟩
  | start u y hy hf =>
    exact (by simpa only [ha,Finset.notMem_empty] using (u.upper_triangle hy).1 : False).elim
  | next u x y hf =>
    exact (by simpa only [ha,Finset.notMem_empty] using (u.upper_triangle hf.next).1 : False).elim
  | cap => exact (hn rfl).elim

end NativeIndex

/-- The order of native side faces may be prescribed externally, even
when the pyramid base changes shape with height. -/
theorem pyramid_opening (c : Chart) (w : Plan c) {a : Point} (ha : c.A = {a}) (hh : 0 < h)
    {n : ℕ} (order : Fin (NativeIndex.count c) ↪ Fin n) :
    ∃ motion : LayoutOpening (c.source h) w.sideParent (w.placeMap h) (Plan.sideLabel c),
      motion.MonotoneHinges (fun i j => w.sideParent i.val j.val) (fun p q => square (p-q)) ∧
      ∀ i j : Subtype (Plan.sideLabel c), w.sideParent i.val j.val → ∀ k,
        NativeIndex.label (no_upper_edges c ha) j = some k →
        ∀ s t, clock (order k) s = clock (order k) t →
        motion.position s i = motion.position t i ∧ motion.position s j = motion.position t j := by
  classical
  let valid := Plan.sideLabel c
  let he := no_upper_edges c ha
  let x := NativeIndex.atAngle c
  let index : Subtype valid → Option (Fin (NativeIndex.count c)) := NativeIndex.label he
  let b : Fin (NativeIndex.count c) → Point := fun i => (c.base_pt (x i)).choose
  have hb (i) : Supports c.B (x i) (b i) := (c.base_pt (x i)).choose_spec
  have hs (i : Fin (NativeIndex.count c)) : Supports c.A (x i) a := by
    rw [ha]
    exact ⟨by simp,fun _ hq => le_of_eq (congrArg _ (mem_singleton_iff.mp hq))⟩
  let m := star_motion order hh hb hs (NativeIndex.distinct c)
  have hv (i : Subtype valid) : starFaces c.B c.A h x (index i) = c.source h i.val :=
    NativeIndex.sources he h i
  let motion : LayoutOpening (c.source h) w.sideParent (w.placeMap h) valid := {
    position := fun t i => m.position t (index i)
    continuous := fun i => by rw [← hv i]; exact m.continuous (index i)
    allowed := fun t ht => by
      obtain ⟨rigid,joined⟩ := m.allowed t ht
      constructor
      · intro i p hp q hq
        exact rigid (index i) p ((hv i).symm ▸ hp) q ((hv i).symm ▸ hq)
      · intro i j hr p hp
        obtain ⟨e,k,f⟩ := NativeIndex.hinge_to_base he w hr
        have hq : p ∈ starFaces c.B c.A h x none ∩ starFaces c.B c.A h x (some k) := by
          rw [← e,← f,hv i,hv j]; exact hp
        change index i = none at e
        change index j = some k at f
        simpa only [e,f] using joined k p hq
    start := fun i p hp => m.start (index i) p ((hv i).symm ▸ hp)
    finish := fun i p hp => (m.finish (index i) p ((hv i).symm ▸ hp)).trans
      (NativeIndex.developments he w h i hp)
    contacts := by
      intro s hs t ht hst i j p hp q hq h
      exact m.contacts s hs t ht hst (index i) (index j) p ((hv i).symm ▸ hp)
        q ((hv j).symm ▸ hq) h }
  refine ⟨motion,?_,?_⟩
  case refine_2 =>
    intro i j hr k eq s t heq
    have ei : index i = none := (NativeIndex.hinge_to_base he w hr).1
    have ej : index j = some k := eq
    change starPlacement c.B c.A h order x b s (index i) = starPlacement c.B c.A h order x b t (index i) ∧
      starPlacement c.B c.A h order x b s (index j) = starPlacement c.B c.A h order x b t (index j)
    simp only [ei,ej,starPlacement,heq,and_self]
  intro i j edge p hp q hq
  obtain ⟨ei,k,ej⟩ := NativeIndex.hinge_to_base he w edge
  change index i = none at ei
  change index j = some k at ej
  have hp' : p ∈ starFaces c.B c.A h x (index i) := (hv i).symm ▸ hp
  have hq' : q ∈ starFaces c.B c.A h x (index j) := (hv j).symm ▸ hq
  rw [ei] at hp'
  rw [ej] at hq'
  change MonotoneOn (fun t => square (starPlacement c.B c.A h order x b t (index i) p -
    starPlacement c.B c.A h order x b t (index j) q)) _
  rw [ei,ej]
  simpa only [square_sub_comm] using star_hinge_distance_monotone order hh k (hb k) hq' hp'

theorem chart_pyramid_blooms (c : Chart) (w : Plan c) {a : Point} (ha : c.A = {a}) (hh : 0 < h)
    (hi : (interior (hull c.B c.A h)).Nonempty) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    ∃ D : Spec.EdgeUnfolding (Layout.restore g '' hull c.B c.A h),
      D.Folds ∧ D.NoExtraContacts ∧ D.BloomsMonotonically := by
  classical
  let valid := Plan.sideLabel c
  let M : Layout (hull c.B c.A h) valid (c.source h) w.sideParent .base (w.placeMap h) := by
    have hf : ¬Full c.A := ha ▸ apex_is_thin a
    exact ⟨hull_compact c.base.compact (Polygon.compact _ _) h,
      hull_convex c.base.convex (Polygon.convex _ _) h,hi,w.side_tree,
      c.side_catalog hf hh,c.side_boundary hf hh hi,w.side_embedded hh⟩
  obtain ⟨motion,mono,_⟩ := pyramid_opening c w ha hh (Function.Embedding.refl _)
  exact ⟨M.graphNet g,M.folds g,M.exact_contacts g,
    layout_blooms_monotonically_in M g (lift 0) (by intro p q; simp [lift,square]) motion mono⟩

theorem chart_motion_isometry (m : Motion) :
    Isometry (xyz ∘ m.over ∘ xyz.symm) := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨p,rfl⟩ := xyz.surjective p
  obtain ⟨q,rfl⟩ := xyz.surjective q
  simp only [Function.comp_apply,Homeomorph.symm_apply_apply,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [xyz_sub,xyz_sub,xyz_sq,xyz_sq,m.over_sq]

def chartIso (m : Motion) : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space :=
  let isom := chart_motion_isometry m
  let f := isom.affineIsometryOfStrictConvexSpace
  let e := AffineEquiv.ofBijective (φ := f.toAffineMap)
    ⟨isom.injective,xyz.surjective.comp (m.over_onto.comp xyz.symm.surjective)⟩
  ⟨e,f.norm_map⟩

theorem chartIso_apply (m : Motion) (p : Space) : chartIso m (xyz p) = xyz (m.over p) := by
  change xyz (m.over (xyz.symm (xyz p))) = _
  rw [Homeomorph.symm_apply_apply]

theorem horizontal_pyramid {B : Set Point} {a : Point} (hb : Footprint B) (hh : 0 < h)
    (hi : (interior (hull B {a} h)).Nonempty) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    ∃ D : Spec.EdgeUnfolding (Layout.restore g '' hull B {a} h),
      D.Folds ∧ D.NoExtraContacts ∧ D.BloomsMonotonically := by
  let Q : CapSet ({a} : Set Point) := ⟨⟨{a},by simp⟩,⟨a,rfl⟩⟩
  obtain ⟨m,c,eB,eA,_,⟨w⟩⟩ := hb.flat_chart Q (apex_is_thin a)
  have e : m.spatial '' hull B {a} h = hull c.B c.A h := by
    change m.over '' hull B {a} h = _
    rw [m.hull_image,eB,eA]
  have hi' : (interior (hull c.B c.A h)).Nonempty := by
    rw [← e,← Homeomorph.image_interior]
    exact hi.image _
  have ha : c.A = {m.f a} := by rw [← eA,image_singleton]
  let g' := (chartIso m).symm.trans g
  have hg : Layout.restore g' '' hull c.B c.A h = Layout.restore g '' hull B {a} h := by
    rw [← e,image_image]
    apply image_congr
    intro p hp
    change g ((chartIso m).symm (xyz (m.over p))) = g (xyz p)
    rw [← chartIso_apply,AffineIsometryEquiv.symm_apply_apply]
  rw [← hg]
  exact chart_pyramid_blooms c w ha hh hi' g'

theorem pyramid_position {K B : Set Spec.Space} {s : Spec.Space}
    (hp : Geometry.Layers K B {s}) :
    ∃ (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (b : Set Point) (p : Point) (h : ℝ),
      Footprint b ∧ 0 < h ∧ (interior (hull b {p} h)).Nonempty ∧
      K = Layout.restore g '' hull b {p} h ∧ B = Layout.restore g '' layer b 0 := by
  obtain ⟨g,b,a,h,hb,ha,hh,ek,eb,ea⟩ := hp.position
  obtain ⟨p,hp₁⟩ := ha.nonempty
  have ha' : a = {p} := by
    ext q
    constructor
    · intro hq
      apply mem_singleton_iff.mpr
      have eq (z) (hz : z ∈ a) : Layout.restore g (lift h z) = s := by
        have h : Layout.restore g (lift h z) ∈ Layout.restore g '' layer a h :=
          mem_image_of_mem _ ⟨z,hz,rfl⟩
        rw [← ea] at h
        exact h
      exact congrArg Prod.fst ((Layout.restore g).injective ((eq q hq).trans (eq p hp₁).symm))
    · intro hq
      exact (mem_singleton_iff.mp hq).symm ▸ hp₁
  have hb' : Full b := by
    by_contra hn
    obtain ⟨u,v,heb⟩ := hb.flat hn
    have eB : B = segment ℝ (Layout.restore g (lift 0 u)) (Layout.restore g (lift 0 v)) := by
      rw [eb,heb,layer,(lift_aff 0).segment,Layout.restore_segment]
    exact Geometry.three_flat hp.inside (by rw [hp.body,eB])
  have hi := hp.inside
  rw [ek,← (Layout.restore g).image_interior,image_nonempty,ha'] at hi
  exact ⟨g,b,p,h,⟨hb,hb'⟩,hh,hi,by rwa [ha'] at ek,eb⟩

theorem pyramid_of_layers {K B : Set Spec.Space} {s : Spec.Space}
    (hp : Geometry.Layers K B {s}) :
    ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts ∧ D.BloomsMonotonically := by
  obtain ⟨g,b,p,h,hb,hh,hi,ek,_⟩ := pyramid_position hp
  rw [ek]
  exact horizontal_pyramid hb hh hi g

end Prismatoid.Bloom
