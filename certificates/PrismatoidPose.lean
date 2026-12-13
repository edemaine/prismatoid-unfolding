import PrismatoidSpatialFan

/-!
Give each label a single physical source face and a single affine
motion. For every valid label this motion is an isometry of that
face onto the planar tile in the nonintersection proof.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

namespace Chart

variable (c : Chart) {x : ℝ}

def angleOf (n : Point) := Classical.epsilon (fun x => x ∈ c.t ∧ normal x = n)

theorem angle_of (hx : x ∈ c.t) :
    c.angleOf (normal x) ∈ c.t ∧ normal (c.angleOf (normal x)) = normal x :=
  Classical.epsilon_spec (p := fun y => y ∈ c.t ∧ normal y = normal x) ⟨x,hx,rfl⟩

def source (h : ℝ) (i : FaceId) : Set Space :=
  match i with
  | .base => layer c.B 0
  | .lid => layer c.A h
  | .bottom n => wall c.B c.A h (c.angleOf n)
  | .upper x => wall c.B c.A h x

theorem source_bottom (h : ℝ) (hx : x ∈ c.t) :
    c.source h (.bottom (normal x)) = wall c.B c.A h x := by
  obtain ⟨hy,he⟩ := c.angle_of hx
  rw [source]
  rcases Plan.bottom_labels hy hx he with e | ⟨e,e'⟩ | ⟨e,e'⟩
  · rw [e]
  · rw [e,e',wall_end]
  · rw [e,e',wall_end]

end Chart

namespace Plan

variable {c : Chart} (w : Plan c) {x y h : ℝ} {i j : FaceId} {S T : Patch}

def placeMap (h : ℝ) (i : FaceId) : Space → Point := by
  classical
  exact match i with
  | .base => Prod.fst
  | .lid => reflect (w.σ h) (c.v h) ∘ Prod.fst
  | .bottom n => nativeMap c.B c.A h (c.angleOf n)
  | .upper x =>
    if hx : ∃ u : Wing w, u.fan.takes (u.angle x) then
      hx.choose.worldMap h (hx.choose.angle x)
    else Prod.fst

theorem place_bottom (h : ℝ) (hx : x ∈ c.t) :
    w.placeMap h (.bottom (normal x)) = nativeMap c.B c.A h x := by
  obtain ⟨hy,he⟩ := c.angle_of hx
  rw [placeMap]
  rcases bottom_labels hy hx he with e | ⟨e,e'⟩ | ⟨e,e'⟩
  · rw [e]
  · rw [e,e',native_end]
  · rw [e,e',native_end]

theorem place_upper (h : ℝ) (u : Wing w) (hx : u.fan.takes x) :
    w.placeMap h (.upper (u.angle x)) = u.worldMap h x := by
  have h' : u.fan.takes (u.angle (u.angle x)) := by rwa [Wing.angle_twice]
  have ex : ∃ v : Wing w, v.fan.takes (v.angle (u.angle x)) := ⟨u,h'⟩
  obtain ⟨hm,hn⟩ := u.upper_triangle hx
  have eu : ex.choose = u := (Wing.covered w hm hn).unique ex.choose_spec h'
  rw [placeMap,dite_eq_left ex,eu,Wing.angle_twice]

theorem place_base (h : ℝ) : w.placeMap h .base = Prod.fst := rfl

theorem place_lid (h : ℝ) :
    w.placeMap h .lid = reflect (w.σ h) (c.v h) ∘ Prod.fst := rfl

theorem Tile.develop {w : Plan c} (ht : w.Tile i S) (hh : 0 < h) :
    Aff (w.placeMap h i) ∧ Rigid (w.placeMap h i) (c.source h i) ∧
    w.placeMap h i '' c.source h i = S h := by
  cases ht with
  | base => exact ⟨fst_aff,fst_rigid _ _,fst_image _ _⟩
  | lid =>
    refine ⟨lid_aff _ _,lid_rigid _ _ _ _,?_⟩
    rw [w.place_lid,Chart.source,image_comp,fst_image]
    exact (Reflection.lid_image _ _ _ _).symm
  | side i S ht =>
    cases ht with
    | home x hx =>
      rw [w.place_bottom h hx,c.source_bottom h hx]
      exact ⟨native_aff _ _ _ _,native_rigid _ _ hh _,native_image _ _ hh _⟩
    | fan u x hx =>
      rw [w.place_upper h u hx]
      exact ⟨u.world_aff _ _,u.world_rigid hh _,u.world_image hh hx⟩

theorem develops (hh : 0 < h) (hi : c.valid i) :
    Aff (w.placeMap h i) ∧ Rigid (w.placeMap h i) (c.source h i) ∧
    ∃ S, w.Tile i S ∧ w.placeMap h i '' c.source h i = S h := by
  obtain ⟨S,ht,_⟩ := (w.coverage i).mp hi
  obtain ⟨ha,hr,he⟩ := ht.develop hh
  exact ⟨ha,hr,S,ht,he⟩

theorem contact (hh : 0 < h) (hi : c.valid i) (hj : c.valid j)
    {p q : Space} (hp : p ∈ c.source h i) (hq : q ∈ c.source h j)
    (he : w.placeMap h i p = w.placeMap h j q) :
    w.Joined h (w.placeMap h i p) i j := by
  obtain ⟨_,_,S,hs,hs'⟩ := w.develops hh hi
  obtain ⟨_,_,T,ht,ht'⟩ := w.develops hh hj
  apply hs.meet ht hh
  · rw [← hs']
    exact mem_image_of_mem _ hp
  · rw [← ht',he]
    exact mem_image_of_mem _ hq

end Plan

end Prismatoid

