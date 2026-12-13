import PrismatoidNet

/-!
The retained adjacencies form a finite rooted tree. Every non-base
face has exactly one parent and repeated parent steps reach the base.
Each retained hinge belongs to both incident closed faces.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} {x y h : ℝ} {p : Point}
variable {i j i' j' : FaceId} {S T U : Patch}

theorem Retain.single (a : w.Retain i j S) (b : w.Retain i' j' T) (he : i = i') :
    j = j' ∧ S = T := by
  cases a with
  | bottom x hx =>
    cases b with
    | bottom y hy => exact ⟨rfl,(bottom_congr hx hy (FaceId.bottom.inj he)).2⟩
    | _ => contradiction
  | start u x hx hf =>
    cases b with
    | start v y hy hg =>
      obtain ⟨rfl,rfl⟩ := upper_labels hx hy (FaceId.upper.inj he)
      exact ⟨rfl,rfl⟩
    | next v y z hg =>
      obtain ⟨rfl,rfl⟩ := upper_labels hx hg.next (FaceId.upper.inj he)
      exact (hg.not_first hf).elim
    | _ => contradiction
  | next u x y hf =>
    cases b with
    | start v z hz hg =>
      obtain ⟨rfl,rfl⟩ := upper_labels hf.next hz (FaceId.upper.inj he)
      exact (hf.not_first hg).elim
    | next v z t hg =>
      obtain ⟨rfl,rfl⟩ := upper_labels hf.next hg.next (FaceId.upper.inj he)
      rw [hf.unique hg]
      exact ⟨rfl,rfl⟩
    | _ => contradiction
  | cap =>
    cases b with
    | cap => exact ⟨rfl,rfl⟩
    | _ => contradiction

theorem Retain.faces (a : w.Retain i j U) :
    ∃ S T, w.Tile i S ∧ w.Tile j T ∧ ∀ h, 0 < h → U h ⊆ S h ∩ T h := by
  cases a with
  | bottom x hx =>
    refine ⟨_,_,.side _ _ (.home x hx),.base,?_⟩
    intro h _ p hp
    change Supports c.B x p at hp
    obtain ⟨a,ha⟩ := c.upper_pt x
    exact ⟨mem_face.mpr ⟨_,_,hp,ha,left_mem_segment ℝ _ _⟩,hp.1⟩
  | start u x hx hf =>
    refine ⟨_,_,.side _ _ (.fan u x hx),.side _ _ (.home _ u.anchor_mem),?_⟩
    exact fun h hh => subset_inter (u.enters_subset x h) (u.joins_native hh hx hf)
  | next u x y hf =>
    refine ⟨_,_,.side _ _ (.fan u y hf.next),.side _ _ (.fan u x hf.prev),?_⟩
    exact fun h hh => subset_inter (u.enters_subset y h) (hf.joins hh)
  | cap =>
    obtain ⟨S,hs,hm⟩ := w.connector
    exact ⟨_,_,.lid,.side _ _ hs,fun h hh => subset_inter (w.hinge_subset h) (hm h hh)⟩

theorem Retain.valid (a : w.Retain i j U) : c.valid i ∧ c.valid j := by
  obtain ⟨_,_,h,h',_⟩ := a.faces
  exact ⟨h.valid,h'.valid⟩

theorem Retain.incident (a : w.Retain i j U) (hi : w.Tile i S) (hj : w.Tile j T)
    (hh : 0 < h) : U h ⊆ S h ∩ T h := by
  obtain ⟨_,_,h₁,h₂,he⟩ := a.faces
  rw [hi.unique h₁,hj.unique h₂]
  exact he h hh

theorem side_parent (hs : w.Side i S) : ∃ j U, w.Retain i j U := by
  cases hs with
  | home x hx => exact ⟨_,_,.bottom x hx⟩
  | fan u x hx =>
    rcases u.earlier hx with he | ⟨y,hf⟩
    · exact ⟨_,_,.start u x hx he⟩
    · exact ⟨_,_,.next u y x hf⟩

theorem root_no_parent (w : Plan c) (i : FaceId) : ¬w.parent i .base := by
  rintro ⟨_,a⟩
  cases a

theorem unique_parent (w : Plan c) (hi : c.valid i) (hn : i ≠ .base) :
    ∃! j, w.parent j i := by
  obtain ⟨S,hs,_⟩ := (w.coverage i).mp hi
  suffices ∃ j U, w.Retain i j U by
    obtain ⟨j,U,h⟩ := this
    refine ⟨j,⟨U,h⟩,?_⟩
    rintro j' ⟨_,h'⟩
    exact (h'.single h rfl).1
  cases hs with
  | base => contradiction
  | side _ _ h => exact side_parent h
  | lid => exact ⟨_,_,.cap⟩

theorem Side.reaches (hs : w.Side i S) : Relation.ReflTransGen w.parent .base i := by
  cases hs with
  | home x hx => exact .single ⟨_,.bottom x hx⟩
  | fan u x hx =>
    apply u.along_path (fun t => Relation.ReflTransGen w.parent .base (.upper (u.angle t))) _ _ hx
    · intro y hy hf
      exact .tail (.single ⟨_,.bottom _ u.anchor_mem⟩) ⟨_,.start u y hy hf⟩
    · intro y z hf ih
      exact .tail ih ⟨_,.next u z y hf⟩

theorem reaches (w : Plan c) (hi : c.valid i) : Relation.ReflTransGen w.parent .base i := by
  obtain ⟨S,hs,_⟩ := (w.coverage i).mp hi
  cases hs with
  | base => exact .refl
  | side _ _ h => exact h.reaches
  | lid =>
    obtain ⟨_,h,_⟩ := w.connector
    exact .tail h.reaches ⟨_,.cap⟩

theorem accessible (w : Plan c) (i : FaceId) : Acc w.parent i := by
  by_cases hi : c.valid i
  · induction w.reaches hi with
    | refl => exact .intro _ fun j h => (w.root_no_parent j h).elim
    | @tail j i _ step ih =>
      obtain ⟨S,hs⟩ := step
      refine .intro _ ?_
      rintro k ⟨T,ht⟩
      rw [(ht.single hs rfl).1]
      exact ih hs.valid.2
  · refine .intro _ ?_
    rintro j ⟨_,h⟩
    exact (hi h.valid.1).elim

theorem wellFounded (w : Plan c) : WellFounded w.parent := ⟨w.accessible⟩

theorem valid_finite (c : Chart) : Set.Finite {f | c.valid f} := by
  let f (x : ℝ) := FaceId.bottom (normal x)
  have h₁ := c.t.finite_toSet.image f
  have h₂ := c.s.finite_toSet.image FaceId.upper
  apply ((h₁.union h₂).insert .base |>.insert .lid).subset
  intro i hi
  cases i with
  | base | lid => simp
  | bottom n =>
    obtain ⟨x,hx,rfl⟩ := hi
    exact Or.inr (Or.inr (Or.inl ⟨x,hx,rfl⟩))
  | upper x =>
    exact Or.inr (Or.inr (Or.inr ⟨x,hi.1,rfl⟩))

end Prismatoid.Plan

