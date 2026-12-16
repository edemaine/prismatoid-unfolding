import PrismatoidBloomPhase
import PrismatoidBloomSwing
import PrismatoidBloomStar

/-!
Once its two fans are flat in the bottom plane, an ordinary
petal swings as one rigid block onto the base plane.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native Bloom

variable {c : Chart} (w : Plan c) {h x : ℝ} {i : FaceId}

/-- The lateral pieces in the petal rooted at the bottom normal
`n`. The current step concerns a petal without the lid. -/
inductive PetalMember (n : Point) : FaceId → Prop where
  | native : PetalMember n (.bottom n)
  | wing (u : Wing w) (y : ℝ) (hy : u.fan.takes y) (he : normal u.anchor = n) :
      PetalMember n (.upper (u.angle y))

theorem member_upper_iff {n : Point} (u : Wing w) {y : ℝ} (hy : u.fan.takes y) :
    w.PetalMember n (.upper (u.angle y)) ↔ normal u.anchor = n := by
  constructor
  · intro h
    generalize e : FaceId.upper (u.angle y) = i at h
    cases h with
    | native => cases e
    | wing v z hz he =>
      obtain ⟨rfl,_⟩ := upper_labels hy hz (FaceId.upper.inj e)
      exact he
  · exact .wing u y hy

theorem member_lateral {n : Point} (h : w.PetalMember n i) : i ≠ .base ∧ i ≠ .lid := by
  cases h <;> simp

theorem valid_side (hi : c.valid i) (hb : i ≠ .base) (ha : i ≠ .lid) :
    ∃ S, w.Side i S := by
  obtain ⟨S,hS,_⟩ := (w.coverage i).mp hi
  cases hS with
  | base => exact (hb rfl).elim
  | side i S h => exact ⟨_,h⟩
  | lid => exact (ha rfl).elim

theorem member_side {n : Point} {S : Patch} (hs : w.Side i S) (hn : w.PetalMember n i) :
    ∃ x ∈ c.t, normal x = n ∧ ∀ _hh : 0 < h, ∀ p ∈ S h, p ∈ c.B →
      Supports c.B x p := by
  cases hs with
  | home x hx =>
    have he : normal x = n := by cases hn; rfl
    exact ⟨x,hx,he,fun hh p hp hB => Native.base_contact hh hp hB⟩
  | fan u y hy =>
    have he := (w.member_upper_iff u hy).mp hn
    refine ⟨u.anchor,u.anchor_mem,he,fun _hh _p hp hB => ?_⟩
    rw [u.off_base _hh hy hp hB]
    exact u.base_vertex

theorem member_over_base {b : Point} (hh : 0 < h) (hx : Supports c.B x b)
    (hv : c.valid i) (hi : w.PetalMember (normal x) i) {p : Space}
    (hp : p ∈ c.source h i) (hB : w.placeMap h i p ∈ c.B) :
    proj x (w.placeMap h i p-b) = 0 := by
  obtain ⟨S,hS⟩ := w.valid_side hv (w.member_lateral hi).1 (w.member_lateral hi).2
  obtain ⟨a,ha,he,hP⟩ := w.member_side hS hi
  have hP' : w.placeMap h i p ∈ S h := by
    rw [← ((Tile.side i S hS).develop hh).2.2]
    exact mem_image_of_mem _ hp
  have hr := Wing.Supports.change_normal (hP hh _ hP' hB) he
  rw [proj_sub,(hx.2 _ hr.1).antisymm (hr.2 _ hx.1),sub_self]

theorem members_contact_same {n m : Point} {j : FaceId} {S T : Patch}
    (hh : 0 < h) (hi : w.PetalMember n i) (hj : w.PetalMember m j)
    (hS : w.Side i S) (hT : w.Side j T) {q : Point} (hp : q ∈ S h)
    (hq : q ∈ T h) (hB : q ∉ c.B) : n = m := by
  cases hS with
  | home x hx =>
    have hni : n = normal x := by cases hi; rfl
    cases hT with
    | home y hy =>
      have hnj : m = normal y := by cases hj; rfl
      by_contra! he
      exact hB (Native.separate hh hp hq (by simpa only [hni,hnj] using he)).1.1
    | fan v y hy =>
      have he := (w.member_upper_iff v hy).mp hj
      exact hni.trans ((v.home_contact hh hy hq hx hp hB).2.symm.trans he)
  | fan u x hx =>
    have he := (w.member_upper_iff u hx).mp hi
    cases hT with
    | home y hy =>
      have hm : m = normal y := by cases hj; rfl
      exact he.symm.trans ((u.home_contact hh hx hp hy hq hB).2.trans hm.symm)
    | fan v y hy =>
      have hm := (w.member_upper_iff v hy).mp hj
      have hEq : normal u.anchor = normal v.anchor := by
        by_cases e : u = v
        · rw [e]
        · exact (u.distinct_contact hh hx hp hy hq hB e).2.2
      exact he.symm.trans (hEq.trans hm)

def placePetalPhase (h x : ℝ) (b : Point) (still : FaceId → Space → Space)
    (t : ℝ) (i : FaceId) (p : Space) : Space := by
  classical
  exact if w.PetalMember (normal x) i then
    Bloom.swing h (score c.B c.A x) x t b (w.placeMap h i p) else still i p

def PetalStationary (h : ℝ) (i : FaceId) (q : Space) : Prop :=
  q ∈ hull c.B c.A h ∨
    (∃ n p, w.PetalMember n i ∧ p ∈ c.source h i ∧ q = lift 0 (w.placeMap h i p))

theorem petal_cross_contacts {b : Point} (hh : 0 < h) (hb : Supports c.B x b)
    (still : FaceId → Space → Space) {j : FaceId} (hi : w.PetalMember (normal x) i)
    (hj : ¬w.PetalMember (normal x) j) (hvi : c.valid i) (hvj : c.valid j)
    {p q : Space} (hp : p ∈ c.source h i) (hq : w.PetalStationary h j (still j q))
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t)
    (he : w.placePetalPhase h x b still t i p = w.placePetalPhase h x b still t j q) :
    w.placePetalPhase h x b still s i p = w.placePetalPhase h x b still s j q := by
  classical
  simp only [placePetalPhase,ite_eq_left hi,ite_eq_right hj] at he ⊢
  rcases ht.1.eq_or_lt with e | hpos
  · have e' : s = t := hst.antisymm (by rw [← e]; exact hs)
    rwa [e']
  have hfix : proj x (w.placeMap h i p-b) = 0 := by
    rcases ht.2.eq_or_lt with e | e
    · rw [e,swing_one] at he
      apply w.member_over_base hh hb hvi hi hp
      rcases hq with hK | ⟨n,q',hn,hq',eq⟩
      · rw [← he] at hK
        exact hull_on_base hh hK rfl
      · by_contra hB
        obtain ⟨S,hS⟩ := w.valid_side hvi (w.member_lateral hi).1 (w.member_lateral hi).2
        obtain ⟨T,hT⟩ := w.valid_side hvj (w.member_lateral hn).1 (w.member_lateral hn).2
        have hP : w.placeMap h i p ∈ S h := by
          rw [← ((Tile.side i S hS).develop hh).2.2]
          exact mem_image_of_mem _ hp
        have hQ : w.placeMap h i p ∈ T h := by
          have hE : w.placeMap h i p = w.placeMap h j q' := congrArg Prod.fst (he.trans eq)
          rw [hE,← ((Tile.side j T hT).develop hh).2.2]
          exact mem_image_of_mem _ hq'
        have he' := w.members_contact_same hh hi hn hS hT hP hQ hB
        exact hj (he'.symm ▸ hn)
    · obtain ⟨a,ha⟩ := c.upper_pt x
      rcases hq with hK | ⟨_,_,_,_,hQ⟩
      · exact swing_hull_contact hh ⟨hpos,e⟩ hb ha
          (by rw [score_eq hb ha,difference,proj_sub]) (he.symm ▸ hK)
      · exact swing_table_contact hh e (congrArg Prod.snd (he.trans hQ))
  rw [swing_axis_constant hfix]
  rwa [swing_axis_constant hfix] at he

theorem member_bottom_iff {m n : Point} : w.PetalMember n (.bottom m) ↔ m = n := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .native

theorem petalPhase_hinge {b : Point} (hh : 0 < h) (hb : Supports c.B x b)
    (still : FaceId → Space → Space) {j : FaceId} {T : Patch}
    (hedge : w.Retain j i T) (hroot : ¬w.PetalMember (normal x) w.socket)
    (hbase : ∀ p ∈ c.source h .base, still .base p = p)
    {p : Space} (hp : p ∈ c.source h i ∩ c.source h j)
    (t : ℝ)
    (h0 : w.placePetalPhase h x b still 0 i p = w.placePetalPhase h x b still 0 j p) :
    w.placePetalPhase h x b still t i p = w.placePetalPhase h x b still t j p := by
  classical
  by_cases hi : w.PetalMember (normal x) i
  · by_cases hj : w.PetalMember (normal x) j
    · simp only [placePetalPhase,ite_eq_left hi,ite_eq_left hj]
      exact congrArg (Bloom.swing h (score c.B c.A x) x t b) ((hedge.incidence hh).2.1 ⟨hp.2,hp.1⟩).symm
    · exfalso
      cases hedge with
      | bottom _ _ => exact (w.member_lateral hi).1 rfl
      | start _ y hy _ => exact hj (w.member_upper_iff _ hy |>.mpr (w.member_bottom_iff.mp hi))
      | next _ _ _ hf => exact hj (w.member_upper_iff _ hf.next |>.mpr (w.member_upper_iff _ hf.prev |>.mp hi))
      | cap => exact hroot hi
  · by_cases hj : w.PetalMember (normal x) j
    · cases hedge with
      | bottom y hy =>
        simp only [placePetalPhase,ite_eq_right hi,ite_eq_left hj]
        rw [hbase p hp.1]
        have ef := ((w.base_seam hh hy).2.1 ⟨hp.2,hp.1⟩)
        rw [w.place_base] at ef
        have er := (layer_mem.mp hp.1).2
        have hp' : p.1 ∈ c.B := (layer_mem.mp hp.1).1
        have hproj := w.member_over_base (i := .bottom (normal y)) hh hb ⟨y,hy,rfl⟩
          hj hp.2 (ef.symm ▸ hp')
        rw [swing_axis_constant hproj,ef]
        exact Prod.ext rfl er
      | start _ _ hy _ => exact (hi (w.member_bottom_iff.mpr (w.member_upper_iff _ hy |>.mp hj))).elim
      | next _ _ _ hf =>
        exact (hi (w.member_upper_iff _ hf.prev |>.mpr (w.member_upper_iff _ hf.next |>.mp hj))).elim
      | cap => exact ((w.member_lateral hj).2 rfl).elim
    · simpa only [placePetalPhase,ite_eq_right hi,ite_eq_right hj] using h0

/-- A flat petal opens monotonically at its base hinge. The other hinges
have both sides moving together or both sides fixed. -/
theorem petalPhase_distance_monotone {b : Point} (hh : 0 < h) (hx : x ∈ c.t)
    (hb : Supports c.B x b) (still : FaceId → Space → Space) {j : FaceId} {T : Patch}
    (hedge : w.Retain j i T) (hroot : ¬w.PetalMember (normal x) w.socket)
    (hbase : ∀ p ∈ c.source h .base, still .base p = p)
    {p q : Space} (hp : p ∈ c.source h i) (hq : q ∈ c.source h j) :
    MonotoneOn (fun t => square (w.placePetalPhase h x b still t i p -
      w.placePetalPhase h x b still t j q)) (Icc (0 : ℝ) 1) := by
  classical
  intro s hs t ht hst
  by_cases hi : w.PetalMember (normal x) i
  · by_cases hj : w.PetalMember (normal x) j
    · simp only [placePetalPhase,ite_eq_left hi,ite_eq_left hj,swing_rigid hh hs,swing_rigid hh ht]
      exact le_rfl
    · exfalso
      cases hedge with
      | bottom _ _ => exact (w.member_lateral hi).1 rfl
      | start _ y hy _ => exact hj ((w.member_upper_iff _ hy).mpr (w.member_bottom_iff.mp hi))
      | next _ _ _ hf =>
        exact hj ((w.member_upper_iff _ hf.next).mpr ((w.member_upper_iff _ hf.prev).mp hi))
      | cap => exact hroot hi
  · by_cases hj : w.PetalMember (normal x) j
    · cases hedge with
      | bottom y hy =>
        have label : FaceId.bottom (normal y) = FaceId.bottom (normal x) :=
          congrArg FaceId.bottom (w.member_bottom_iff.mp hj)
        have wallPoint : q ∈ wall c.B c.A h x := by
          rwa [label,c.source_bottom h hx] at hq
        have basePoint : p ∈ layer c.B 0 := hp
        obtain ⟨hv,e⟩ := layer_mem.mp basePoint
        have placedBase : p = lift 0 p.1 := Prod.ext rfl e
        have tableSide : proj x (p.1-b) ≤ 0 := by
          rw [proj_sub,sub_nonpos]
          exact hb.2 _ hv
        have movingSide : 0 ≤ proj x (nativeMap c.B c.A h x q-b) := by
          rw [native_relative_projection hh hb wallPoint]
          exact mul_nonneg (div_nonneg (hull_nonnegative hh (in_hull wallPoint)) hh.le) (H_pos hh _).le
        have move := swing_table_distance_monotone (g := score c.B c.A x) hh _ _
          movingSide tableSide hs ht hst
        have member : w.PetalMember (normal x) (.bottom (normal x)) := .native
        simpa only [placePetalPhase,ite_eq_right hi,ite_eq_left member,hbase p hp,
          label,w.place_bottom h hx,square_sub_comm,← placedBase] using move
      | start _ _ hy _ => exact (hi (w.member_bottom_iff.mpr ((w.member_upper_iff _ hy).mp hj))).elim
      | next _ _ _ hf =>
        exact (hi ((w.member_upper_iff _ hf.prev).mpr ((w.member_upper_iff _ hf.next).mp hj))).elim
      | cap => exact ((w.member_lateral hj).2 rfl).elim
    · simp only [placePetalPhase,ite_eq_right hi,ite_eq_right hj]
      exact le_rfl

def petalPhase {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    {b : Point} (hh : 0 < h) (hb : Supports c.B x b)
    (still : FaceId → Space → Space)
    (hvalid : ∀ i, valid i → c.valid i)
    (hR : ∀ i j, R i j → w.parent i j)
    (hroot : ¬w.PetalMember (normal x) w.socket)
    (hbase : ∀ p ∈ c.source h .base, still .base p = p)
    (hC : ∀ i, valid i → ¬w.PetalMember (normal x) i → ContinuousOn (still i) (c.source h i))
    (hs : ∀ i, valid i → ¬w.PetalMember (normal x) i → ∀ p ∈ c.source h i,
      w.PetalStationary h i (still i p))
    (h0 : admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val) (fun i => w.placePetalPhase h x b still 0 i.val)) :
    MotionBetween (fun i : Subtype valid => c.source h i.val)
      (admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val))
        (fun i => w.placePetalPhase h x b still 0 i.val)
        (fun i => w.placePetalPhase h x b still 1 i.val) := by
  classical
  refine ⟨fun t i => w.placePetalPhase h x b still t i.val,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : w.PetalMember (normal x) i.val
    · simp only [placePetalPhase,ite_eq_left hi]
      exact ((swing_continuous hh).comp
        (continuous_fst.prodMk (((w.develops hh (hvalid i.val i.property)).1.continuous_point).comp
          continuous_snd))).continuousOn
    · simp only [placePetalPhase,ite_eq_right hi]
      exact (hC _ i.property hi).comp continuous_snd.continuousOn (fun _ h => h.2)
  · intro t ht
    constructor
    · intro i p hp q hq
      by_cases hi : w.PetalMember (normal x) i.val
      · simp only [placePetalPhase,ite_eq_left hi]
        rw [swing_rigid hh ht]
        exact (w.develops hh (hvalid i.val i.property)).2.1 _ hp _ hq
      · simpa only [placePetalPhase,ite_eq_right hi] using h0.1 i p hp q hq
    · intro i j hR' p hp
      obtain ⟨_,e⟩ := hR _ _ hR'
      exact w.petalPhase_hinge hh hb still e hroot hbase hp t (h0.2 _ _ hR' p hp)
  · intro i p hp; rfl
  · intro i p hp; rfl
  · intro s hs' t ht hst i j p hp q hq he
    by_cases hi : w.PetalMember (normal x) i.val
    · by_cases hj : w.PetalMember (normal x) j.val
      · simp only [placePetalPhase,ite_eq_left hi,ite_eq_left hj] at he ⊢
        have e := swing_rigid (b := b) (g := score c.B c.A x) (x := x)
          hh ht (w.placeMap h i.val p) (w.placeMap h j.val q)
        rw [he,sub_self,show square 0 = 0 by simp [square,FanMotion.sq]] at e
        rw [sub_eq_zero.mp (sq_zero.mp e.symm)]
      · exact w.petal_cross_contacts hh hb still hi hj (hvalid _ i.property) (hvalid _ j.property)
          hp (hs _ j.property hj q hq) hs'.1 ht hst he
    · by_cases hj : w.PetalMember (normal x) j.val
      · exact (w.petal_cross_contacts hh hb still hj hi (hvalid _ j.property) (hvalid _ i.property)
          hq (hs _ i.property hi p hp) hs'.1 ht hst he.symm).symm
      · simp only [placePetalPhase,ite_eq_right hi,ite_eq_right hj] at he ⊢
        exact he

end Prismatoid.Plan
