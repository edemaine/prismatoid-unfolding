import PrismatoidRib

/-!
The uncut hinges, with no height parameter in their selection.
A face placement and a hinge are each a family of point sets over
all heights. A bottom face uses the normal itself as its label to
identify 0 and 2π. A top triangle has its original angle in (0,2π).
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

inductive FaceId where
  | base
  | bottom (n : Point)
  | upper (x : ℝ)
  | lid

abbrev Patch := ℝ → Set Point

namespace Chart

def valid (c : Chart) (f : FaceId) : Prop :=
  match f with
  | .base | .lid => True
  | .bottom n => ∃ x ∈ c.t, normal x = n
  | .upper x => x ∈ c.s ∧ x ∉ c.t

def foot (c : Chart) (x : ℝ) : Patch := fun _ => {b | Supports c.B x b}

end Chart

namespace Plan

variable {c : Chart} {w : Plan c} {x y h : ℝ} {p : Point} {i j : FaceId} {S T : Patch}

def socket (w : Plan c) : FaceId := if 0 < w.η then .upper w.η else .bottom (normal 0)

inductive Side (w : Plan c) : FaceId → Patch → Prop where
  | home (x : ℝ) (hx : x ∈ c.t) : Side w (.bottom (normal x)) (fun h => c.home h x)
  | fan (u : Wing w) (x : ℝ) (hx : u.fan.takes x) :
      Side w (.upper (u.angle x)) (fun h => u.panel h x)

inductive Tile (w : Plan c) : FaceId → Patch → Prop where
  | base : Tile w .base (fun _ => c.B)
  | side (i : FaceId) (S : Patch) (hs : w.Side i S) : Tile w i S
  | lid : Tile w .lid w.lidAt

inductive Retain (w : Plan c) : FaceId → FaceId → Patch → Prop where
  | bottom (x : ℝ) (hx : x ∈ c.t) :
      Retain w (.bottom (normal x)) .base (c.foot x)
  | start (u : Wing w) (x : ℝ) (hx : u.fan.takes x) (hf : u.firstAt x) :
      Retain w (.upper (u.angle x)) (.bottom (normal u.anchor)) (u.enters x)
  | next (u : Wing w) (x y : ℝ) (hf : u.Follows y x) :
      Retain w (.upper (u.angle y)) (.upper (u.angle x)) (u.enters y)
  | cap : Retain w .lid w.socket w.hingeAt

def parent (w : Plan c) (j i : FaceId) := ∃ S, w.Retain i j S

inductive Joined (w : Plan c) (h : ℝ) (p : Point) : FaceId → FaceId → Prop where
  | same (i : FaceId) : Joined w h p i i
  | hinge {i j : FaceId} {S : Patch} (e : w.Retain i j S) (hp : p ∈ S h) : Joined w h p i j
  | symm {i j : FaceId} (e : Joined w h p i j) : Joined w h p j i
  | trans {i j k : FaceId} (e : Joined w h p i j) (e' : Joined w h p j k) : Joined w h p i k

theorem Side.valid (h : w.Side i S) : c.valid i := by
  cases h with
  | home x hx => exact ⟨x,hx,rfl⟩
  | fan u x hx => exact u.upper_triangle hx

theorem Tile.valid (h : w.Tile i S) : c.valid i := by
  cases h with
  | base | lid => trivial
  | side _ _ hs => exact hs.valid

theorem bottom_labels (hx : x ∈ c.t) (hy : y ∈ c.t) (he : normal x = normal y) :
    x = y ∨ (x = 0 ∧ y = 2*π) ∨ (x = 2*π ∧ y = 0) := by
  obtain ⟨h₁,h₂⟩ := c.base.list.range _ hx
  obtain ⟨h₃,h₄⟩ := c.base.list.range _ hy
  by_cases hl : y-2*π < x
  · by_cases hr : x < y+2*π
    · exact Or.inl (normal_unique he hl hr)
    · exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)
  · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)

theorem bottom_congr (hx : x ∈ c.t) (hy : y ∈ c.t) (he : normal x = normal y) :
    (fun h => c.home h x) = (fun h => c.home h y) ∧ c.foot x = c.foot y := by
  rcases bottom_labels hx hy he with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · subst y; exact ⟨rfl,rfl⟩
  · refine ⟨funext (fun h => (face_end _ _ _).symm),?_⟩
    funext h
    exact Set.ext fun _ => supports_end.symm
  · refine ⟨funext (fun h => face_end _ _ _),?_⟩
    funext h
    exact Set.ext fun _ => supports_end

theorem upper_labels {u v : Wing w} (hx : u.fan.takes x) (hy : v.fan.takes y)
    (he : u.angle x = v.angle y) : u = v ∧ x = y := by
  have h₁ := u.assigned_mem hx
  have h₂ := v.assigned_mem hy
  rw [← he] at h₂
  have hu := u.same v h₁ h₂
  subst v
  exact ⟨rfl,by simpa only [Wing.angle_twice] using congrArg u.angle he⟩

theorem Side.agree (h : w.Side i S) (h' : w.Side j T) (he : i = j) : S = T := by
  cases h with
  | home x hx =>
    cases h' with
    | home y hy => exact (bottom_congr hx hy (FaceId.bottom.inj he)).1
    | fan => contradiction
  | fan u x hx =>
    cases h' with
    | home => contradiction
    | fan v y hy =>
      obtain ⟨rfl,rfl⟩ := upper_labels hx hy (FaceId.upper.inj he)
      rfl

theorem Side.lateral (h : w.Side i S) : i ≠ .base ∧ i ≠ .lid := by
  cases h <;> simp

theorem Tile.unique (h : w.Tile i S) (h' : w.Tile i T) : S = T := by
  cases h with
  | base =>
    cases h' with
    | base => rfl
    | side _ _ h => exact (h.lateral.1 rfl).elim
  | lid =>
    cases h' with
    | lid => rfl
    | side _ _ h => exact (h.lateral.2 rfl).elim
  | side _ _ h =>
    cases h' with
    | base => exact (h.lateral.1 rfl).elim
    | lid => exact (h.lateral.2 rfl).elim
    | side _ _ h' => exact h.agree h' rfl

theorem coverage (w : Plan c) (i : FaceId) :
    c.valid i ↔ ∃! S, w.Tile i S := by
  constructor
  · intro hv
    suffices ∃ S, w.Tile i S by
      obtain ⟨S,h⟩ := this
      exact ⟨S,h,fun T ht => ht.unique h⟩
    cases i with
    | base => exact ⟨_,.base⟩
    | lid => exact ⟨_,.lid⟩
    | bottom n =>
      obtain ⟨x,hx,rfl⟩ := hv
      exact ⟨_,.side _ _ (.home x hx)⟩
    | upper x =>
      obtain ⟨u,hu,_⟩ := Wing.covered w hv.1 hv.2
      have hi := Side.fan u _ hu
      rw [u.angle_twice] at hi
      exact ⟨_,.side _ _ hi⟩
  · rintro ⟨S,h,_⟩
    exact h.valid

theorem leading_wing (w : Plan c) (hu : 0 < w.η) : ∃ u : Wing w, u.leads := by
  have hs := w.unshared hu
  obtain ⟨u,hx,_⟩ := Wing.covered w hs.upper (fun h => (hs.bottom _ h hu).false)
  exact ⟨u,u.of_hinge hu hx (u.angle_twice _)⟩

theorem connector (w : Plan c) :
    ∃ S, w.Side w.socket S ∧ ∀ h, 0 < h → w.hingeAt h ⊆ S h := by
  unfold socket
  rcases w.eta_range.1.eq_or_lt with he | he
  · rw [ite_eq_right he.not_lt]
    exact ⟨_,.home _ c.base.list.start,fun h _ => w.shared_attachment h he.symm⟩
  · rw [ite_eq_left he]
    obtain ⟨u,hl⟩ := w.leading_wing he
    have hi := Side.fan u _ (u.leads_takes hl)
    rw [(u.leading_frame hl).2,id_eq] at hi
    exact ⟨_,hi,fun _ hh => u.hinge_contains hh hl⟩

end Plan

end Prismatoid

