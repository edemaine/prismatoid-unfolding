import PrismatoidComparisons
import PrismatoidPetals
import PrismatoidCuts
import Mathlib.Analysis.Convex.Hull

/-!
Planar separation for the petal theorem, with the origin at the original
upper vertex a₀. A closed cyclic edge list (s,ℓ,α) gives the lid as a
convex hull of reflected prefix sums. The comparisons below quantify
over every point of that hull, including all its boundary edges.
-/

noncomputable section

namespace Prismatoid.Petals

open Set Real

variable {ι : Type*} {s : Finset ι} {ℓ α γ : ι → ℝ}
variable {φ σ h P p θ L R q : ℝ} {A B : Set Point} {a b z : Point}

def frame (θ u v : ℝ) : Point := (u*cos θ - v*sin θ,u*sin θ + v*cos θ)

theorem frame_proj (d θ u v : ℝ) :
    proj d (frame θ u v) = u*cos (d-θ)+v*sin (d-θ) := by
  unfold proj frame
  simp only [cos_sub,sin_sub]
  ring

theorem frame_tilt (φ θ u v : ℝ) :
    proj (-φ) (frame θ u v) = u*cos (θ+φ)-v*sin (θ+φ) := by
  rw [frame_proj, show -φ-θ = -(θ+φ) by ring, sin_neg,cos_neg]
  ring

theorem proj_plus (d : ℝ) (a b : Point) : proj d (a+b) = proj d a + proj d b := by
  unfold proj
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem proj_linear (d u v : ℝ) (a b : Point) :
    proj d (u • a + v • b) = u*proj d a + v*proj d b := by
  rw [proj_plus]
  unfold proj
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem hull_le {d C : ℝ} (ha : a ∈ convexHull ℝ A)
    (h : ∀ x ∈ A, proj d x ≤ C) : proj d a ≤ C := by
  suffices convexHull ℝ A ⊆ {x | proj d x ≤ C} from this ha
  apply convexHull_min (fun _ hx => h _ hx)
  intro x hx y hy u v hu hv huv
  change proj d x ≤ C at hx
  change proj d y ≤ C at hy
  change proj d (u • x + v • y) ≤ C
  rw [proj_linear]
  linarith only [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
    congrArg (fun t => t*C) huv]

theorem hull_ge {d C : ℝ} (ha : a ∈ convexHull ℝ A)
    (h : ∀ x ∈ A, C ≤ proj d x) : C ≤ proj d a := by
  suffices convexHull ℝ A ⊆ {x | C ≤ proj d x} from this ha
  apply convexHull_min (fun _ hx => h _ hx)
  intro x hx y hy u v hu hv huv
  change C ≤ proj d x at hx
  change C ≤ proj d y at hy
  change C ≤ proj d (u • x + v • y)
  rw [proj_linear]
  linarith only [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
    congrArg (fun t => t*C) huv]

def chain (s : Finset ι) (ℓ α γ : ι → ℝ) (r : ℝ) : Point :=
  ∑ i ∈ s, if α i < r then frame (γ i) 0 (ℓ i) else 0

theorem proj_chain (s : Finset ι) (ℓ α γ : ι → ℝ) (r d : ℝ) :
    proj d (chain s ℓ α γ r) = ∑ i ∈ s, if α i < r then ℓ i * sin (d - γ i) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chain,proj]
  | @insert i s hi ih =>
    unfold chain at *
    rw [Finset.sum_insert hi, Finset.sum_insert hi, proj_plus, ih]
    by_cases h : α i < r <;> simp [h,frame_proj]
    simp [proj]

theorem loss_chain (s : Finset ι) (ℓ α γ : ι → ℝ) (r φ : ℝ) :
    proj (-φ) (chain s ℓ α γ r) = -stripProjection s ℓ α γ φ r := by
  rw [proj_chain]
  unfold stripProjection
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : α i < r
  · rw [ite_eq_left hi,ite_eq_left hi,show -φ-γ i = -(φ+γ i) by ring,sin_neg,mul_neg]
  · simp [hi]

def reflect (σ v : ℝ) (a : Point) : Point :=
  (v - a.1*cos σ - a.2*sin σ, -a.1*sin σ + a.2*cos σ)

def lid (s : Finset ι) (ℓ α : ι → ℝ) (σ v : ℝ) : Set Point :=
  convexHull ℝ (Set.range fun r : ℝ => reflect σ v (chain s ℓ α α r))

theorem reflected_proj (φ σ v : ℝ) (a : Point) :
    proj (-φ) (reflect σ v a) = v*cos φ - proj (σ+φ) a := by
  unfold proj reflect
  simp only [cos_neg,sin_neg,cos_add,sin_add]
  ring

theorem lid_ge {C v : ℝ} (hx : ∀ r, nativeProjection s ℓ α (σ+φ) r ≤ C)
    (hz : z ∈ lid s ℓ α σ v) : v*cos φ-C ≤ proj (-φ) z := by
  apply hull_ge hz
  rintro _ ⟨r,rfl⟩
  rw [reflected_proj,proj_chain]
  exact sub_le_sub_left (hx r) _

/-- Every bound concerns the entire geometric sets. A positive
first component also excludes the open rightward sweep of the lid. -/
def Clears (A B : Set Point) : Prop :=
  ∃ φ, 0 < cos φ ∧ ∀ x ∈ A, ∀ z ∈ B, proj (-φ) x ≤ proj (-φ) z

def StrictlyClears (A B : Set Point) : Prop :=
  ∃ φ, 0 < cos φ ∧ ∀ x ∈ A, ∀ z ∈ B, proj (-φ) x < proj (-φ) z

theorem StrictlyClears.weak (h : StrictlyClears A B) : Clears A B := by
  obtain ⟨φ,hc,hm⟩ := h
  exact ⟨φ,hc,fun x hx z hz => (hm x hx z hz).le⟩

theorem Clears.translate (h : Clears A B) {δ : ℝ} (hd : 0 < δ) (hz : z ∈ B) :
    z + (δ, 0) ∉ A := by
  obtain ⟨φ,hc,hm⟩ := h
  intro he
  have h' := hm _ he z hz
  rw [proj_plus] at h'
  have hh : proj (-φ) (δ,0) = cos φ * δ := by simp [proj]
  linarith [mul_pos hc hd]


/-- In the travel frame, σ ranges from the preceding edge to the
following edge at the starting vertex of the original lid. No original
upper edge is strictly between θ and R. -/
structure RunCap (s : Finset ι) (ℓ α : ι → ℝ) (θ R σ : ℝ) : Prop where
  cap : Cap s ℓ α
  cone : ∀ i ∈ s, σ ≤ α i ∧ α i ≤ 2*π+σ
  gap : ∀ i ∈ s, α i < R → α i ≤ θ

theorem RunCap.support (c : RunCap s ℓ α θ R σ)
    (ha : 0 ≤ φ ∧ θ+φ ≤ π/2) (hb : σ+φ ≤ R) {v : ℝ}
    (hz : z ∈ lid s ℓ α σ v) :
    proj (-φ) (chain s ℓ α α R)+v*cos φ ≤ proj (-φ) z := by
  have hm : ∀ r, nativeProjection s ℓ α (σ+φ) r ≤ stripProjection s ℓ α α φ R := by
    intro r
    apply cap_comparison c.cap _ hb _ _ r
    · intro i hi
      linarith [(c.cone i hi).2,ha.1]
    · intro i hi hir
      exact ⟨add_nonneg ha.1 (c.cap.angle i hi).1,
        by linarith [ha.2,c.gap i hi hir,pi_pos]⟩
    · intro i hi hir
      exact ⟨by linarith [(c.cone i hi).1,(c.cap.angle i hi).1],
        by linarith [ha.2,c.gap i hi (hir.trans_le hb)]⟩
  rw [loss_chain]
  linarith only [lid_ge hm hz]

def triangle (a b c : Point) := convexHull ℝ ({a,b,c} : Set Point)

theorem tri_le {d C : ℝ} {c x : Point} (hx : x ∈ triangle a b c)
    (ha : proj d a ≤ C) (hb : proj d b ≤ C) (hc : proj d c ≤ C) :
    proj d x ≤ C := by
  apply hull_le hx
  intro y hy
  simp only [mem_insert_iff,mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

theorem tri_lt {d C : ℝ} {c x : Point} (hx : x ∈ triangle a b c)
    (ha : proj d a < C) (hb : proj d b < C) (hc : proj d c < C) :
    proj d x < C := by
  apply lt_of_le_of_lt _ (max_lt ha (max_lt hb hc))
  exact tri_le hx (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

def bottomTriangle (a : Point) (h p θ q₁ q₂ : ℝ) :=
  triangle (a + frame θ (U h p) 0) (a + frame θ p q₁) (a + frame θ p q₂)

/-- The tilted separator for the entire unmarked triangle against the
entire reflected lid. For p ≤ P use the horizontal bound instead. -/
theorem tilted_separator (hh : 0 < h) (c : RunCap s ℓ α θ R σ)
    (r : Run P p L θ R) (hp : P < p) (hs : σ ≤ θ) {q₁ q₂ : ℝ}
    (h₁ : leftSupport P p L θ q₁) (h₂ : leftSupport P p L θ q₂) :
    StrictlyClears (bottomTriangle (chain s ℓ α α R) h p θ q₁ q₂)
      (lid s ℓ α σ (U h P)) := by
  obtain ⟨φ,hf⟩ := r.separator hh hp hs
  refine ⟨φ, cos_pos_of_mem_Ioo ⟨by linarith [hf.angle.1,pi_pos],
    by linarith [hf.angle.2,r.start,r.left]⟩, ?_⟩
  intro x hx z hz
  apply lt_of_lt_of_le _ (c.support hf.angle hf.reaches hz)
  apply tri_lt hx
  · rw [proj_plus,frame_tilt,zero_mul,sub_zero]
    exact add_lt_add_right hf.tip _
  · rw [proj_plus,frame_tilt]
    exact add_lt_add_right (hf.lower _ h₁) _
  · rw [proj_plus,frame_tilt]
    exact add_lt_add_right (hf.lower _ h₂) _



/- The first coordinate in this frame is measured from a₀. The start
of edge i is the sum of all preceding edges, native through θ and
developed thereafter, plus the native offset at the root of the fan. -/
def fanStart (s : Finset ι) (ℓ α γ : ι → ℝ) (θ u r : ℝ) :=
  chain s ℓ α γ r + frame θ u 0

def fanTriangle (s : Finset ι) (ℓ α γ : ι → ℝ) (θ u : ℝ) (j : ι) (b : Point) :=
  let x := fanStart s ℓ α γ θ u (α j)
  triangle x (x + frame (γ j) 0 (ℓ j)) b

theorem start_below {u v r : ℝ} (h : LidBound s ℓ α γ θ σ u v φ r)
    (hz : z ∈ lid s ℓ α σ v) :
    proj (-φ) (fanStart s ℓ α γ θ u r) ≤ proj (-φ) z := by
  unfold fanStart
  rw [proj_plus,loss_chain,frame_tilt,zero_mul,sub_zero]
  linarith only [lid_ge h hz]

theorem lid_forward {v : ℝ} (c : Cap s ℓ α)
    (cone : ∀ i ∈ s, σ ≤ α i ∧ α i ≤ 2*π+σ)
    (hz : z ∈ lid s ℓ α σ v) : v ≤ z.1 := by
  have hb : ∀ r, nativeProjection s ℓ α (σ+0) r ≤
      stripProjection s ℓ α α 0 (σ+0) := by
    intro r
    refine cap_comparison c ?_ le_rfl ?_ ?_ r
    · intro i hi
      linarith [(cone i hi).2]
    · intro i hi hlt
      exfalso
      linarith [(cone i hi).1]
    · intro i hi hlt
      exfalso
      linarith [(cone i hi).1]
  have he : stripProjection s ℓ α α 0 (σ+0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [ite_eq_right (show ¬ α i < σ+0 by linarith [(cone i hi).1])]
  have hle := lid_ge hb hz
  rw [he] at hle
  simpa [proj] using hle

/-- The common pivot is on the negative side of every incident upper
edge, and has strictly smaller first coordinate than the root tip. -/
structure Pivot (s : Finset ι) (ℓ α γ : ι → ℝ) (θ u v : ℝ) (j : ι) (b : Point) : Prop where
  back : b.1 < v
  edge : ∀ k ∈ s, θ < α k → α k ≤ α j →
    proj (γ k) b < proj (γ k) (fanStart s ℓ α γ θ u (α k))

/-- With a marked fan root, the separating direction can be chosen
simultaneously for the closed fan triangle and the closed lid. There
is strict separation at the pivot, so interiors are disjoint. -/
theorem fan_separator {j : ι} (hh : 0 < h) (hp : p ≤ P)
    (c : Cap s ℓ α) (f : LidFan s α γ θ σ j)
    (k : Pivot s ℓ α γ θ (U h p) (U h P) j b) :
    ∃ φ, 0 < cos φ ∧ ∀ z ∈ lid s ℓ α σ (U h P),
      proj (-φ) b < proj (-φ) z ∧ ∀ x ∈ fanTriangle s ℓ α γ θ (U h p) j b,
        proj (-φ) x ≤ proj (-φ) z := by
  obtain ⟨φ,h0,hQ,hj,hx,hs⟩ :=
    lid_separator c f ⟨(offset_pos hh p).le,offset_mono hh hp⟩
  refine ⟨φ,cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hQ⟩,?_⟩
  intro z hz
  have he := start_below hx hz
  have hb : proj (-φ) b < proj (-φ) z := by
    rcases hs with h | ⟨i,hi,ht,hij,heq,hs⟩
    · rw [h]
      simpa [proj] using (k.back.trans_le (lid_forward c f.cone hz))
    · have hr := k.edge i hi ht hij
      rw [show γ i = -φ by linarith] at hr
      exact hr.trans_le (start_below hs hz)
  refine ⟨hb,?_⟩
  intro x hxf
  refine tri_le hxf he ?_ hb.le
  rw [proj_plus,frame_tilt,zero_mul,zero_sub,add_comm (γ j) φ]
  linarith only [he,mul_nonneg (c.length j f.edge.1) hj]

theorem fan_clears {j : ι} (hh : 0 < h) (hp : p ≤ P)
    (c : Cap s ℓ α) (f : LidFan s α γ θ σ j)
    (k : Pivot s ℓ α γ θ (U h p) (U h P) j b) :
    Clears (fanTriangle s ℓ α γ θ (U h p) j b) (lid s ℓ α σ (U h P)) := by
  obtain ⟨φ,hc,hs⟩ := fan_separator hh hp c f k
  exact ⟨φ,hc,fun x hx z hz => (hs z hz).2 x hx⟩

/-- The wedge of a wide first triangle that exits its ordinary
region cannot hit any face that passed the directional comparison.
Positions in the local spill formula are relative to the hinge start. -/
theorem spill_clear {X Y x y w v : ℝ} {e : Point} (hc : Clears A B)
    (seg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → e + (t*x,t*y) ∈ B)
    (hy : y < 0) (hY : 0 < Y) (hd : 0 < x*Y-y*X)
    (hw : 0 < w) (ht : w+v ≤ 1) (hp : w*Y+v*y ≤ 0) :
    e + (w*X+v*x,w*Y+v*y) ∉ A := by
  obtain ⟨t,δ,h0,h1,_,hd',hx',hy'⟩ := Cuts.wide_translate hy hY hd hw.le ht hp
  rw [hx',hy',show (t*x+δ,t*y) = ((t*x,t*y) : Point)+(δ,0) by simp,← add_assoc]
  exact hc.translate (hd' hw) (seg t h0 h1)


end Prismatoid.Petals
