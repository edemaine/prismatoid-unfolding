import PrismatoidMarks
import PrismatoidAngles
import PrismatoidLid

/-!
Connecting the marking, development and separator lemmas. For each
local comparison the origin is a₀. The angles of the cyclic upper
edge list s are in (0,2π], with a shared root recorded at 2π.
The event sets A,B use a one-turn chart containing zero and the gap
being considered. This chart may extend to negative angles.
-/

noncomputable section

namespace Prismatoid.Assembly

open Real Petals Marks

variable {B A s : Finset ℝ} {p ℓ γ : ℝ → ℝ} {b : Point}
variable {q q₁ q₂ h L θ R σ : ℝ}

def afterVertex (s : Finset ℝ) (ℓ : ℝ → ℝ) (θ : ℝ) : Point :=
  ∑ i ∈ s, if i ≤ θ then frame i 0 (ℓ i) else 0

theorem same_vertex (hl : L ≤ θ) (hr : θ < R)
    (hg : ∀ z ∈ s, z < R → z ≤ L) :
    afterVertex s ℓ θ = chain s ℓ id id R := by
  apply Finset.sum_congr rfl
  intro i hi
  have he : i ≤ θ ↔ i < R := ⟨fun h => h.trans_lt hr,fun h => (hg i hi h).trans hl⟩
  simp [he]

theorem before_support (hg : ∀ z ∈ s, z < R → z ≤ L) (hw : L < R) :
    proj L (chain s ℓ id id L) = proj L (chain s ℓ id id R) := by
  rw [proj_chain,proj_chain]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [id]
  by_cases he : i < L
  · simp [he,he.trans hw]
  by_cases hf : i < R
  · have h : i = L := le_antisymm (hg _ hi hf) (le_of_not_gt he)
    simp [h]
  · simp [he,hf]

/-- These are the base support inequalities in the original coordinates.
For a normal x of B, p x is s_B-s_A and the prefix before x ends
at a supporting vertex of A in that direction. -/
def onBase (B s : Finset ℝ) (p ℓ : ℝ → ℝ) (b : Point) : Prop :=
  ∀ x ∈ B, 0 ≤ x → proj x b ≤ p x + proj x (chain s ℓ id id x)

theorem onBase.first (hb : onBase B s p ℓ b) (h0 : 0 ∈ B)
    (c : Cap s ℓ id) : b.1 ≤ p 0 := by
  have he : chain s ℓ id id 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (not_lt.mpr (c.angle i hi).1)
  have hh := hb _ h0 le_rfl
  rw [he] at hh
  simpa [proj] using hh

theorem onBase.left (hb : onBase B s p ℓ
    (afterVertex s ℓ θ + frame θ (p θ) q))
    (hL : L ∈ B) (h0 : 0 ≤ L) (hl : L < θ) (hr : θ < R)
    (hg : ∀ z ∈ s, z < R → z ≤ L) (hmax : p L ≤ p 0) :
    leftSupport (p 0) (p θ) L θ q := by
  have hh := hb _ hL h0
  rw [proj_plus,same_vertex hl.le hr hg,before_support hg (hl.trans hr),frame_proj,
    show L-θ = -(θ-L) by ring,cos_neg,sin_neg] at hh
  unfold leftSupport
  linarith

theorem onBase.right (hb : onBase B s p ℓ
    (afterVertex s ℓ θ + frame θ (p θ) q))
    (hR : R ∈ B) (h0 : 0 ≤ L) (hl : L < θ) (hr : θ < R)
    (hg : ∀ z ∈ s, z < R → z ≤ L) (hmax : p R ≤ p 0) :
    rightSupport (p 0) (p θ) θ R q := by
  have hh := hb _ hR (by linarith)
  rw [proj_plus,same_vertex hl.le hr hg,frame_proj] at hh
  unfold rightSupport
  linarith

theorem native_x (c : Cap s ℓ id) (hθ : θ ≤ π) : (afterVertex s ℓ θ).1 ≤ 0 := by
  unfold afterVertex
  rw [Prod.fst_sum]
  apply Finset.sum_nonpos
  intro i hi
  split
  · next h =>
    have hs := sin_nonneg_of_nonneg_of_le_pi (c.angle i hi).1 (show id i ≤ π from h.trans hθ)
    simpa [frame] using neg_nonpos.mpr (mul_nonneg (c.length i hi) hs)
  · exact le_rfl

theorem offset_strict (hh : 0 < h) (hp : p θ ≤ p 0) (hθ : 0 < θ) (hπ : θ ≤ π) :
    U h (p θ)*cos θ < U h (p 0) := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ hθ
  rw [cos_zero] at hc
  exact lt_of_lt_of_le ((mul_lt_mul_of_pos_left hc (offset_pos hh _)).trans_eq (mul_one _))
    (offset_mono hh hp)

/-- A non-root native triangle in the near quadrant. The unmarked-edge
case starts from the two ordinary bottom endpoints and an enclosing gap
of upper normals. The two marked witnesses, projection bounds and
tilted separating line are all obtained inside the proof. -/
theorem bottom_clear (hh : 0 < h) (m : Choice B A p 0) (c : Cap s ℓ id)
    (hc : ∀ i ∈ s, σ ≤ i ∧ i ≤ 2*π+σ)
    (he : θ ∈ B) (hθ : 0 < θ) (hn : θ < π/2) (hs : σ ≤ θ)
    {a d : ℝ} (ha : a ∈ A) (hd : d ∈ A) (hw : d-a < π)
    (hl : a < θ) (hr : θ < d) (hg : ∀ z ∈ A, a < z → d ≤ z)
    (hsA : ∀ z ∈ s, z < d → z ∈ A)
    (hb₁ : onBase B s p ℓ (afterVertex s ℓ θ + frame θ (p θ) q₁))
    (hb₂ : onBase B s p ℓ (afterVertex s ℓ θ + frame θ (p θ) q₂)) :
    StrictlyClears (bottomTriangle (afterVertex s ℓ θ) h (p θ) θ q₁ q₂)
      (lid s ℓ id σ (U h (p 0))) := by
  rcases le_or_gt (p θ) (p 0) with hp | hp
  · refine ⟨0,by simp,?_⟩
    intro x hx z hz
    have hπ : θ ≤ π := by linarith [pi_pos]
    have ht := add_lt_add_of_le_of_lt (native_x c hπ) (offset_strict hh hp hθ hπ)
    have hu : p 0 < U h (p 0) := by
      unfold U
      exact lt_add_of_pos_left _ (Real.sqrt_pos.mpr (by positivity))
    have hz' := lid_forward c hc hz
    have h1 := (hb₁.first m.root.1 c).trans_lt (hu.trans_le hz')
    have h2 := (hb₂.first m.root.1 c).trans_lt (hu.trans_le hz')
    apply tri_lt hx
    · rw [zero_add] at ht
      simpa [proj,frame] using ht.trans_le hz'
    · simpa [proj] using h1
    · simpa [proj] using h2
  obtain ⟨L,R,hL,hR,h0,hx,hy,hW,hpL,hpR,hgap⟩ :=
    marks_in_frame m hθ ha hd hw hg he hl hr hp
  have hrd : R ≤ d := by
    by_contra! h
    linarith [hgap _ hd h]
  have hhg : ∀ z ∈ s, z < R → z ≤ L :=
    fun z hz hz' => hgap z (hsA z hz (hz'.trans_le hrd)) hz'
  have h1 := hb₁.left hL.1 h0 hx hy hhg hpL
  have h2 := hb₂.left hL.1 h0 hx hy hhg hpL
  have h3 := hb₁.right hR.1 h0 hx hy hhg hpR
  have r : Run (p 0) (p θ) L θ R := ⟨h0,hx,hy,hW,hn,q₁,h1,h3⟩
  have rc : RunCap s ℓ id θ R σ := ⟨c,hc,fun z hz hz' => (hhg z hz hz').trans hx.le⟩
  rw [same_vertex hx.le hy hhg]
  exact tilted_separator hh rc r hp hs h1 h2


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {f : Angles.Fan V} {j : ℝ}

/-- An initial part of a developed fan in the frame used for
the lid comparison. Angles on the cap up to the bottom root
are copied unchanged. Every subsequent upper edge through j
is an event of the fan. -/
structure Prefix (s : Finset ℝ) (γ : ℝ → ℝ) (θ σ j : ℝ) (f : Angles.Fan V) : Prop where
  root : f.x 0 = θ
  edge : j ∈ s ∧ θ < j ∧ j ≤ θ + π/2
  near : 0 ≤ θ ∧ θ < π/2
  cone : ∀ i ∈ s, σ ≤ i ∧ i ≤ 2*π+σ
  before : ∀ i ∈ s, i ≤ θ → γ i = i
  developed : ∀ i ∈ s, θ < i → i ≤ j →
    ∃ k : ℕ, 0 < k ∧ k ≤ f.n ∧ f.x k = i ∧ f.ψ k = γ i
  hinge : σ ≤ 2*θ ∨ σ = f.x 1 + f.ψ 1

theorem Prefix.angle_bounds (u : Prefix s γ θ σ j f) {i : ℝ}
    (hi : i ∈ s) (hl : θ < i) (hr : i ≤ j) :
    2*θ-i < γ i ∧ γ i < i ∧ σ ≤ i+γ i := by
  obtain ⟨k,h0,hk,hx,he⟩ := u.developed i hi hl hr
  obtain ⟨ha,hb⟩ := f.contraction h0 hk
  rw [f.root,u.root,hx,he] at ha hb
  refine ⟨by linarith,by linarith,?_⟩
  rcases u.hinge with hs | hs
  · linarith
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k from h0) with h | h
  · rw [hs,h,hx,he]
  · linarith [(f.contraction h hk).1]

theorem Prefix.spread (u : Prefix s γ θ σ j f) {i z : ℝ}
    (hi : i ∈ s) (hl : θ < i) (hr : i ≤ j)
    (hz : z ∈ s) (hl' : θ < z) (hr' : z ≤ j) :
    γ i - γ z < π/2 := by
  obtain ⟨k,_,hk,hx,he⟩ := u.developed i hi hl hr
  obtain ⟨m,_,hm,hy,hd⟩ := u.developed z hz hl' hr'
  have hj := u.edge.2.2
  rcases lt_trichotomy k m with h | h | h
  · linarith [(f.contraction h hm).1]
  · rw [h] at he
    linarith [pi_pos]
  · linarith [(f.contraction h hk).2]

theorem Prefix.toLidFan (u : Prefix s γ θ σ j f) :
    LidFan s id γ θ σ j := by
  refine ⟨u.near,u.edge,u.cone,u.before,?_,?_⟩
  · intro i hi hl hr
    obtain ⟨ha,hb,hc⟩ := u.angle_bounds hi hl hr
    exact ⟨ha,hb.le,hc⟩
  · intro i hi hl hr z hz hl' hr'
    exact (u.spread hi hl hr hz hl' hr').le

theorem proj_own (x u v : ℝ) : proj x (frame x u v) = u := by simp [frame_proj]

/-- The fan root is adjacent to an upper triangle. Subtract the
pivot from each initial upper endpoint in the local frame of the
edge. Its normal component is the positive altitude, and the
tangential component can be arbitrary. -/
theorem fan_clear (hh : 0 < h) (m : Choice B A p 0) (c : Cap s ℓ id)
    (u : Prefix s γ θ σ j f) (ht : θ ∈ B)
    {i : ℝ} (he : i ∈ A) (hn : i ∉ B) (hadj : neighbor B A θ i)
    (hb : b.1 ≤ p 0)
    (hrib : ∀ k ∈ s, θ < k → k ≤ j → ∃ q : ℝ,
      fanStart s ℓ id γ θ (U h (p θ)) k = b + frame (γ k) (√(h^2+p k^2)) q) :
    ∃ φ, 0 < cos φ ∧ ∀ z ∈ lid s ℓ id σ (U h (p 0)),
      proj (-φ) b < proj (-φ) z ∧ ∀ x ∈ fanTriangle s ℓ id γ θ (U h (p θ)) j b,
        proj (-φ) x ≤ proj (-φ) z := by
  have hmax := m.bottom θ (fan_root ht he hn hadj)
  apply fan_separator hh hmax c u.toLidFan
  constructor
  · exact hb.trans_lt (lt_add_of_pos_left _ (Real.sqrt_pos.mpr (by positivity)))
  · intro k hk hl hr
    obtain ⟨q,hq⟩ := hrib k hk hl hr
    simp only [id,hq,proj_plus,proj_own]
    exact lt_add_of_pos_right _ (Real.sqrt_pos.mpr (by positivity))

end Prismatoid.Assembly
