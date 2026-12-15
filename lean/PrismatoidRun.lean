import PrismatoidRoof

/-!
An unmarked bottom triangle. Its score need not be bounded by that
of the root. The data below specify a run between two marks, with no
upper normal strictly inside. They imply a single strict separator for
the actual convex hull of the entire bottom edge and its native tip.
-/

noncomputable section

namespace Prismatoid.Native

open Set Real Petals Sectors ArcTest FanMotion Coordinates Development Polygon

variable {B : Set Point} {s : Finset ℝ} {ℓ : ℝ → ℝ}
variable {x h L R σ : ℝ} {a b : Point}

structure BetweenMarks (B : Set Point) (s : Finset ℝ) (ℓ : ℝ → ℝ) (L x R : ℝ) : Prop where
  cap : Cycle s ℓ
  compact : IsCompact B
  base : B.Nonempty
  start : 0 ≤ L
  stop : R ≤ 2*π
  left : L < x
  right : x < R
  width : R-L < π
  gap : ∀ i ∈ s, i < R → i ≤ L
  first : score B (body s ℓ) 0 ≤ score B (body s ℓ) L
  last : score B (body s ℓ) 0 ≤ score B (body s ℓ) R

theorem BetweenMarks.first_vertex (w : BetweenMarks B s ℓ L x R) :
    Supports (body s ℓ) L (before s ℓ R) := by
  rw [← after_eq_before (w.left.trans w.right) w.gap]
  exact (w.cap.outgoing ⟨w.start,(w.left.trans w.right).trans_le w.stop⟩).1

theorem BetweenMarks.end_vertex (w : BetweenMarks B s ℓ L x R) :
    Supports (body s ℓ) R (before s ℓ R) :=
  w.cap.exposed ⟨w.start.trans (w.left.trans w.right).le,w.stop⟩

theorem BetweenMarks.exposed (w : BetweenMarks B s ℓ L x R) :
    Supports (body s ℓ) x (before s ℓ R) :=
  exposed_between w.first_vertex w.end_vertex (w.left.trans w.right) w.width
    ⟨w.left.le,w.right.le⟩

theorem BetweenMarks.only (w : BetweenMarks B s ℓ L x R) (ha : Supports (body s ℓ) x a) :
    a = before s ℓ R := by
  have hs : x ∈ Ioc 0 (2*π) := ⟨w.start.trans_lt w.left,w.right.le.trans w.stop⟩
  have hn : x ∉ s := fun h => w.left.not_ge (w.gap x h w.right)
  exact (w.cap.unique hs hn ha).trans (w.cap.unique hs hn w.exposed).symm

theorem BetweenMarks.bounds (w : BetweenMarks B s ℓ L x R) (hb : b ∈ B) :
    score B (body s ℓ) 0 ≤ proj L (before s ℓ R-b) ∧
    score B (body s ℓ) 0 ≤ proj R (before s ℓ R-b) := by
  rw [proj_sub,proj_sub]
  constructor
  · apply w.first.trans
    rw [score,support_eq w.first_vertex]
    exact sub_le_sub_left (support_ge w.compact hb L) _
  · apply w.last.trans
    rw [score,support_eq w.end_vertex]
    exact sub_le_sub_left (support_ge w.compact hb R) _

theorem BetweenMarks.nonnegative (w : BetweenMarks B s ℓ L x R)
    (hg : 0 ≤ score B (body s ℓ) 0) :
    score B (body s ℓ) 0 ≤ score B (body s ℓ) x := by
  obtain ⟨b,hb⟩ := support_exists w.compact w.base x
  obtain ⟨h₁,h₂⟩ := w.bounds hb.1
  rw [proj_gap] at h₁ h₂
  have hh := Prescribed.lower_interpolate _ _ _ _ _ _ w.left w.right w.width hg h₁ h₂
  rw [score_eq hb w.exposed,difference,← proj_sub,proj_gap]
  exact hh.1

theorem BetweenMarks.endpoint (w : BetweenMarks B s ℓ L x R) (hb : Supports B x b) :
    ∃ q, b = before s ℓ R + frame x (-score B (body s ℓ) x) q ∧
      leftSupport (-score B (body s ℓ) 0) (-score B (body s ℓ) x) L x q ∧
      rightSupport (-score B (body s ℓ) 0) (-score B (body s ℓ) x) x R q := by
  let q := tangent x (b-before s ℓ R)
  have he : b = before s ℓ R + frame x (-score B (body s ℓ) x) q := by
    unfold q
    rw [score_eq hb w.exposed,difference,neg_sub,← proj_sub,point_frame]
    abel
  have ht : before s ℓ R - b = -(frame x (-score B (body s ℓ) x) q) := by
    conv => lhs; rw [he]
    abel
  obtain ⟨h₁,h₂⟩ := w.bounds hb.1
  rw [ht,← zero_sub,proj_sub,show proj L 0 = 0 by simp [proj],frame_proj,
    show L-x = -(x-L) by ring,cos_neg,sin_neg] at h₁
  rw [ht,← zero_sub,proj_sub,show proj R 0 = 0 by simp [proj],frame_proj] at h₂
  exact ⟨q,he,by unfold leftSupport; linarith,by unfold rightSupport; linarith⟩

theorem offset_U (h g : ℝ) : offset h g = U h (-g) := by
  simp [offset,H,U,sub_eq_add_neg]

theorem BetweenMarks.clear (w : BetweenMarks B s ℓ L x R) (hh : 0 < h)
    (hc : ∀ i ∈ s, σ ≤ i ∧ i ≤ 2*π+σ)
    (hn : x < π/2) (hs : σ ≤ x)
    (hp : score B (body s ℓ) x < score B (body s ℓ) 0) :
    StrictlyClears (face B (body s ℓ) h x) (lid s ℓ id σ (rootOffset B (body s ℓ) h)) := by
  obtain ⟨b,hb⟩ := support_exists w.compact w.base x
  obtain ⟨q,_,h₁,h₂⟩ := w.endpoint hb
  have hu : Run (-score B (body s ℓ) 0) (-score B (body s ℓ) x) L x R :=
    ⟨w.start,w.left,w.right,w.width,hn,q,h₁,h₂⟩
  have hw : RunCap s ℓ id x R σ := ⟨w.cap.cap,hc,fun i hi hi' => (w.gap i hi hi').trans w.left.le⟩
  obtain ⟨φ,hf⟩ := hu.separator hh (neg_lt_neg hp) hs
  refine ⟨φ,cos_pos_of_mem_Ioo ⟨by linarith [hf.angle.1,pi_pos],
    by linarith [hf.angle.2,w.start,w.left]⟩,?_⟩
  intro p hp' z hz
  apply lt_of_lt_of_le _ (hw.support hf.angle hf.reaches hz)
  obtain ⟨b',a,hb',ha,u,t,hu',ht,he,rfl⟩ := mem_face.mp hp'
  obtain ⟨q',he',hl,_⟩ := w.endpoint hb'
  rw [w.only ha,he',top,proj_linear,proj_plus,proj_plus,frame_tilt,frame_tilt,
    rootOffset,offset_U,offset_U,zero_mul,sub_zero]
  change _ < proj (-φ) (before s ℓ R) + _
  let a₁ := hf.lower _ hl
  rcases hu'.eq_or_lt with hu' | hu'
  · rw [← hu',show t = 1 by linarith,zero_mul,zero_add,one_mul]
    exact add_lt_add_right hf.tip _
  linarith only [mul_lt_mul_of_pos_left a₁ hu',mul_le_mul_of_nonneg_left hf.tip.le ht,
    congrArg (fun z => z * (proj (-φ) (before s ℓ R)+U h (-score B (body s ℓ) 0)*cos φ)) he]

end Prismatoid.Native

