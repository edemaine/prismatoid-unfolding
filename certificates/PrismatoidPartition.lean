import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The tangent-ball proof of the ordered arcs in prismatoid-unfolding.tex.
The two footprints can be arbitrary nonempty compact convex sets in a
real inner product space. A point (c,t) represents (c,t*h). The parameter
L of a ball is its radius times h.
-/

noncomputable section

namespace Prismatoid.Partition

open Set Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Cap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  pts : Set E
  ne : pts.Nonempty
  compact : IsCompact pts
  convex : Convex ℝ pts

def body (B A : Cap E) : Set (E × ℝ) :=
  convexJoin ℝ (B.pts ×ˢ {(0 : ℝ)}) (A.pts ×ˢ {(1 : ℝ)})

def mix (b a : E) (t : ℝ) := (1-t) • b + t • a

variable {B A : Cap E} {p : E} {h L : ℝ} {x y : E × ℝ}

theorem mem_body : x ∈ body B A ↔
    ∃ b ∈ B.pts, ∃ a ∈ A.pts, ∃ t ∈ Icc (0 : ℝ) 1, (mix b a t, t) = x := by
  rw [body, mem_convexJoin]
  constructor
  · rintro ⟨⟨b,r⟩, ⟨hb,(hr : r = 0)⟩, ⟨a,s⟩, ⟨ha,(hs : s = 1)⟩,
      u, t, hu, ht, hut, rfl⟩
    subst r s
    refine ⟨b, hb, a, ha, t, ⟨ht, by linarith⟩, ?_⟩
    rw [show u = 1-t by linarith]
    simp [mix]
  · rintro ⟨b, hb, a, ha, t, ⟨ht, ht'⟩, rfl⟩
    refine ⟨(b,0), ⟨hb, rfl⟩, (a,1), ⟨ha, rfl⟩, 1-t,t,
      sub_nonneg.mpr ht',ht,by ring,?_⟩
    simp [mix]

theorem convex_body (B A : Cap E) : Convex ℝ (body B A) :=
  (B.convex.prod (convex_singleton _)).convexJoin (A.convex.prod (convex_singleton _))

theorem compact_body (B A : Cap E) : IsCompact (body B A) := by
  let F : E × E × ℝ → E × ℝ := fun u => (mix u.1 u.2.1 u.2.2, u.2.2)
  have he : body B A = F '' (B.pts ×ˢ (A.pts ×ˢ Icc (0 : ℝ) 1)) := by
    ext x
    rw [mem_body]
    constructor
    · rintro ⟨b,hb,a,ha,t,ht,rfl⟩
      exact ⟨(b,a,t),⟨hb,ha,ht⟩,rfl⟩
    · rintro ⟨⟨b,a,t⟩,⟨hb,ha,ht⟩,rfl⟩
      exact ⟨b,hb,a,ha,t,ht,rfl⟩
  rw [he]
  exact (B.compact.prod (A.compact.prod isCompact_Icc)).image
    (show Continuous F by unfold F mix; fun_prop)

theorem bottom (A : Cap E) {b : E} (hb : b ∈ B.pts) : (b,(0 : ℝ)) ∈ body B A :=
  subset_convexJoin_left (A.ne.prod (singleton_nonempty 1)) ⟨hb, rfl⟩

theorem top (B : Cap E) {a : E} (ha : a ∈ A.pts) : (a,(1 : ℝ)) ∈ body B A :=
  subset_convexJoin_right (B.ne.prod (singleton_nonempty 0)) ⟨ha, rfl⟩

def energy (h : ℝ) (p : E) (x : E × ℝ) := ‖p-x.1‖^2 + (h*x.2)^2

theorem energy_pos (hh : 0 < h) (hp : p ∉ B.pts) (hx : x ∈ body B A) :
    0 < energy h p x := by
  obtain ⟨b,hb,a,_,t,ht,rfl⟩ := mem_body.mp hx
  by_cases hz : t = 0
  · have hpb : p ≠ b := fun e => hp (e.symm ▸ hb)
    simpa [energy,mix,hz] using sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpb))
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hh.ne' hz))

/-- The ball is empty in its interior and touches the body at x. -/
structure Contact (B A : Cap E) (h : ℝ) (p : E) (L : ℝ) (x : E × ℝ) : Prop where
  mem : x ∈ body B A
  pos : 0 < x.2
  eq : energy h p x = 2*L*x.2
  lower : ∀ y ∈ body B A, 2*L*y.2 ≤ energy h p y

theorem first_contact (A : Cap E) (hh : 0 < h) (hp : p ∉ B.pts) :
    ∃ L x, Contact B A h p L x := by
  obtain ⟨a,ha⟩ := A.ne
  have H := top B ha
  have hc : ContinuousOn (fun x : E × ℝ => x.2 / energy h p x) (body B A) :=
    continuous_snd.continuousOn.div
      (show Continuous (energy h p) by unfold energy; fun_prop).continuousOn
      (fun _ hy => (energy_pos hh hp hy).ne')
  obtain ⟨x,hx,hmax⟩ := (compact_body B A).exists_isMaxOn ⟨_,H⟩ hc
  have hrat : ∀ y ∈ body B A, y.2 * energy h p x ≤ x.2 * energy h p y :=
    fun _ hy => (div_le_div_iff₀ (energy_pos hh hp hy) (energy_pos hh hp hx)).mp (hmax hy)
  have ht : 0 < x.2 := by
    have hr := hrat _ H
    change 1 * _ ≤ _ at hr
    exact pos_of_mul_pos_left (by linarith [energy_pos hh hp hx]) (energy_pos hh hp H).le
  refine ⟨energy h p x / (2*x.2), x, hx, ht, ?_, ?_⟩
  · have hz := div_mul_cancel₀ (energy h p x) (show 2*x.2 ≠ 0 by positivity)
    linarith
  intro y hy
  apply le_of_mul_le_mul_right _ (show 0 < 2*x.2 by positivity)
  rw [show 2 * (energy h p x / (2*x.2)) * y.2 * (2*x.2) =
      2*y.2*((energy h p x / (2*x.2))*(2*x.2)) by ring,
    div_mul_cancel₀ _ (by positivity)]
  linarith [hrat _ hy]

/-- Linear functional with the normal pointing from x to the center. -/
def score (h : ℝ) (p : E) (L : ℝ) (x y : E × ℝ) :=
  ⟪p-x.1, y.1⟫ + (L-h^2*x.2)*y.2

theorem expansion (h : ℝ) (p : E) (L : ℝ) (x y : E × ℝ) (s : ℝ) :
    energy h p ((1-s) • x + s • y) - 2*L*((1-s) • x + s • y).2 =
    energy h p x - 2*L*x.2 + s^2 * (‖y.1-x.1‖^2 + (h*(y.2-x.2))^2)
      - 2*s*(score h p L x y - score h p L x x) := by
  simp only [energy, score, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show p - ((1-s) • x.1 + s • y.1) = (p-x.1) - s • (y.1-x.1) by module,
    norm_sub_sq_real, real_inner_smul_right, inner_sub_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

private theorem infinitesimal {D w : ℝ} (hD : 0 ≤ D)
    (hw : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ s^2 * D - 2*s*w) : w ≤ 0 := by
  by_contra! hp
  let s := min (1 : ℝ) (w/(D+1))
  have hs : 0 < s := lt_min zero_lt_one (div_pos hp (by linarith))
  have he : s * (D+1) ≤ w := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hneg : 0 < s * (2*w-s*D) := mul_pos hs (by linarith)
  linarith [hw s hs (min_le_left _ _)]

theorem Contact.support (c : Contact B A h p L x) (hy : y ∈ body B A) :
    score h p L x y ≤ score h p L x x := by
  apply sub_nonpos.mp
  apply infinitesimal (add_nonneg (sq_nonneg ‖y.1-x.1‖) (sq_nonneg (h*(y.2-x.2))))
  intro s hs hs1
  have hm := (convex_body B A) c.mem hy (sub_nonneg.mpr hs1) hs.le (by ring)
  linarith only [c.lower _ hm, c.eq, expansion h p L x y s]

theorem Contact.unique (hh : 0 < h) {M : ℝ} (c : Contact B A h p L x)
    (d : Contact B A h p M y) : L = M ∧ x = y := by
  have he : L = M := by
    have h1 := le_of_mul_le_mul_right ((c.lower y d.mem).trans_eq d.eq) d.pos
    have h2 := le_of_mul_le_mul_right ((d.lower x c.mem).trans_eq c.eq) c.pos
    linarith
  subst M
  have hq := expansion h p L x y 1
  simp only [sub_self, zero_smul, one_smul, zero_add, one_pow, one_mul] at hq
  have hzero : ‖y.1-x.1‖^2 + (h*(y.2-x.2))^2 = 0 := by
    linarith only [c.eq,d.eq,c.support d.mem,hq,sq_nonneg ‖y.1-x.1‖,sq_nonneg (h*(y.2-x.2))]
  obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hzero
  have h₁ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ha))
  have h₂ := sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hb)).resolve_left hh.ne')
  exact ⟨rfl, Prod.ext h₁.symm h₂.symm⟩

def Supports (C : Cap E) (v b : E) : Prop :=
  b ∈ C.pts ∧ ∀ b' ∈ C.pts, ⟪v, b'⟫ ≤ ⟪v, b⟫

theorem support_exists (B : Cap E) (v : E) : ∃ b, Supports B v b := by
  obtain ⟨b,hb,hm⟩ := B.compact.exists_isMaxOn B.ne
    (show Continuous (fun b => ⟪v,b⟫) from continuous_const.inner continuous_id).continuousOn
  exact ⟨b,hb,fun _ hb' => hm hb'⟩

variable {n b a : E} {d t : ℝ}

theorem supports_smul (hd : 0 < d) :
    Supports B (d • n) b ↔ Supports B n b := by
  simp only [Supports, real_inner_smul_left, mul_le_mul_iff_right₀ hd]

theorem score_mix (h : ℝ) (p : E) (L : ℝ) (x : E × ℝ) (b a : E) (t : ℝ) :
    score h p L x (mix b a t,t) =
      (1-t) * score h p L x (b,0) + t * score h p L x (a,1) := by
  simp only [score, mix, inner_add_right, real_inner_smul_right]
  ring

private theorem weighted {b a w t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hb : b ≤ w) (ha : a ≤ w) (he : w = (1-t)*b+t*a) :
    a = w ∧ (t < 1 → b = w) := by
  constructor
  · by_contra! hn
    have H := mul_pos ht (sub_pos.mpr (ha.lt_of_ne hn))
    linarith only [H, he, mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hb)]
  · intro h
    by_contra! hn
    have H := mul_pos (sub_pos.mpr h) (sub_pos.mpr (hb.lt_of_ne hn))
    linarith only [H, he, mul_nonneg ht.le (sub_nonneg.mpr ha)]

/-- The supporting plane selects a support pair on the original caps.
At the top cap we may choose any matching bottom support point. -/
theorem Contact.pair (c : Contact B A h p L x) :
    ∃ b a, x.1 = mix b a x.2 ∧ x.2 ≤ 1 ∧
      Supports B (p-x.1) b ∧ Supports A (p-x.1) a ∧
      0 ≤ ⟪p-x.1,a⟫ - ⟪p-x.1,b⟫ + (L-h^2*x.2) ∧
      (x.2 < 1 → ⟪p-x.1,a⟫ - ⟪p-x.1,b⟫ + (L-h^2*x.2) = 0) := by
  obtain ⟨b,hb,a,ha,t,ht,he⟩ := mem_body.mp c.mem
  have htx : t = x.2 := congrArg Prod.snd he
  subst t
  have hw := score_mix h p L x b a x.2
  rw [he] at hw
  obtain ⟨hua,hbb⟩ := weighted c.pos ht.2 (c.support (bottom A hb)) (c.support (top B ha)) hw
  have hs : Supports A (p-x.1) a := by
    refine ⟨ha, fun a' ha' => ?_⟩
    have ha'' := (c.support (top B ha')).trans_eq hua.symm
    simp only [score, mul_one, add_le_add_iff_right] at ha''
    exact ha''
  rcases lt_or_eq_of_le ht.2 with hlt | htop
  · specialize hbb hlt
    have hb' : Supports B (p-x.1) b := by
      refine ⟨hb, fun b' hb' => ?_⟩
      simpa [score] using (c.support (bottom A hb')).trans_eq hbb.symm
    have heq := hua.trans hbb.symm
    simp only [score, mul_zero, mul_one] at heq
    exact ⟨b,a,(congrArg Prod.fst he).symm,ht.2,hb',hs,by linarith only [heq],
      fun _ => by linarith only [heq]⟩
  · obtain ⟨b',hb'⟩ := support_exists B (p-x.1)
    have hineq := (c.support (bottom A hb'.1)).trans_eq hua.symm
    simp only [score,mul_zero,mul_one] at hineq
    have hmix := congrArg Prod.fst he
    simp [htop,mix] at hmix
    exact ⟨b',a,by simp [mix,htop,hmix],ht.2,hb',hs,by linarith only [hineq],
      fun hlt => absurd hlt (not_lt_of_ge htop.ge)⟩

def gap (n b a : E) := ⟪n,a⟫ - ⟪n,b⟫

def offset (h g : ℝ) := √(h^2+g^2)-g

private theorem root_pos (hh : 0 < h) (g : ℝ) :
    0 < offset h g ∧ 0 < √(h^2+g^2)+g := by
  have hsq := Real.sq_sqrt (show 0 ≤ h^2+g^2 by positivity)
  have hn := Real.sqrt_nonneg (h^2+g^2)
  unfold offset
  constructor <;> nlinarith [sq_pos_of_pos hh]

private theorem root_factor (hh : 0 < h) (ht : 0 < t) (hd : 0 < d) (g : ℝ) (L : ℝ)
    (he : d^2 + (h*t)^2 = 2*L*t) :
    (0 ≤ d*g+(L-h^2*t) ↔ t*offset h g ≤ d) ∧
    (d*g+(L-h^2*t) = 0 ↔ d = t*offset h g) := by
  let w := d+t*(√(h^2+g^2)+g)
  have hw : 0 < w := add_pos hd (mul_pos ht (root_pos hh g).2)
  have hl : 0 < 2*t := by positivity
  have hf : 2*t*(d*g+(L-h^2*t)) = w*(d-t*offset h g) := by
    unfold w offset
    linarith only [he, congrArg (fun s : ℝ => t^2*s)
      (Real.sq_sqrt (show 0 ≤ h^2+g^2 by positivity))]
  constructor
  · rw [← mul_nonneg_iff_of_pos_left hl, hf, mul_nonneg_iff_of_pos_left hw, sub_nonneg]
  · rw [← mul_eq_zero_iff_left hl.ne', hf, mul_eq_zero_iff_left hw.ne', sub_eq_zero]

/-- An arc point uses a positive fraction t of a native rib, or the
outward ray beginning at its top. The normal n has unit length. -/
structure Arc (B A : Cap E) (h : ℝ) (p n b a : E) (t d : ℝ) : Prop where
  unit : ‖n‖ = 1
  base : Supports B n b
  lid : Supports A n a
  pos : 0 < t
  le : t ≤ 1
  loc : p - mix b a t = d • n
  far : t * offset h (gap n b a) ≤ d
  side : t < 1 → d = t * offset h (gap n b a)

theorem cover (A : Cap E) (hh : 0 < h) (hp : p ∉ B.pts) :
    ∃ n b a t d, Arc B A h p n b a t d := by
  obtain ⟨L,x,c⟩ := first_contact A hh hp
  obtain ⟨b,a,he,ht,hb,ha,hge,heq⟩ := c.pair
  have hne : p-x.1 ≠ 0 := by
    intro hz
    rw [hz,inner_zero_left,inner_zero_left] at hge
    have hE := c.eq
    simp [energy,hz] at hE
    linarith only [hE,mul_nonneg c.pos.le hge,sq_pos_of_pos (mul_pos hh c.pos)]
  let d := ‖p-x.1‖
  have hd : 0 < d := norm_pos_iff.mpr hne
  let n := d⁻¹ • (p-x.1)
  have hu : ‖n‖ = 1 := by
    unfold n
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  have hn : p-x.1 = d • n := by simp [n, smul_smul, mul_inv_cancel₀ hd.ne']
  have hE : d^2 + (h*x.2)^2 = 2*L*x.2 := c.eq
  have hs := root_factor hh c.pos hd (gap n b a) L hE
  rw [hn] at hb ha
  rw [hn,real_inner_smul_left n a d,real_inner_smul_left n b d,← mul_sub] at hge heq
  exact ⟨n,b,a,x.2,d,hu,(supports_smul hd).mp hb,(supports_smul hd).mp ha,
    c.pos,ht,by rw [← he,hn],hs.1.mp hge,fun hlt => hs.2.mp (heq hlt)⟩

theorem Arc.distance (hh : 0 < h) (r : Arc B A h p n b a t d) : 0 < d :=
  (mul_pos r.pos (root_pos hh _).1).trans_le r.far

theorem Arc.outside (hh : 0 < h) (r : Arc B A h p n b a t d) : p ∉ B.pts := by
  intro hp
  have hc := congrArg (fun z : E => ⟪n,z⟫) r.loc
  simp only [mix,inner_sub_right,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,r.unit,one_pow,mul_one] at hc
  have hi := r.far
  unfold offset gap at hi
  have ht := mul_pos r.pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh)
    (sq_nonneg (⟪n,a⟫-⟪n,b⟫))))
  linarith only [hc, ht, hi, r.base.2 p hp]

theorem Arc.contact (hh : 0 < h) (r : Arc B A h p n b a t d) :
    ∃ L, Contact B A h p L (mix b a t,t) := by
  let x := (mix b a t,t)
  let L := (d^2+(h*t)^2)/(2*t)
  have hL : d^2+(h*t)^2 = 2*L*t := by
    have he := div_mul_cancel₀ (d^2+(h*t)^2) (mul_pos (by norm_num : (0:ℝ)<2) r.pos).ne'
    unfold L
    linarith
  have hd := r.distance hh
  have hf := root_factor hh r.pos hd (gap n b a) L hL
  have he : energy h p x = 2*L*x.2 := by
    change ‖p - mix b a t‖^2 + (h*t)^2 = 2*L*t
    rwa [r.loc,norm_smul,Real.norm_eq_abs,abs_of_pos hd,r.unit,mul_one]
  have hB : Supports B (p-x.1) b := by
    change Supports B (p - mix b a t) b
    rw [r.loc, supports_smul hd]
    exact r.base
  have hA : Supports A (p-x.1) a := by
    change Supports A (p - mix b a t) a
    rw [r.loc, supports_smul hd]
    exact r.lid
  have hw : score h p L x (a,1) - score h p L x (b,0) =
      d*gap n b a+(L-h^2*t) := by
    simp only [score,x,r.loc,real_inner_smul_left,gap]
    ring
  have hle : score h p L x (b,0) ≤ score h p L x (a,1) :=
    sub_nonneg.mp (hw.symm ▸ hf.1.mpr r.far)
  have hs : score h p L x x = score h p L x (a,1) := by
    have hmix := score_mix h p L x b a t
    change score h p L x x = _ at hmix
    rcases lt_or_eq_of_le r.le with lt | eq
    · have hx := sub_eq_zero.mp (hw.trans (hf.2.mpr (r.side lt)))
      rw [← hx] at hmix
      linarith only [hmix]
    · simpa only [eq,sub_self, zero_mul, zero_add,one_mul] using hmix
  have hsupp : ∀ y ∈ body B A, score h p L x y ≤ score h p L x x := by
    intro y hy
    obtain ⟨u,hu,v,hv,s,hs',rfl⟩ := mem_body.mp hy
    have hu' : score h p L x (u,0) ≤ score h p L x x := by
      rw [hs]
      exact le_trans (by simpa [score] using hB.2 _ hu) hle
    have hv' : score h p L x (v,1) ≤ score h p L x x := by
      rw [hs]
      exact add_le_add_left (hA.2 _ hv) _
    rw [score_mix]
    linarith only [mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hs'.2),
      mul_le_mul_of_nonneg_left hv' hs'.1]
  refine ⟨L,mem_body.mpr ⟨b,r.base.1,a,r.lid.1,t,⟨r.pos.le,r.le⟩,rfl⟩,r.pos,he,?_⟩
  intro y hy
  have hq := expansion h p L x y 1
  simp only [sub_self, zero_smul, one_smul, zero_add, one_pow, one_mul] at hq
  linarith only [he, hsupp y hy, hq, sq_nonneg ‖y.1-x.1‖, sq_nonneg (h*(y.2-x.2))]

/-- At each point exterior to B, the height, point of contact, horizontal
distance and unit normal are unique. The cap support points themselves
need not be unique when edges are parallel. -/
theorem Arc.unique (hh : 0 < h) {m b' a' : E} {s e : ℝ}
    (r : Arc B A h p n b a t d) (q : Arc B A h p m b' a' s e) :
    t = s ∧ mix b a t = mix b' a' s ∧ d = e ∧ n = m := by
  obtain ⟨L,hL⟩ := r.contact hh
  obtain ⟨M,hM⟩ := q.contact hh
  have hc := (Contact.unique hh hL hM).2
  have ht : t = s := congrArg Prod.snd hc
  have hx : mix b a t = mix b' a' s := congrArg Prod.fst hc
  have hz := r.loc.symm.trans ((congrArg (fun c => p-c) hx).trans q.loc)
  have hde := congrArg norm hz
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (r.distance hh),
    abs_of_pos (q.distance hh),r.unit,q.unit,mul_one] at hde
  refine ⟨ht,hx,hde,?_⟩
  rw [← hde] at hz
  exact smul_right_injective E (r.distance hh).ne' hz

def tip (h : ℝ) (n b a : E) := a + offset h (gap n b a) • n

/-- The segment without its bottom endpoint, followed by the outward ray. -/
def onArc (h : ℝ) (p n b a : E) : Prop :=
  (∃ t ∈ Ioc (0 : ℝ) 1, p = mix b (tip h n b a) t) ∨
  (∃ s : ℝ, 0 ≤ s ∧ p = tip h n b a + s • n)

theorem onArc_iff (hu : ‖n‖ = 1) (hb : Supports B n b) (ha : Supports A n a) :
    onArc h p n b a ↔ ∃ t d, Arc B A h p n b a t d := by
  constructor
  · rintro (⟨t,⟨ht,ht'⟩,rfl⟩ | ⟨s,hs,rfl⟩)
    · refine ⟨t,t * offset h (gap n b a),hu,hb,ha,ht,ht',?_,le_rfl,fun _ => rfl⟩
      unfold mix tip
      module
    · refine ⟨1,offset h (gap n b a)+s,hu,hb,ha,zero_lt_one,le_rfl,?_,by linarith,
        fun hlt => absurd hlt (lt_irrefl 1)⟩
      unfold mix tip
      module
  · rintro ⟨t,d,r⟩
    have he := sub_eq_iff_eq_add.mp r.loc
    rcases lt_or_eq_of_le r.le with hlt | heq
    · refine Or.inl ⟨t,⟨r.pos,r.le⟩,?_⟩
      rw [he,r.side hlt]
      unfold mix tip
      module
    · refine Or.inr ⟨d-t * offset h (gap n b a), sub_nonneg.mpr r.far,?_⟩
      rw [he,heq]
      unfold mix tip
      module

def direction (B A : Cap E) (h : ℝ) (p n : E) : Prop :=
  ‖n‖ = 1 ∧ ∃ b a, Supports B n b ∧ Supports A n a ∧ onArc h p n b a

/-- The support arcs cover exactly the exterior, with a unique normal.
This is independent of the later choices of fans and hinges. -/
theorem ordered_arcs (B A : Cap E) (hh : 0 < h) (p : E) :
    p ∉ B.pts ↔ ∃! n, direction B A h p n := by
  constructor
  · intro hp
    obtain ⟨n,b,a,t,d,r⟩ := cover A hh hp
    refine ⟨n,⟨r.unit,b,a,r.base,r.lid,
      (onArc_iff r.unit r.base r.lid).mpr ⟨t,d,r⟩⟩,?_⟩
    rintro m ⟨hu,b',a',hb,ha,ha'⟩
    obtain ⟨s,e,q⟩ := (onArc_iff hu hb ha).mp ha'
    exact (q.unique hh r).2.2.2
  · rintro ⟨n,⟨hu,b,a,hb,ha,ha'⟩,_⟩
    obtain ⟨t,d,r⟩ := (onArc_iff hu hb ha).mp ha'
    exact r.outside hh

/-! Closed regions and separation by their limiting arcs. A block at
a common normal contains all pairs of exposed points. The choices on
the two sides of a cut share only the limiting support pairs. -/

abbrev Label (E : Type*) := E × E × E

def labels (B A : Cap E) : Set (Label E) :=
  {k | ‖k.1‖ = 1 ∧ Supports B k.1 k.2.1 ∧ Supports A k.1 k.2.2}

def region (h : ℝ) (K : Set (Label E)) : Set E :=
  {p | ∃ k ∈ K, p = k.2.1 ∨ onArc h p k.1 k.2.1 k.2.2}

variable {K J : Set (Label E)}

theorem continuous_tip (h : ℝ) : Continuous (fun k : Label E => tip h k.1 k.2.1 k.2.2) := by
  unfold tip offset gap
  fun_prop

theorem closed_region (h : ℝ) (hc : IsCompact K) (hu : ∀ k ∈ K, ‖k.1‖ = 1) :
    IsClosed (region h K) := by
  let T (k : Label E) := tip h k.1 k.2.1 k.2.2
  have ht : Continuous T := continuous_tip h
  let F (u : Label E × ℝ) := mix u.1.2.1 (T u.1) u.2
  have hf : Continuous F := by unfold F mix; fun_prop
  let M := F '' (K ×ˢ Icc (0 : ℝ) 1)
  have hm : IsClosed M := ((hc.prod isCompact_Icc).image hf).isClosed
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let v (z : K × E) := (z.1.val).1
  let e (z : K × E) := T z.1.val
  let r (z : K × E) := ⟪v z,z.2 - e z⟫
  have hv : Continuous v := by unfold v; fun_prop
  have he : Continuous e := by unfold e; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  let D : Set (K × E) := {z | 0 ≤ r z ∧ z.2 = e z + r z • v z}
  have hd : IsClosed D := (isClosed_le continuous_const hr).inter
    (isClosed_eq continuous_snd (he.add (hr.smul hv)))
  have hj : IsClosed (Prod.snd '' D) := isClosedMap_snd_of_compactSpace _ hd
  suffices region h K = M ∪ Prod.snd '' D by rw [this]; exact hm.union hj
  ext p
  constructor
  · rintro ⟨k,hk,(rfl | ⟨t,ht',rfl⟩ | ⟨s,hs,rfl⟩)⟩
    · exact Or.inl ⟨(k,0),⟨hk,le_rfl,zero_le_one⟩,by simp [F,mix]⟩
    · exact Or.inl ⟨(k,t),⟨hk,ht'.1.le,ht'.2⟩,rfl⟩
    · let z : K × E := (⟨k,hk⟩, T k + s • k.1)
      have hz : r z = s := by
        change ⟪k.1, T k + s • k.1 - T k⟫ = s
        rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hu k hk, one_pow, mul_one]
      exact Or.inr ⟨z, ⟨by rwa [hz], by rw [hz]⟩, rfl⟩
  · rintro (⟨⟨k,t⟩,⟨hk,ht0,ht1⟩,rfl⟩ | ⟨z,hz,rfl⟩)
    · refine ⟨k,hk,?_⟩
      rcases eq_or_lt_of_le ht0 with h0 | h0
      · left
        change 0 = t at h0
        simp [F,mix,← h0]
      · exact Or.inr (Or.inl ⟨t,⟨h0,ht1⟩,rfl⟩)
    · exact ⟨z.1.val,z.1.property,Or.inr (Or.inr ⟨r z,hz.1,hz.2⟩)⟩

theorem region_cover (hh : 0 < h) (hu : K ∪ J = labels B A)
    (hp : p ∉ B.pts) : p ∈ region h K ∪ region h J := by
  obtain ⟨n,⟨hn,b,a,hb,ha,harc⟩,_⟩ := (ordered_arcs B A hh p).mp hp
  have hk : (n,b,a) ∈ K ∪ J := hu.symm ▸ (show (n,b,a) ∈ labels B A from ⟨hn,hb,ha⟩)
  rcases hk with hk | hk
  · exact Or.inl ⟨(n,b,a),hk,Or.inr harc⟩
  · exact Or.inr ⟨(n,b,a),hk,Or.inr harc⟩

/-- Complementary portions are cut in a normal gap or just before or
after a block. If a normal occurs on both sides, at least one of any
two labels there is shared. This includes a block isolated by two cuts. -/
def NoSplit (K J : Set (Label E)) : Prop :=
  ∀ i ∈ K, ∀ j ∈ J, i.1 = j.1 → i ∈ J ∨ j ∈ K

theorem region_meet (hh : 0 < h) (hu : K ∪ J = labels B A) (hs : NoSplit K J)
    (hp : p ∉ B.pts) (hz : p ∈ region h K ∩ region h J) :
    p ∈ region h (K ∩ J) := by
  obtain ⟨⟨i,hi,hpi⟩,⟨j,hj,hpj⟩⟩ := hz
  have hdir (k : Label E) (hk : k ∈ K ∪ J)
      (he : p = k.2.1 ∨ onArc h p k.1 k.2.1 k.2.2) : direction B A h p k.1 := by
    rw [hu] at hk
    have hne : p ≠ k.2.1 := fun e => hp (e.symm ▸ hk.2.1.1)
    exact ⟨hk.1,k.2.1,k.2.2,hk.2.1,hk.2.2,he.resolve_left hne⟩
  have he := ((ordered_arcs B A hh p).mp hp).unique (hdir i (Or.inl hi) hpi)
    (hdir j (Or.inr hj) hpj)
  rcases hs i hi j hj he with h' | h'
  · exact ⟨i,⟨hi,h'⟩,hpi⟩
  · exact ⟨j,⟨h',hj⟩,hpj⟩

/-- A connected set in the exterior, clear of both limiting arcs and
meeting the first region, misses the second region. -/
theorem stays_in_region (hh : 0 < h) (hu : K ∪ J = labels B A) (hs : NoSplit K J)
    (hk : IsCompact K) (hj : IsCompact J) {W : Set E} (hc : IsPreconnected W)
    (hext : ∀ p ∈ W, p ∉ B.pts) (avoid : Disjoint W (region h (K ∩ J)))
    (hstart : (W ∩ region h K).Nonempty) :
    W ⊆ region h K ∧ Disjoint W (region h J) := by
  have hunit := fun (k : Label E) (ha : k ∈ K ∪ J) => (show k ∈ labels B A from hu ▸ ha).1
  have hcov : W ⊆ region h K ∪ region h J := fun _ hp => region_cover hh hu (hext _ hp)
  have hdis : Disjoint W (region h J) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨z,hz,hz'⟩ := isPreconnected_closed_iff.mp hc _ _
      (closed_region h hk (fun k ha => hunit k (Or.inl ha)))
      (closed_region h hj (fun k ha => hunit k (Or.inr ha))) hcov hstart ⟨p,hp,hp'⟩
    exact Set.disjoint_left.mp avoid hz (region_meet hh hu hs (hext _ hz) hz')
  exact ⟨fun _ hp => (hcov hp).resolve_right (Set.disjoint_left.mp hdis hp),hdis⟩

end Prismatoid.Partition
