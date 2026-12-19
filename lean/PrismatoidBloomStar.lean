import PrismatoidBloomCompose
import PrismatoidBloomSwing

/-!
A complete motion when each lateral patch is a single native
face and there is no polygonal lid. This is the arrangement of
the base and side triangles of a pyramid.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals ArcTest Native

variable {n : ℕ} {B A : Set Point} {h : ℝ}

/-- A separate unit interpolation interval for each face. -/
def clock (i : Fin n) (t : ℝ) := min 1 (max 0 ((n : ℝ)*t-(i.val : ℝ)))

theorem clock_range (i : Fin n) (t : ℝ) : clock i t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clock_continuous (i : Fin n) : Continuous (clock i) := by
  unfold clock
  fun_prop

theorem clock_initial (i : Fin n) : clock i 0 = 0 := by
  have hi : 0 ≤ (i.val : ℝ) := by positivity
  simp [clock,hi,zero_le_one]

theorem clock_final (i : Fin n) : clock i 1 = 1 := by
  have e : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  unfold clock
  apply min_eq_left
  exact le_max_of_le_right (by linarith)

theorem clock_monotone (i : Fin n) : Monotone (clock i) := by
  intro s t ht
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right
    (mul_le_mul_of_nonneg_left ht (by positivity)) _))

theorem clock_open {i : Fin n} {t : ℝ} (ht : clock i t ∈ Ioo (0 : ℝ) 1) :
    (i.val : ℝ) < (n : ℝ)*t ∧ (n : ℝ)*t < (i.val : ℝ)+1 := by
  have he : clock i t = (n : ℝ)*t-(i.val : ℝ) := by
    unfold clock at ht ⊢
    rcases le_or_gt 1 (max 0 ((n : ℝ)*t-(i.val : ℝ))) with e | e
    · rw [min_eq_left e] at ht
      exact ((lt_irrefl _ ht.2).elim)
    · rw [min_eq_right e.le] at ht ⊢
      apply max_eq_right
      rcases le_or_gt 0 ((n : ℝ)*t-(i.val : ℝ)) with e | e
      · exact e
      · exact ((not_lt_of_ge (max_eq_left e.le).le) ht.1).elim
  rw [he] at ht
  constructor <;> linarith [ht.1,ht.2]

theorem clock_one_at_a_time {i j : Fin n} {t : ℝ} (hne : i ≠ j)
    (hi : clock i t ∈ Ioo (0 : ℝ) 1) (hj : clock j t ∈ Ioo (0 : ℝ) 1) : False := by
  obtain ⟨hi₁,hi₂⟩ := clock_open hi
  obtain ⟨hj₁,hj₂⟩ := clock_open hj
  have hn : i.val ≠ j.val := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hn with hn | hn
  · have e : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast hn
    exact hj₁.not_ge (hi₂.le.trans e)
  · have e : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast hn
    exact hi₁.not_ge (hj₂.le.trans e)

variable (B A h)

def starFaces (x : Fin n → ℝ) : Option (Fin n) → Set Space
  | none => layer B 0
  | some i => wall B A h (x i)

def starDevelopment (x : Fin n → ℝ) : Option (Fin n) → Space → Space
  | none => id
  | some i => lift 0 ∘ nativeMap B A h (x i)

variable {m : ℕ} (order : Fin n ↪ Fin m)

def starPlacement (x : Fin n → ℝ) (b : Fin n → Point) (t : ℝ) :
    Option (Fin n) → Space → Space
  | none => id
  | some i => swing h (score B A (x i)) (x i) (clock (order i) t) (b i) ∘ nativeMap B A h (x i)

variable {B A h} {x : Fin n → ℝ} {b a : Fin n → Point}

def starAdmissible (P : Option (Fin n) → Set Space) (F : Option (Fin n) → Space → Space) : Prop :=
  (∀ i, ∀ p ∈ P i, ∀ q ∈ P i, square (F i p - F i q) = square (p-q)) ∧
  (∀ i : Fin n, ∀ p ∈ P none ∩ P (some i), F none p = F (some i) p)

theorem hull_on_base (hh : 0 < h) {p : Space} (hp : p ∈ hull B A h) (hz : p.2 = 0) :
    p.1 ∈ B := by
  obtain ⟨b',hb',a',ha',u,v,hu,hv,hev,rfl⟩ := mem_hull.mp hp
  have e := height_coord (u := u) (v := v) b' a' hh
  rw [hz,zero_div] at e
  simp [← e,show u = 1 by linarith,lift,hb']

theorem star_wall_rigid (hh : 0 < h) (t : ℝ) (i : Fin n)
    {p q : Space} (hp : p ∈ wall B A h (x i)) (hq : q ∈ wall B A h (x i)) :
    square (starPlacement B A h order x b t (some i) p - starPlacement B A h order x b t (some i) q)
      = square (p-q) := by
  simp only [starPlacement,Function.comp_apply]
  rw [swing_rigid hh (clock_range (order i) t)]
  exact native_rigid _ _ hh _ p hp q hq

/-- The whole distance across a base hinge is nondecreasing during the star motion. -/
theorem star_hinge_distance_monotone (hh : 0 < h) (i : Fin n) (hb : Supports B (x i) (b i))
    {p q : Space} (hp : p ∈ wall B A h (x i)) (hq : q ∈ layer B 0) :
    MonotoneOn (fun t => square (starPlacement B A h order x b t (some i) p -
      starPlacement B A h order x b t none q)) (Icc (0 : ℝ) 1) := by
  obtain ⟨z,hz,rfl⟩ := hq
  have movingSide : 0 ≤ proj (x i) (nativeMap B A h (x i) p-b i) := by
    rw [native_relative_projection hh hb hp]
    exact mul_nonneg (div_nonneg (hull_nonnegative hh (in_hull hp)) hh.le) (Development.H_pos hh _).le
  have fixedSide : proj (x i) (z-b i) ≤ 0 := by
    rw [Coordinates.proj_sub,sub_nonpos]
    exact hb.2 _ hz
  intro s hs t ht hst
  exact swing_table_distance_monotone (g := score B A (x i)) hh _ _ movingSide fixedSide
    (clock_range (order i) s) (clock_range (order i) t) (clock_monotone (order i) hst)

theorem star_wall_zero (hh : 0 < h) (i : Fin n) (hb : Supports B (x i) (b i))
    {p : Space} (hp : p ∈ wall B A h (x i)) {t : ℝ} (ht : clock (order i) t = 0) :
    starPlacement B A h order x b t (some i) p = p := by
  simp only [starPlacement,Function.comp_apply,ht,swing_zero]
  exact native_inverse hh hb hp

theorem star_wall_one (i : Fin n) (p : Space) {t : ℝ} (ht : clock (order i) t = 1) :
    starPlacement B A h order x b t (some i) p = lift 0 (nativeMap B A h (x i) p) := by
  simp only [starPlacement,Function.comp_apply,ht,swing_one]

theorem star_wall_fixed (hh : 0 < h) (i : Fin n) (hb : Supports B (x i) (b i))
    {p : Space} (hp : p ∈ wall B A h (x i)) (hz : p.2 = 0) (t : ℝ) :
    starPlacement B A h order x b t (some i) p = p :=
  native_swing_fixed hh hb hp hz _

theorem star_meets_base (hh : 0 < h) (i : Fin n) (hb : Supports B (x i) (b i))
    {p : Space} (hp : p ∈ wall B A h (x i)) {t : ℝ}
    (he : starPlacement B A h order x b t (some i) p ∈ layer B 0) : p.2 = 0 := by
  rcases (clock_range (order i) t).2.eq_or_lt with e | e
  · rw [star_wall_one order i p e] at he
    exact native_swing_over_base hh hb hp (layer_mem.mp he).1
  · exact native_swing_not_land hh e hb hp (layer_mem.mp he).2

theorem star_meets_original (hh : 0 < h) (i : Fin n) (hb : Supports B (x i) (b i))
    (ha : Supports A (x i) (a i)) {p : Space} (hp : p ∈ wall B A h (x i)) {t : ℝ}
    (ht : 0 < clock (order i) t)
    (he : starPlacement B A h order x b t (some i) p ∈ hull B A h) : p.2 = 0 := by
  rcases (clock_range (order i) t).2.eq_or_lt with e | e
  · rw [star_wall_one order i p e] at he
    exact native_swing_over_base hh hb hp (hull_on_base hh he rfl)
  · exact native_swing_original_contact hh ⟨ht,e⟩ hb ha hp he

theorem star_landed_contact (hh : 0 < h) {i j : Fin n} {t : ℝ} {p q : Space}
    (hb : ∀ i, Supports B (x i) (b i)) (hd : normal (x i) ≠ normal (x j))
    (hp : p ∈ wall B A h (x i)) (hq : q ∈ wall B A h (x j))
    (hj : clock (order j) t = 1)
    (he : starPlacement B A h order x b t (some i) p = starPlacement B A h order x b t (some j) q) :
    p.2 = 0 ∧ q.2 = 0 := by
  rw [star_wall_one order j q hj] at he
  have hz : (starPlacement B A h order x b t (some i) p).2 = 0 := congrArg Prod.snd he
  rcases (clock_range (order i) t).2.eq_or_lt with e | e
  · have ei := star_wall_one order (B := B) (A := A) (h := h) (x := x) (b := b) i p e
    have ef := congrArg Prod.fst (ei.symm.trans he)
    have hi' := mem_image_of_mem (nativeMap B A h (x i)) hp
    have hj' := mem_image_of_mem (nativeMap B A h (x j)) hq
    rw [native_image B A hh] at hi' hj'
    change nativeMap B A h (x i) p = nativeMap B A h (x j) q at ef
    rw [← ef] at hj'
    have hbase := (Native.separate hh hi' hj' hd).1.1
    exact ⟨native_swing_over_base hh (hb i) hp hbase,
      native_swing_over_base hh (hb j) hq (ef ▸ hbase)⟩
  · have hp' := native_swing_not_land hh e (hb i) hp hz
    rw [star_wall_fixed order hh i (hb i) hp hp' t] at he
    have hbase := (wall_base hh hp hp').1
    have ef : p.1 = nativeMap B A h (x j) q := congrArg Prod.fst he
    exact ⟨hp',native_swing_over_base hh (hb j) hq (ef ▸ hbase)⟩

theorem star_wall_contacts (hh : 0 < h) (hb : ∀ i, Supports B (x i) (b i))
    (ha : ∀ i, Supports A (x i) (a i)) (hd : Function.Injective (normal ∘ x))
    {i j : Fin n} {p q : Space} (hp : p ∈ wall B A h (x i)) (hq : q ∈ wall B A h (x j))
    {s t : ℝ} (hst : s ≤ t)
    (he : starPlacement B A h order x b t (some i) p = starPlacement B A h order x b t (some j) q) :
    starPlacement B A h order x b s (some i) p = starPlacement B A h order x b s (some j) q := by
  by_cases eq : i = j
  · subst j
    have hr := star_wall_rigid order hh (b := b) t i hp hq
    rw [he,sub_self,show square 0 = 0 by simp [square,FanMotion.sq]] at hr
    rw [sub_eq_zero.mp (square_zero.mp hr.symm)]
  have finish (hp' : p.2 = 0) (hq' : q.2 = 0) :
      starPlacement B A h order x b s (some i) p = starPlacement B A h order x b s (some j) q := by
    rw [star_wall_fixed order hh i (hb i) hp hp' s,star_wall_fixed order hh j (hb j) hq hq' s]
    simpa only [star_wall_fixed order hh i (hb i) hp hp' t,star_wall_fixed order hh j (hb j) hq hq' t] using he
  rcases (clock_range (order i) t).1.eq_or_lt with ei | hi
  · rcases (clock_range (order j) t).1.eq_or_lt with ej | hj
    · have esi := le_antisymm ((clock_monotone (order i) hst).trans_eq ei.symm) (clock_range (order i) s).1
      have esj := le_antisymm ((clock_monotone (order j) hst).trans_eq ej.symm) (clock_range (order j) s).1
      rw [star_wall_zero order hh i (hb i) hp esi,star_wall_zero order hh j (hb j) hq esj]
      simpa only [star_wall_zero order hh i (hb i) hp ei.symm,star_wall_zero order hh j (hb j) hq ej.symm] using he
    · have he' := he
      rw [star_wall_zero order hh i (hb i) hp ei.symm] at he'
      have hz := star_meets_original order hh j (hb j) (ha j) hq hj (he' ▸ in_hull hp)
      rw [star_wall_fixed order hh j (hb j) hq hz t] at he'
      exact finish (he'.symm ▸ hz) hz
  · rcases (clock_range (order j) t).1.eq_or_lt with ej | hj
    · have he' := he
      rw [star_wall_zero order hh j (hb j) hq ej.symm] at he'
      have hz := star_meets_original order hh i (hb i) (ha i) hp hi (he'.symm ▸ in_hull hq)
      rw [star_wall_fixed order hh i (hb i) hp hz t] at he'
      exact finish hz (he' ▸ hz)
    · rcases (clock_range (order j) t).2.eq_or_lt with ej | hj'
      · obtain ⟨hP,hQ⟩ := star_landed_contact order hh hb (fun e => eq (hd e)) hp hq ej he
        exact finish hP hQ
      · rcases (clock_range (order i) t).2.eq_or_lt with ei | hi'
        · obtain ⟨hQ,hP⟩ := star_landed_contact order hh hb (fun e => eq (hd e.symm)) hq hp ei he.symm
          exact finish hP hQ
        · exact (clock_one_at_a_time (fun h => eq (order.injective h)) ⟨hi,hi'⟩ ⟨hj,hj'⟩).elim

/-- Open the native side faces one at a time while the entire
base stays fixed. Coincidences at a positive rotation can occur
only in the fixed base edge of a moving face. -/
def star_motion (order : Fin n ↪ Fin m) (hh : 0 < h) (hb : ∀ i, Supports B (x i) (b i))
    (ha : ∀ i, Supports A (x i) (a i)) (hd : Function.Injective (normal ∘ x)) :
    MotionBetween (starFaces B A h x) (starAdmissible (starFaces B A h x))
      (fun _ => id) (starDevelopment B A h x) where
  position := starPlacement B A h order x b
  continuous i := by
    cases i with
    | none => exact continuous_snd.continuousOn
    | some j =>
      apply Continuous.continuousOn
      have c : Continuous (nativeMap B A h (x j)) := by unfold nativeMap frame; fun_prop
      change Continuous ((fun z : ℝ × Point => swing h (score B A (x j)) (x j) z.1 (b j) z.2) ∘
        fun z : ℝ × Space => (clock (order j) z.1, nativeMap B A h (x j) z.2))
      exact (swing_continuous (g := score B A (x j)) (x := x j) (b := b j) hh).comp
        (((clock_continuous (order j)).comp continuous_fst).prodMk (c.comp continuous_snd))
  allowed t _ := by
    constructor
    · rintro (_ | j) p hp q hq
      · rfl
      · exact star_wall_rigid order hh t j hp hq
    · intro j p hp
      exact (star_wall_fixed order hh j (hb j) hp.2 (layer_mem.mp hp.1).2 t).symm
  start i p hp := by
    cases i with
    | none => rfl
    | some j => exact star_wall_zero order hh j (hb j) hp (clock_initial (order j))
  finish i p _ := by
    cases i with
    | none => rfl
    | some j => exact star_wall_one order j p (clock_final (order j))
  contacts := by
    intro s hs t ht hst
    rintro (_ | i) (_ | j) p hp q hq he
    · exact he
    · change p = starPlacement B A h order x b t (some j) q at he
      have h0 := star_meets_base order hh j (hb j) hq (he ▸ hp)
      change p = starPlacement B A h order x b s (some j) q
      rw [star_wall_fixed order hh j (hb j) hq h0 s]
      simpa only [star_wall_fixed order hh j (hb j) hq h0 t] using he
    · change starPlacement B A h order x b t (some i) p = q at he
      have h0 := star_meets_base order hh i (hb i) hp (he.symm ▸ hq)
      change starPlacement B A h order x b s (some i) p = q
      rw [star_wall_fixed order hh i (hb i) hp h0 s]
      simpa only [star_wall_fixed order hh i (hb i) hp h0 t] using he
    · exact star_wall_contacts order hh hb ha hd hp hq hst he

end Prismatoid.Bloom
