import PrismatoidBloomTravelRoll
import PrismatoidBloomOuter

/-!
Swing the lid into its carrier plane. Reversing the vertical
coordinate makes this the reverse of a swing about a base edge.
Below, the endpoint formula identifies that motion with the
reflected lid used in the static net.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events FanChain Native

def flipHeight (h : ℝ) (q : Space) : Space := (q.1,h-q.2)

theorem flipHeight_involutive (h : ℝ) (p : Space) : flipHeight h (flipHeight h p) = p := by
  ext <;> simp [flipHeight]

theorem flipHeight_rigid (h : ℝ) (p q : Space) :
    square (flipHeight h p-flipHeight h q) = square (p-q) := by
  simp only [flipHeight,square,Prod.fst_sub,Prod.snd_sub]
  ring

theorem flipHeight_continuous (h : ℝ) : Continuous (flipHeight h) := by
  unfold flipHeight
  fun_prop

theorem H_neg (h g : ℝ) : H h (-g) = H h g := by simp [H]

theorem reflect_relative_frame (σ v x : ℝ) (p a : Point) :
    reflect σ v p - reflect σ v a =
      frame (σ-x) (-proj x (p-a)) (tangent x (p-a)) := by
  let u := proj x (p-a)
  let t := tangent x (p-a)
  have e : p = (a + frame x u 0) + frame x 0 t := by
    have he : frame x u 0 + frame x 0 t = frame x u t := by
      ext <;> simp [frame]
      ring
    rw [add_assoc,he,show frame x u t = p-a from point_frame _ _,add_sub_cancel]
  conv_lhs => rw [e]
  rw [Reflection.reflects_tangent,Reflection.reflects_normal,add_assoc,add_sub_cancel_left]
  ext <;> simp only [frame,Prod.fst_add,Prod.snd_add] <;> ring

theorem twist_relative_frame (a p q : Point) (x y : ℝ) :
    twist a x y p - twist a x y q = frame y (proj x (p-q)) (tangent x (p-q)) := by
  unfold twist
  simp only [add_sub_add_left_eq_sub,proj_sub,tangent_sub]
  ext <;> simp only [frame,Prod.fst_sub,Prod.snd_sub] <;> ring

/-- The inverse planar chart of a carrier takes a reflected lid
point to exactly its position at the end of the swing. -/
theorem lid_in_carrier {h g y γ σ v : ℝ} {b a : Point}
    (_hh : 0 < h) (hs : σ = y+γ)
    (ha : onPlane h g y b (twist b γ y (reflect σ v a)) = lift h a)
    (p : Point) :
    onPlane h g y b (twist b γ y (reflect σ v p)) =
      flipHeight h (onPlane h (-g) y a p) := by
  have e := onPlane_sub (h := h) (x := y) (g := g) (b := b)
    (p := twist b γ y (reflect σ v p)) (q := twist b γ y (reflect σ v a))
  rw [ha,twist_relative_frame,reflect_relative_frame σ v y p a,
    show σ-y = γ by rw [hs]; ring] at e
  simp only [frame_proj,tangent_frame,sub_self,cos_zero,sin_zero,
    mul_one,mul_zero,zero_add,add_zero] at e
  calc
    _ = (onPlane h g y b (twist b γ y (reflect σ v p)) - lift h a) + lift h a := by
      rw [sub_add_cancel]
    _ = _ := by
      rw [e]
      ext <;> simp [flipHeight,lift,onPlane,H_neg,frame] <;> ring

/-- The position in the lid swing, beginning in the original
upper plane at time zero. -/
def lidSwing (h g x : ℝ) (a : Point) (t : ℝ) (p : Point) : Space :=
  flipHeight h (swing h (-g) x (1-t) a p)

theorem lidSwing_initial (h g x : ℝ) (a p : Point) :
    lidSwing h g x a 0 p = lift h p := by
  simp [lidSwing,swing_one,flipHeight,lift]

theorem lidSwing_final (h g x : ℝ) (a p : Point) :
    lidSwing h g x a 1 p = flipHeight h (onPlane h (-g) x a p) := by
  simp [lidSwing,swing_zero]

theorem lidSwing_continuous {h g x : ℝ} (hh : 0 < h) (a : Point) :
    Continuous (fun z : ℝ × Point => lidSwing h g x a z.1 z.2) := by
  have ht : Continuous (fun z : ℝ × Point => (1-z.1,z.2)) := by fun_prop
  have hf := swing_continuous (g := -g) (x := x) (b := a) hh
  change Continuous (flipHeight h ∘ ((fun z : ℝ × Point => swing h (-g) x z.1 a z.2) ∘
    (fun z : ℝ × Point => (1-z.1,z.2))))
  exact (flipHeight_continuous h).comp (hf.comp ht)

theorem lidSwing_rigid {h g x t : ℝ} (hh : 0 < h) (ht : t ∈ Icc (0 : ℝ) 1) (a p q : Point) :
    square (lidSwing h g x a t p-lidSwing h g x a t q) = FanMotion.sq (p-q) := by
  rw [lidSwing,lidSwing,flipHeight_rigid]
  have ht' : 1-t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact swing_rigid hh ht' p q

/-- The lid opens monotonically against a carrier point in the final plane
at or below the original lid height. -/
theorem lidSwing_distance_monotone {h g x : ℝ} {a p : Point} {q : Space}
    (hh : 0 < h) (hp : proj x (p-a) ≤ 0) (hq : q.2 ≤ h)
    (he : proj x (q.1-a) = g*((q.2-h)/h)) :
    MonotoneOn (fun t => square (lidSwing h g x a t p-q)) (Icc 0 1) := by
  let k := (h-q.2)/h
  let L := H h (-g)
  have hn : L ≠ 0 := (H_pos hh _).ne'
  let r := a + frame x (k*L) (tangent x (q.1-a))
  have pr : proj x (r-a) = k*L := by
    simp [r,frame_proj]
  have tr : tangent x (r-a) = tangent x (q.1-a) := by
    simp [r,tangent_frame]
  have step (v : ℝ) : v/L*(k*L) = v*k := by field_simp
  have other : flipHeight h (onPlane h (-g) x a r) = q := by
    change (a + frame x ((-g)/L*proj x (r-a)) (tangent x (r-a)),
      h-h/L*proj x (r-a)) = q
    rw [pr,tr,step,step]
    have hproj : -g*k = proj x (q.1-a) := by rw [he]; unfold k; ring
    rw [hproj,point_frame,add_sub_cancel]
    refine Prod.ext rfl ?_
    change h-h*k = q.2
    dsimp [k]
    field_simp
    ring
  have sign : proj x (p-a) * proj x (r-a) ≤ 0 := by
    rw [pr]
    exact mul_nonpos_of_nonpos_of_nonneg hp
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hq) hh.le) (H_pos hh _).le)
  simp only [← other,lidSwing,flipHeight_rigid]
  exact swing_inclined_distance_monotone hh p r sign

theorem lidSwing_fixed {h g x : ℝ} {t : ℝ} {a p : Point} (hp : proj x (p-a) = 0) :
    lidSwing h g x a t p = lift h p := by
  rw [lidSwing,swing_axis_constant hp]
  simp [flipHeight,lift]

theorem lidSwing_avoids_original {h g x : ℝ} {t : ℝ} {a p : Point}
    (hh : 0 < h) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : Supports A x a) (hp : p ∈ A)
    (hq : lidSwing h g x a t p ∈ hull B A h) : proj x (p-a) = 0 := by
  have hP : proj x (p-a) ≤ 0 := by rw [proj_sub]; exact sub_nonpos.mpr (ha.2 _ hp)
  obtain ⟨b',hb',a',ha',u,v,hu,hv,he,hpos⟩ := mem_hull.mp hq
  have hH : (lidSwing h g x a t p).2 ≤ h := by
    rw [← hpos]
    change u*0+v*h ≤ _
    nlinarith [mul_nonneg hu hh.le,congrArg (· * h) he]
  have hT : 0 < (1-(1-t))*h := by nlinarith [mul_pos ht.1 hh]
  change h - ((1-(1-t))*h /
    H ((1-(1-t))*h) ((1-(1-t))*(-g)+(1-t)) * proj x (p-a)) ≤ h at hH
  rcases hP.eq_or_lt with e | e
  · exact e
  · have hn := mul_neg_of_pos_of_neg (div_pos hT (H_pos hT ((1-(1-t))*(-g)+(1-t)))) e
    linarith

theorem lidSwing_avoids_carrier {h g x : ℝ} {t : ℝ} {a p : Point}
    (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : proj x ((lidSwing h g x a t p).1-a) =
      g * (((lidSwing h g x a t p).2-h)/h)) :
    proj x (p-a) = 0 := by
  let d := (1-(1-t))*h
  let v := (1-(1-t))*(-g)+(1-t)
  let r := proj x (p-a)
  have hd : 0 < d := by unfold d; nlinarith [mul_pos ht.1 hh]
  have hH : H d v ≠ 0 := (H_pos hd _).ne'
  change proj x (a + frame x (v/H d v*r) (tangent x (p-a))-a) = g*((h-d/H d v*r-h)/h) at he
  simp only [add_sub_cancel_left,frame_proj,sub_self,cos_zero,sin_zero,mul_one,mul_zero,add_zero] at he
  have he' := congrArg (fun z => z * H d v * h) he
  field_simp at he'
  have he'' : (1-t)*r*h = 0 := by
    unfold v d at he'
    linear_combination he'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he'').resolve_right hh.ne')).resolve_left
    (sub_pos.mpr ht.2).ne'

theorem lidSwing_end (h g t : ℝ) (a p : Point) :
    lidSwing h g (2*π) a t p = lidSwing h g 0 a t p := by
  have hf : frame (2*π) = frame 0 := by
    funext r s
    simp [frame]
  simp only [lidSwing,swing,onPlane,hf,proj_end,tangent_end]

theorem onPlane_top_equation {h g x : ℝ} {a b p : Point}
    (hh : 0 < h) (ha : proj x (a-b) = g) :
    proj x ((onPlane h g x b p).1-a) = g*(((onPlane h g x b p).2-h)/h) := by
  have hh' := onPlane_equation (g := g) (x := x) (b := b) (p := p) hh
  rw [proj_sub] at hh' ha ⊢
  rw [sub_div,div_self hh.ne',mul_sub,mul_one]
  linarith

end Prismatoid.Bloom

namespace Prismatoid.Plan

open Set Real Solid Petals ArcTest Coordinates Development Events Bloom FanMotion

variable {c : Chart} (w : Plan c) {h g : ℝ} {a : Point}

theorem lid_axis_of_linked {i : FaceId} {p : Space} (hh : 0 < h)
    (ha : Supports c.A w.hingeAngle a) (hi : i ≠ .lid)
    (hp : Linked (c.source h) w.parent p .lid i) :
    proj w.hingeAngle (p.1-a) = 0 := by
  by_contra hn
  have he : ∀ ⦃u v⦄, Linked (c.source h) w.parent p u v → (u = .lid ↔ v = .lid) := by
    intro u v hL
    induction hL with
    | rel u v hL =>
      obtain ⟨_,hR⟩ := hL.1
      cases hR with
      | bottom => exact iff_of_false (by simp) (by simp)
      | start => exact iff_of_false (by simp) (by simp)
      | next => exact iff_of_false (by simp) (by simp)
      | cap =>
        have hM := hL.2
        rw [w.socket_edge hh] at hM
        obtain ⟨q,hq,rfl⟩ := hM
        exact (hn (by
          change proj w.hingeAngle (q-a) = 0
          rw [proj_sub,(ha.2 _ hq.1).antisymm (hq.2 _ ha.1),sub_self])).elim
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hi ((he hp).mp rfl)

def lidPlacement (h g : ℝ) (a : Point) (t : ℝ)
    (still : FaceId → Space → Space) (i : FaceId) (p : Space) : Space := by
  classical
  exact if i = .lid then lidSwing h g w.hingeAngle a t p.1 else still i p

/-- Open the lid against a stationary solid and a completed planar
block on its carrier. Full contacts at the flat endpoint are
controlled by the certified identification of the static net. -/
def lidPhase {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hh : 0 < h) (ha : Supports c.A w.hingeAngle a)
    (E : Point → Space) (hE : Function.Injective E)
    (still : FaceId → Space → Space) (ready : FaceId → Prop) [DecidablePred ready]
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hC : ∀ i, valid i → i ≠ .lid → ContinuousOn (still i) (c.source h i))
    (hStay : ∀ i ≠ .lid, ∀ p ∈ c.source h i,
      still i p = if ready i then E (w.placeMap h i p) else p)
    (hPlane : ∀ q, proj w.hingeAngle ((E q).1-a) = g*(((E q).2-h)/h))
    (hEnd : ∀ p ∈ c.source h .lid,
      lidSwing h g w.hingeAngle a 1 p.1 = E (w.placeMap h .lid p))
    (hStart : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
      (fun i => w.lidPlacement h g a 0 still i.val)) :
    FaceMotion (c := c) h valid R (w.lidPlacement h g a 0 still)
      (w.lidPlacement h g a 1 still) := by
  classical
  have atLid {p : Space} (hp : p ∈ c.source h .lid) : p = lift h p.1 :=
    Prod.ext rfl (layer_mem.mp hp).2
  have stillLid {p : Space} (hp : p ∈ c.source h .lid)
      (he : proj w.hingeAngle (p.1-a) = 0) (t : ℝ) :
      w.lidPlacement h g a t still .lid p = p := by
    simp only [lidPlacement,ite_true,lidSwing_fixed he]
    exact (atLid hp).symm
  have cross (i j : Subtype valid) (hi : i.val = .lid) (hj : j.val ≠ .lid)
      {p q : Space} (hp : p ∈ c.source h i.val) (hq : q ∈ c.source h j.val)
      {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
      (he : w.lidPlacement h g a t still i.val p = w.lidPlacement h g a t still j.val q) :
      ∀ s, w.lidPlacement h g a s still i.val p = w.lidPlacement h g a s still j.val q := by
    have hp' : p ∈ c.source h .lid := hi ▸ hp
    simp only [hi,lidPlacement,ite_true,ite_eq_right hj] at he
    have heq : proj w.hingeAngle (p.1-a) = 0 := by
      rw [hStay j.val hj q hq] at he
      by_cases hq' : ready j.val
      · rw [ite_eq_left hq'] at he
        rcases ht.2.eq_or_lt with e | e
        · rw [e,hEnd p hp'] at he
          have hv : c.valid .lid := hi ▸ hV _ i.property
          have ⟨_,hL⟩ := (w.exact_identification hh hv
            (hV _ j.property) hp' hq (hE he))
          exact w.lid_axis_of_linked hh ha hj hL
        · exact lidSwing_avoids_carrier hh ⟨ht.1,e⟩ (he.symm ▸ hPlane _)
      · rw [ite_eq_right hq'] at he
        exact lidSwing_avoids_original hh ht ha (layer_mem.mp hp').1 (he.symm ▸ hin _ j.property hq)
    have he' := (stillLid hp' heq t).symm.trans (show
      w.lidPlacement h g a t still .lid p = still j.val q from by simp [lidPlacement,he])
    intro s
    rw [hi,stillLid hp' heq s]
    simpa only [lidPlacement,ite_eq_right hj] using he'
  refine { position := fun t i => w.lidPlacement h g a t still i.val
           continuous := ?_
           allowed := ?_
           start := fun _ _ _ => rfl
           finish := fun _ _ _ => rfl
           contacts := ?_ }
  · intro i
    by_cases hi : i.val = .lid
    · simp only [lidPlacement,ite_eq_left hi]
      have hc : Continuous (fun z : ℝ × Space => (z.1,z.2.1)) := by fun_prop
      exact ((lidSwing_continuous (g := g) (x := w.hingeAngle) hh a).comp hc).continuousOn
    · simp only [lidPlacement,ite_eq_right hi]
      exact (hC _ i.property hi).comp continuous_snd.continuousOn (fun _ hz => hz.2)
  · intro t ht
    constructor
    · intro i p hp q hq
      by_cases hi : i.val = .lid
      · simp only [lidPlacement,ite_eq_left hi]
        have hp' : p ∈ c.source h .lid := hi ▸ (show p ∈ c.source h i.val from hp)
        have hq' : q ∈ c.source h .lid := hi ▸ (show q ∈ c.source h i.val from hq)
        rw [lidSwing_rigid hh ht]
        simp only [square,Prod.fst_sub,Prod.snd_sub,(layer_mem.mp hp').2,(layer_mem.mp hq').2,
          sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]
      · simpa only [lidPlacement,ite_eq_right hi] using hStart.1 i p hp q hq
    · intro i j e p hp
      have h0 := hStart.2 i j e p hp
      obtain ⟨_,edge⟩ := hR _ _ e
      have fixed (hx : p ∈ c.source h .lid ∩ c.source h w.socket) (s : ℝ) :
          w.lidPlacement h g a s still .lid p = p := by
        rw [w.socket_edge hh] at hx
        obtain ⟨q,hq,rfl⟩ := hx
        apply stillLid
        · exact layer_mem.mpr ⟨hq.1,rfl⟩
        · change proj w.hingeAngle (q-a) = 0
          rw [proj_sub,(ha.2 _ hq.1).antisymm (hq.2 _ ha.1),sub_self]
      have step {u v : FaceId} {S : Patch} (edge : w.Retain v u S)
          (hx : p ∈ c.source h u ∩ c.source h v)
          (hz : w.lidPlacement h g a 0 still u p = w.lidPlacement h g a 0 still v p) :
          w.lidPlacement h g a t still u p = w.lidPlacement h g a t still v p := by
        cases edge with
        | bottom => simpa [lidPlacement] using hz
        | start => simpa [lidPlacement] using hz
        | next => simpa [lidPlacement] using hz
        | cap =>
          have hn : w.socket ≠ .lid := by unfold socket; split <;> simp
          have hf := fixed ⟨hx.2,hx.1⟩ t
          have h0' := fixed ⟨hx.2,hx.1⟩ 0
          simp only [lidPlacement,ite_true,ite_eq_right hn] at hf h0' hz ⊢
          exact hz.trans (h0'.trans hf.symm)
      exact step edge hp h0
  · intro s hs t ht hst i j p hp q hq he
    rcases ht.1.eq_or_lt with e | e
    · have es : s = t := le_antisymm hst (e ▸ hs.1)
      simpa only [es] using he
    by_cases hi : i.val = .lid
    · by_cases hj : j.val = .lid
      · have ep : p = q := by
          have hd := congrArg (fun r => square
            (w.lidPlacement h g a t still i.val p-r)) he
          simp only [sub_self,lidPlacement,ite_eq_left hi,ite_eq_left hj,
            lidSwing_rigid hh ht] at hd
          have ep : p.1 = q.1 := sub_eq_zero.mp (sq_zero.mp (by
            rw [show square (0 : Space) = 0 by simp [square,FanMotion.sq]] at hd
            exact hd.symm))
          have hp' : p ∈ c.source h .lid := hi ▸ (show p ∈ c.source h i.val from hp)
          have hq' : q ∈ c.source h .lid := hj ▸ (show q ∈ c.source h j.val from hq)
          exact (atLid hp').trans ((congrArg (lift h) ep).trans (atLid hq').symm)
        simp only [lidPlacement,ite_eq_left hi,ite_eq_left hj,ep]
      · exact cross i j hi hj hp hq ⟨e,ht.2⟩ he s
    · by_cases hj : j.val = .lid
      · exact (cross j i hj hi hq hp ⟨e,ht.2⟩ he.symm s).symm
      · simpa only [lidPlacement,ite_eq_right hi,ite_eq_right hj] using he

def blockPlacement (h : ℝ) (E : Point → Space) (ready : FaceId → Prop) (i : FaceId) (p : Space) : Space := by
  classical
  exact if ready i then E (w.placeMap h i p) else p

theorem open_lid {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hh : 0 < h) (ha : Supports c.A w.hingeAngle a)
    (E : Point → Space) (hE : Function.Injective E) (hc : Continuous E)
    (ready : FaceId → Prop) (hNo : ¬ready .lid)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hPlane : ∀ q, proj w.hingeAngle ((E q).1-a) = g*(((E q).2-h)/h))
    (hSocket : ∀ q ∈ c.source h w.socket, E (w.placeMap h w.socket q) = q)
    (hEnd : ∀ p ∈ c.source h .lid,
      lidSwing h g w.hingeAngle a 1 p.1 = E (w.placeMap h .lid p))
    (hStart : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
      (fun i => w.blockPlacement h E ready i.val)) :
    FaceOpening (c := c) (Schedule.single .lid) h valid R (w.blockPlacement h E ready)
      (w.blockPlacement h E (fun i => i = .lid ∨ ready i)) := by
  classical
  let still := w.blockPlacement h E ready
  have hs (i : FaceId) (p : Space) (hp : p ∈ c.source h i) :
      w.lidPlacement h g a 0 still i p = still i p := by
    by_cases hi : i = .lid
    · subst i
      simp only [lidPlacement,ite_true,lidSwing_initial,still,blockPlacement,ite_eq_right hNo]
      exact Prod.ext rfl (layer_mem.mp hp).2.symm
    · simp only [lidPlacement,ite_eq_right hi]
  let motion := w.lidPhase hh ha E hE still ready hV hR hin
    (fun i hv _ => by
      change ContinuousOn (fun p => w.blockPlacement h E ready i p) (c.source h i)
      by_cases hi : ready i
      · simp only [blockPlacement,ite_eq_left hi]
        exact (hc.comp (w.develops hh (hV _ hv)).1.continuous_point).continuousOn
      · simp only [blockPlacement,ite_eq_right hi]
        exact continuous_id.continuousOn)
    (fun _ _ _ _ => rfl) hPlane hEnd
    (admissible_congr hStart (fun i p hp => (hs i.val p hp).symm))
  refine ⟨motion.retarget (fun i p hp => hs i.val p hp) ?_, ?_, ?_⟩
  · intro i p hp
    by_cases hi : i.val = .lid
    · simp only [lidPlacement,blockPlacement,hi,ite_true,true_or]
      exact hEnd p (hi ▸ (show p ∈ c.source h i.val from hp))
    · simp only [lidPlacement,still,blockPlacement,hi,false_or,ite_false]
  · intro i j hr p hp q hq
    have certify (i j : FaceId) (hr : w.parent i j) (hv : valid i)
        (hp : p ∈ c.source h i) (hq : q ∈ c.source h j) :
        MonotoneOn (fun t => square (w.lidPlacement h g a t still i p -
          w.lidPlacement h g a t still j q)) (Icc 0 1) := by
      obtain ⟨_,edge⟩ := hr
      cases edge with
      | bottom => simp [lidPlacement,monotoneOn_const]
      | start => simp [lidPlacement,monotoneOn_const]
      | next => simp [lidPlacement,monotoneOn_const]
      | cap =>
        have hNotLid : w.socket ≠ .lid := by unfold socket; split <;> simp
        have stillSocket : still w.socket p = p := by
          simp only [still,blockPlacement,hSocket p hp,ite_self]
        have plane : proj w.hingeAngle (p.1-a) = g*((p.2-h)/h) := by
          simpa only [hSocket p hp] using hPlane (w.placeMap h w.socket p)
        have height : p.2 ≤ h := by
          obtain ⟨b',_,a',_,u,v,hu,_,he,rfl⟩ := mem_hull.mp (hin _ hv hp)
          change u*0+v*h ≤ _
          nlinarith [mul_nonneg hu hh.le,congrArg (· * h) he]
        have side : proj w.hingeAngle (q.1-a) ≤ 0 := by
          rw [proj_sub]
          exact sub_nonpos.mpr (ha.2 _ (layer_mem.mp hq).1)
        simp only [lidPlacement,ite_eq_right hNotLid,ite_true,stillSocket]
        simp_rw [square_sub_comm p]
        exact lidSwing_distance_monotone hh side height plane
    exact certify i.val j.val (hR _ _ hr) i.property hp hq

  · intro i j hr p hp q hq
    by_cases e : j.val = .lid
    · exact Schedule.moving_of_eq e
    apply Schedule.constant
    intro s _ t _
    change square (w.lidPlacement h g a s still i.val p - w.lidPlacement h g a s still j.val q) =
      square (w.lidPlacement h g a t still i.val p - w.lidPlacement h g a t still j.val q)
    have hni : i.val ≠ .lid := by
      obtain ⟨_, edge⟩ := hR _ _ hr
      exact edge.not_lid
    simp only [lidPlacement,ite_eq_right e,ite_eq_right hni]

end Prismatoid.Plan
