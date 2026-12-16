import PrismatoidHeight

/-!
# A timetable on the actual hinges

The direction of a parent link is useful during construction. The public
timetable assigns the same interval to both orientations of a hinge.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Solid Euclid

variable {I : Type} {H : SimpleGraph I} {K : Set Spec.Space}

/-- Different unoriented edges have disjoint open time intervals. -/
def Serial (H : SimpleGraph I) (τ : I → I → ℝ × ℝ) : Prop :=
  ∀ i j, H.Adj i j → Window (τ i j) ∧ τ i j = τ j i ∧
    ∀ k l, H.Adj k l → (τ i j).1 < (τ k l).2 → (τ k l).1 < (τ i j).2 →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k)

def Scheduled (D : Spec.EdgeUnfolding K) (τ : Spec.Faces K → Spec.Faces K → ℝ × ℝ) : Prop :=
  ∃ f e, D.IsBlooming f e ∧ ∀ i j, D.hinges.Adj i j → ∀ p ∈ i.val, ∀ q ∈ j.val,
    let d := fun t => dist (f t i p) (f t j q)
    MonotoneOn d (Icc 0 1) ∧ During (τ i j) d

theorem lift_schedule {valid : FaceId → Prop} {V : FaceId → Set Space}
    {R : FaceId → FaceId → Prop} {F : FaceId → Space → Point} {L : Set Space}
    (M : Layout L valid V R .base F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (E : Point → Space) (hE : ∀ p q, square (E p-E q) = FanMotion.sq (p-q))
    (m : MotionBetween (fun i : Subtype valid => V i.val)
      (admissible (fun i : Subtype valid => V i.val) (fun i j : Subtype valid => R i.val j.val))
      (fun _ => id) (fun i p => E (F i.val p)))
    (mono : m.MonotoneHinges (fun i j => R i.val j.val) (fun p q => square (p-q)))
    (τ : Spec.Faces (Layout.restore g '' L) → Spec.Faces (Layout.restore g '' L) → ℝ × ℝ)
    (sym : ∀ i j, (M.graphNet g).hinges.Adj i j → τ i j = τ j i)
    (time : ∀ i j : Subtype valid, R i.val j.val → ∀ p ∈ V i.val, ∀ q ∈ V j.val,
      During (τ ((M.index g).symm i) ((M.index g).symm j))
        (fun t => square (m.position t i p - m.position t j q))) :
    Scheduled (M.graphNet g) τ := by
  refine ⟨_,_,layout_blooming_in M g E hE m,?_⟩
  intro i j adj p hp q hq
  refine ⟨layout_monotone M g E m mono i j adj p hp q hq,?_⟩
  let S := Layout.restore g
  let J := M.index g
  have fwd {i j : Spec.Faces (S '' L)} {p q : Spec.Space}
      (hr : R (J i).val (J j).val) (hp : p ∈ i.val) (hq : q ∈ j.val) :
      During (τ i j) (fun t => dist (layoutPosition M g m.position t i p)
        (layoutPosition M g m.position t j q)) := by
    have h := time _ _ hr _ (M.present g hp) _ (M.present g hq)
    simp only [J,Equiv.symm_apply_apply] at h
    intro s hs t ht hst ne
    apply h s hs t ht hst
    intro eq
    apply ne
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [layoutPosition,restore_dist_sq]
    exact eq
  rcases (M.hinge_iff g).mp adj with r|r
  · exact fwd r hp hq
  rw [sym i j adj]
  simpa only [dist_comm] using fwd r hq hp

variable {c : Chart} {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}

/-- The chart, tree and all hinge windows are chosen before the height. -/
theorem chart_schedule (w : Plan c) (tree : Tree valid R .base)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j) :
    ∃ τ, Serial tree.graph τ ∧ ∀ {h : ℝ}, 0 < h →
      ∀ (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
        (M : Layout (hull c.B c.A h) valid (c.source h) R .base (w.placeMap h)),
      Scheduled (M.graphNet g) (fun i j => τ (M.index g i) (M.index g j)) := by
  classical
  obtain ⟨D,W,cover,run⟩ := w.chart_opening hV hR
  let child (i j : Subtype valid) := if R i.val j.val then j else i
  let τ (i j) := W.time (child i j).val
  have orient (i j : Subtype valid) (r : R i.val j.val) :
      child i j = j ∧ child j i = j := by
    have rev : ¬R j.val i.val := fun e =>
      lt_asymm ((tree.wellFounded.apply j.val).rank_lt_of_rel r)
        ((tree.wellFounded.apply i.val).rank_lt_of_rel e)
    simp [child,r,rev]
  have sym (i j) (a : tree.graph.Adj i j) : child i j = child j i := by
    rcases a with r|r
    · exact (orient i j r).1.trans (orient i j r).2.symm
    exact (orient j i r).2.trans (orient j i r).1.symm
  have live (i j) (a : tree.graph.Adj i j) : D (child i j).val := by
    apply cover _ (child i j).property
    rcases a with r|r
    · rw [(orient i j r).1]
      exact fun e => tree.root_free _ (e ▸ r)
    rw [(orient j i r).2]
    exact fun e => tree.root_free _ (e ▸ r)
  have same (i j k l : Subtype valid) (a : R i.val j.val) (b : R k.val l.val)
      (e : child i j = child k l) : i = k ∧ j = l := by
    rw [(orient i j a).1,(orient k l b).1] at e
    subst l
    exact ⟨Subtype.ext (tree.same_parent a b),rfl⟩
  refine ⟨τ,?_,?_⟩
  · intro i j a
    refine ⟨W.valid _ (live i j a),congrArg (fun z => W.time z.val) (sym i j a),?_⟩
    intro k l b t s
    have e : child i j = child k l := Subtype.ext (W.exclusive _ _ (live i j a) (live k l b) t s)
    have x := sym i j a
    have y := sym k l b
    rcases a with a|a <;> rcases b with b|b
    · exact .inl (same i j k l a b e)
    · exact .inr (same i j l k a b (e.trans y))
    · exact .inr (same j i k l a b (x.symm.trans e)).symm
    exact .inl (same j i l k a b (x.symm.trans (e.trans y))).symm
  intro h hh g M
  obtain ⟨E,hE,m,mono,time⟩ := run hh
    (fun _ hi => ((M.faces.facets hi).compact M.compact).isClosed) (fun _ hi => M.subset hi)
  apply lift_schedule M g E hE m mono
  · intro i j a
    exact congrArg (fun z => W.time z.val) (sym _ _ ((M.hinge_iff g).mp a))
  intro i j hr p hp q hq
  simp only [Equiv.apply_symm_apply,τ,(orient i j hr).1]
  exact fun s hs t ht hst ne => (time i j hr p hp q hq s hs t ht hst ne).2

/-- Equal slots for a fixed enumeration of physical facets. -/
def bin {n : ℕ} (i : Fin n) : ℝ × ℝ := (i.val / (n : ℝ), (i.val + 1 : ℝ) / n)

theorem bin_valid {n : ℕ} (i : Fin n) : Window (bin i) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact ⟨div_nonneg (by positivity) hn.le,div_lt_div_of_pos_right (by linarith) hn,
    (div_le_one hn).mpr (by exact_mod_cast i.isLt)⟩

theorem bin_exclusive {n : ℕ} (i j : Fin n) (a : (bin i).1 < (bin j).2)
    (b : (bin j).1 < (bin i).2) : i = j := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  apply Fin.ext
  have h : i.val < j.val + 1 := by exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp a
  have k : j.val < i.val + 1 := by exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp b
  omega

theorem clock_bin {n : ℕ} {i : Fin n} {s t : ℝ} (st : s ≤ t)
    (ne : clock i s ≠ clock i t) : (bin i).1 < t ∧ s < (bin i).2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have lt := (clock_monotone i st).lt_of_ne ne
  constructor
  · apply (div_lt_iff₀ hn).mpr
    have a := (clock_range i s).1.trans_lt lt
    have b := a.trans_le (min_le_right _ _)
    exact lt_of_sub_pos (by rw [mul_comm]; exact (lt_max_iff.mp b).resolve_left (lt_irrefl _))
  apply (lt_div_iff₀ hn).mpr
  have a := lt.trans_le (clock_range i t).2
  have b := (min_lt_iff.mp a).resolve_left (lt_irrefl _)
  linarith only [(le_max_right _ _).trans_lt b]

open NativeIndex in
theorem native_order (empty : c.s = ∅) :
    ∃ side : Fin (count c) ↪ Subtype (Plan.sideLabel c),
      ∀ j k, label empty j = some k → side k = j := by
  let side (k : Fin (count c)) : Subtype (Plan.sideLabel c) :=
    ⟨.bottom ((enumerate c).symm k).val,Finset.mem_image.mp ((enumerate c).symm k).property,
      by simp⟩
  have value (k) : label empty (side k) = some k := by
    change some (enumerate c ((enumerate c).symm k)) = _
    rw [Equiv.apply_symm_apply]
  refine ⟨⟨side,fun i j e => Option.some.inj ((value i).symm.trans
    ((congrArg (label empty) e).trans (value j)))⟩,?_⟩
  rintro ⟨i,hi⟩ k eq
  cases i with
  | base => cases eq
  | bottom n =>
    let v : N c := ⟨n,Finset.mem_image.mpr hi.1⟩
    change some (enumerate c v) = some k at eq
    obtain rfl := Option.some.inj eq
    apply Subtype.ext
    change FaceId.bottom ((enumerate c).symm (enumerate c v)).val = _
    rw [Equiv.symm_apply_apply]
  | upper => exact (by simpa only [empty,Finset.notMem_empty] using hi.1.1 : False).elim
  | lid => exact (hi.2 rfl).elim

def starTimes {n : ℕ} (B : Set Spec.Space) (o : Spec.Faces K ↪ Fin n)
    (i j : Spec.Faces K) := by
  classical
  exact if i.val = B then bin (o j) else bin (o i)

def StarRun (K B : Set Spec.Space) : Prop :=
  ∀ {n : ℕ} (o : Spec.Faces K ↪ Fin n),
    ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts ∧
      (∀ i j, D.hinges.Adj i j ↔ i.val ≠ j.val ∧ (i.val = B ∨ j.val = B)) ∧
      Scheduled D (starTimes B o)

theorem serial_star {B : Set Spec.Space} {n : ℕ} (o : Spec.Faces K ↪ Fin n)
    {G : SimpleGraph (Spec.Faces K)}
    (adj : ∀ i j, G.Adj i j ↔ i.val ≠ j.val ∧ (i.val = B ∨ j.val = B)) :
    Serial G (starTimes B o) := by
  classical
  let side (i j : Spec.Faces K) := if i.val = B then j else i
  have pair (i j) (h : G.Adj i j) : side i j = side j i ∧
      ((i.val = B ∧ j = side i j) ∨ (j.val = B ∧ i = side i j)) := by
    obtain ⟨ne,e⟩ := (adj _ _).mp h
    unfold side
    split_ifs <;> grind
  have value (i j) : starTimes B o i j = bin (o (side i j)) := by
    unfold starTimes side
    split <;> rfl
  intro i j h
  rw [value,value]
  refine ⟨bin_valid _,by rw [(pair i j h).1],?_⟩
  intro k l r
  rw [value]
  intro a b
  have eq := o.injective (bin_exclusive _ _ a b)
  have same (x y : Spec.Faces K) (hx : x.val = B) (hy : y.val = B) : x = y :=
    Subtype.ext (hx.trans hy.symm)
  rcases (pair _ _ h).2 with ⟨x,y⟩|⟨x,y⟩ <;> rcases (pair _ _ r).2 with ⟨z,w⟩|⟨z,w⟩
  · exact .inl ⟨same _ _ x z,y.trans (eq.trans w.symm)⟩
  · exact .inr ⟨same _ _ x z,y.trans (eq.trans w.symm)⟩
  · exact .inr ⟨y.trans (eq.trans w.symm),same _ _ x z⟩
  exact .inl ⟨y.trans (eq.trans w.symm),same _ _ x z⟩

/-- The side order comes from the original tetrahedron, independently
of the normalization chosen for the triangular base at this height. -/
theorem timed_pyramid {B : Set Spec.Space} {s : Spec.Space}
    (hp : Geometry.Layers K B {s}) : StarRun K B := by
  classical
  obtain ⟨g,b,p,h,hb,hh,hi,ek,eb⟩ := pyramid_position hp
  have ha : CapSet ({p} : Set Point) := ⟨⟨{p},by simp⟩,⟨p,rfl⟩⟩
  obtain ⟨m,c,eB,eA,hs,⟨w⟩⟩ := hb.flat_chart ha (apex_is_thin p)
  have apex : c.A = {m.f p} := by rw [← eA,image_singleton]
  have empty := no_upper_edges c apex
  have hi' : (interior (hull c.B c.A h)).Nonempty := by
    rw [← eB,← eA,← m.hull_image]
    change (interior (m.spatial '' _)).Nonempty
    rw [← Homeomorph.image_interior]
    exact hi.image _
  let M : Layout (hull c.B c.A h) (Plan.sideLabel c) (c.source h) w.sideParent
      .base (w.placeMap h) :=
    ⟨hull_compact c.base.compact (Polygon.compact _ _) h,
      hull_convex c.base.convex (Polygon.convex _ _) h,hi',w.side_tree,
      c.side_catalog hs hh,c.side_boundary hs hh hi',w.side_embedded hh⟩
  let r := (chartIso m).symm.trans g
  rw [ek,eb,← normalized_body m eB eA,← normalized_layer m eB 0 g]
  intro n o
  let J := M.index r
  let root := M.tree.start
  have base : (J.symm root).val = Layout.restore r '' layer c.B 0 := M.index_inv r root
  have parent {i j : Subtype (Plan.sideLabel c)} (hr : w.sideParent i.val j.val) : i = root := by
    obtain ⟨⟨S,he⟩,hn⟩ := hr
    change w.Retain j.val i.val S at he
    apply Subtype.ext
    change i.val = .base
    change j.val ≠ .lid at hn
    generalize i.val = a, j.val = d at he hn ⊢
    cases he with
    | bottom => rfl
    | start u y hy => exact (by simpa only [empty,Finset.notMem_empty] using
        (u.upper_triangle hy).1 : False).elim
    | next u x y hf => exact (by simpa only [empty,Finset.notMem_empty] using
        (u.upper_triangle hf.next).1 : False).elim
    | cap => exact (hn rfl).elim
  have rule (i j : Subtype (Plan.sideLabel c)) : w.sideParent i.val j.val ↔ i = root ∧ j ≠ root := by
    constructor
    · exact fun hr => ⟨parent hr,fun e => M.tree.root_free _ (e ▸ hr : w.sideParent i.val root.val)⟩
    rintro ⟨e,hj⟩
    subst i
    obtain ⟨k,hk,_⟩ := M.tree.unique_parent j.property (fun e => hj (Subtype.ext e))
    have he := parent (i := ⟨_,(M.tree.endpoints hk).1⟩) (j := j) hk
    change w.sideParent root.val j.val
    rw [← he]; exact hk
  have adj (i j) : (M.graphNet r).hinges.Adj i j ↔ i.val ≠ j.val ∧
      (i.val = Layout.restore r '' layer c.B 0 ∨ j.val = Layout.restore r '' layer c.B 0) := by
    obtain ⟨i,rfl⟩ := J.symm.surjective i
    obtain ⟨j,rfl⟩ := J.symm.surjective j
    have eq (a b) : (J.symm a).val = (J.symm b).val ↔ a = b :=
      ⟨fun e => J.symm.injective (Subtype.ext e),fun e => by rw [e]⟩
    rw [← base]
    change (M.graphNet r).hinges.Adj ((M.index r).symm i) ((M.index r).symm j) ↔ _
    rw [M.joined_vertices,rule,rule]
    simp only [ne_eq,eq]
    grind
  refine ⟨M.graphNet r,M.folds r,M.exact_contacts r,adj,?_⟩
  obtain ⟨side,label⟩ := native_order empty
  let order := (side.trans J.symm.toEmbedding).trans o
  obtain ⟨motion,mono,still⟩ := pyramid_opening c w apex hh order
  apply lift_schedule M r (lift 0) (by intro p q; simp [lift,square]) motion mono _
    (fun i j e => (serial_star o adj i j e).2.1)
  intro i j hr x _ y _
  have value : ((M.index r).symm i).val = Layout.restore r '' layer c.B 0 := by
    rw [parent hr]; exact base
  obtain ⟨_,k,hk⟩ := NativeIndex.hinge_to_base empty w hr
  have code : o ((M.index r).symm j) = order k := by
    change _ = o (J.symm (side k))
    rw [label j k hk]
  simp only [starTimes,ite_eq_left value,code]
  intro s _ t _ st ne
  apply clock_bin st
  intro eq
  obtain ⟨a,b⟩ := still i j hr k hk s t eq
  exact ne (by dsimp only; rw [a,b])

end Prismatoid.Bloom
