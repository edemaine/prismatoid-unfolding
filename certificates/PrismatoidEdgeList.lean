import PrismatoidFootprint

/-!
The finitely many edge normals and the vertices between them.
A supporting vertex is constant across an open interval with no edge
normal. This follows from connectedness and a finite closed cover.
-/

noncomputable section

namespace Prismatoid.CapSet

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Directions

variable {A : Set Point} {x y L R : ℝ} {a b : Point}

theorem polar_edge (P : CapSet A) (he : Edge A x) :
    Polar x ((P.rightV x).2-(P.leftV x).2,(P.leftV x).1-(P.rightV x).1) := by
  refine ⟨_,P.positive.mpr he,?_⟩
  rw [P.step]
  ext <;> simp [frame]

theorem finite_edges (P : CapSet A) :
    Set.Finite {x ∈ Ioc 0 (2*π) | Edge A x} := by
  obtain ⟨f,hf⟩ := P.finite
  let g (x : ℝ) := (P.leftV x,P.rightV x)
  apply Set.Finite.of_injOn (f := g) (t := (f : Set Point) ×ˢ (f : Set Point))
    (fun x _ => P.vertices hf x) _ (f.finite_toSet.prod f.finite_toSet)
  rintro x ⟨hx,h⟩ y ⟨hy,k⟩ he
  have hp := P.polar_edge h
  have h₁ : P.leftV x = P.leftV y := congrArg Prod.fst he
  have h₂ : P.rightV x = P.rightV y := congrArg Prod.snd he
  rw [h₁,h₂] at hp
  exact polar_unique hx hy hp (P.polar_edge k)

def edges (P : CapSet A) := P.finite_edges.toFinset

theorem mem_edges (P : CapSet A) : x ∈ P.edges ↔ x ∈ Ioc 0 (2*π) ∧ Edge A x := by
  rw [edges,Set.Finite.mem_toFinset]
  rfl

theorem edge_range (P : CapSet A) (hx : x ∈ P.edges) : x ∈ Ioc 0 (2*π) :=
  (P.mem_edges.mp hx).1

theorem edge_at (P : CapSet A) (hx : x ∈ P.edges) : Edge A x :=
  (P.mem_edges.mp hx).2

theorem support_closed (A : Set Point) (a : Point) : IsClosed {x | Supports A x a} := by
  by_cases ha : a ∈ A
  · have he : {x | Supports A x a} = ⋂ b ∈ A, {x | proj x b ≤ proj x a} := by
      ext; simp [Supports,ha]
    rw [he]
    apply isClosed_iInter
    intro b
    apply isClosed_iInter
    intro _
    apply isClosed_le <;> unfold proj <;> fun_prop
  · simp [Supports,ha]

theorem same_through (P : CapSet A) (ho : L < R) (hn : ∀ x ∈ Ioo L R, ¬Edge A x) :
    ∃ a, ∀ x ∈ Icc L R, Supports A x a := by
  obtain ⟨f,hf⟩ := P.finite
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr ho
  let a := P.leftV x
  let F (b : Point) := {x | Supports A x b}
  let D := ⋃ b ∈ f.erase a, F b
  have hd : IsClosed D := isClosed_biUnion_finset (fun b _ => support_closed _ b)
  have hs : Ioo L R ⊆ F a ∪ D := by
    intro y _
    have hh := (P.left_in y).1
    by_cases he : P.leftV y = a
    · exact Or.inl (he ▸ hh)
    · exact Or.inr (mem_iUnion₂.mpr ⟨P.leftV y,Finset.mem_erase.mpr
        ⟨he,(P.vertices hf y).1⟩,hh⟩)
  have hm : Ioo L R ⊆ F a := by
    intro y hy
    by_contra he
    obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo (F a) D
      (support_closed _ _) hd hs ⟨x,hx,(P.left_in x).1⟩ ⟨y,hy,(hs hy).resolve_left he⟩
    obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp hb
    have hu := P.only (hn _ hz)
    exact (Finset.mem_erase.mp hb).1 (((hu b).mp h).trans ((hu a).mp ha).symm)
  have hh := closure_minimal hm (support_closed _ _)
  rw [closure_Ioo ho.ne] at hh
  exact ⟨a,fun _ h => hh h⟩

theorem outgoing_of_pair (hl : Supports A L a) (hr : Supports A R a)
    (ho : L < R) (hw : R-L < π) : Outgoing A L a := by
  refine ⟨hl,fun b hb => ?_⟩
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ho) hw
  have he := (hl.2 _ hb.1).antisymm (hb.2 _ hl.1)
  have ht := hr.2 _ hb.1
  rw [proj_rotate R L b,proj_rotate R L a,he,add_le_add_iff_left] at ht
  exact le_of_mul_le_mul_right ht hp

theorem incoming_of_pair (hl : Supports A L a) (hr : Supports A R a)
    (ho : L < R) (hw : R-L < π) : Incoming A R a := by
  refine ⟨hr,fun b hb => ?_⟩
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ho) hw
  have he := (hr.2 _ hb.1).antisymm (hb.2 _ hr.1)
  have ht := hl.2 _ hb.1
  rw [proj_rotate L R b,proj_rotate L R a,he,add_le_add_iff_left,← neg_sub R L,
    sin_neg,mul_neg,mul_neg,neg_le_neg_iff] at ht
  exact le_of_mul_le_mul_right ht hp

theorem adjacent (P : CapSet A) (hL : 0 ≤ L) (ho : L < R) (hR : R ≤ 2*π)
    (hg : ∀ i ∈ P.edges, i < R → i ≤ L) : P.rightV L = P.leftV R := by
  have hn : ∀ i ∈ Ioo L R, ¬Edge A i := by
    intro i hi he
    exact hi.1.not_ge (hg _ (P.mem_edges.mpr
      ⟨⟨hL.trans_lt hi.1,hi.2.le.trans hR⟩,he⟩) hi.2)
  obtain ⟨a,ha⟩ := P.same_through ho hn
  have hl := ha L ⟨le_rfl,ho.le⟩
  have hr := ha R ⟨ho.le,le_rfl⟩
  -- Opposite normals can be consecutive when the cap is a segment.
  -- Use interior comparison directions near the two endpoints.
  let x := min R (L+π/2)
  let y := max L (R-π/2)
  have hx : L < x := lt_min ho (by linarith [pi_pos])
  have hy : y < R := max_lt ho (by linarith [pi_pos])
  have hx' := ha x ⟨hx.le,min_le_left _ _⟩
  have hy' := ha y ⟨le_max_left _ _,hy.le⟩
  have tx : x-L < π := by linarith [show x ≤ L+π/2 from min_le_right _ _,pi_pos]
  have ty : R-y < π := by linarith [show R-π/2 ≤ y from le_max_right _ _,pi_pos]
  exact (same_outgoing (P.right_out L) (outgoing_of_pair hl hx' hx tx)).trans
    (same_incoming (incoming_of_pair hy' hr hy ty) (P.left_in R))

end Prismatoid.CapSet

namespace Prismatoid.Footprint

open Set Real Events
variable {A : Set Point}

theorem edges_nonempty (P : Footprint A) : P.edges.Nonempty := by
  by_contra hn
  obtain ⟨a,h⟩ := P.same_through two_pi_pos (fun i hi he =>
    hn ⟨i,P.mem_edges.mpr ⟨⟨hi.1,hi.2.le⟩,he⟩⟩)
  linarith [P.full.width two_pi_pos.le h,pi_pos]

end Prismatoid.Footprint

