import PrismatoidBoundary

/-!
Construct the cut surface as a topological quotient of disjoint
copies of all facets. Identify points only along retained edges.
The actual face maps induce a homeomorphism onto their planar union.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j : I} {p : Space} {K : Set Space}

abbrev Copies (valid : I → Prop) (V : I → Set Space) :=
  Σ i : Subtype valid, ↥(V i.val)

def stitch (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop)
    (x y : Copies valid V) : Prop :=
  R y.1.val x.1.val ∧ x.2.val = y.2.val

abbrev Cut (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop) :=
  Quot (stitch valid V R)

def Unfolds (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop)
    (F : I → Space → Point) :=
  ∃ g : Cut valid V R ≃ₜ ↥(region V F {i | valid i}),
    ∀ x : Copies valid V, (g (Quot.mk _ x)).val = F x.1.val x.2.val

def tag (R : I → I → Prop) (hi : valid i) (hp : p ∈ V i) : Cut valid V R :=
  Quot.mk _ ⟨⟨i,hi⟩,⟨p,hp⟩⟩

def render (valid : I → Prop) (V : I → Set Space) (F : I → Space → Point)
    (x : Copies valid V) : ↥(region V F {i | valid i}) :=
  ⟨F x.1.val x.2.val,mem_iUnion₂.mpr ⟨_,x.1.property,⟨_,x.2.property,rfl⟩⟩⟩

theorem Embedded.respects (he : Embedded valid V R F) (x y : Copies valid V)
    (h : stitch valid V R x y) : render valid V F x = render valid V F y := by
  apply Subtype.ext
  change F x.1.val x.2.val = F y.1.val y.2.val
  rw [← h.2]
  exact (he.uncut h.1).2 ⟨x.2.property,by rw [h.2]; exact y.2.property⟩

def developed (he : Embedded valid V R F) : Cut valid V R → ↥(region V F {i | valid i}) :=
  Quot.lift (render valid V F) he.respects

theorem Embedded.continuous (he : Embedded valid V R F) : Continuous (developed he) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro i
  exact ((he.rigid i.property).1.continuous_point.comp continuous_subtype_val).subtype_mk _

theorem Tree.climb (ht : Tree valid R r) (hi : valid i) (hp : p ∈ V i)
    (path : Relation.ReflTransGen (stepAt V R p) i j) :
    ∃ (hj : valid j) (hq : p ∈ V j), tag R hi hp = tag R hj hq := by
  induction path with
  | refl => exact ⟨hi,hp,rfl⟩
  | tail _ h ih =>
    obtain ⟨hk,hpk,e⟩ := ih
    refine ⟨(ht.endpoints h.1).1,h.2.2,e.trans ?_⟩
    apply Quot.sound
    exact ⟨h.1,rfl⟩

theorem Embedded.bijective (he : Embedded valid V R F) (ht : Tree valid R r) :
    Function.Bijective (developed he) := by
  constructor
  · intro x y
    refine Quot.inductionOn x ?_
    rintro ⟨⟨i,hi⟩,⟨p,hp⟩⟩
    refine Quot.inductionOn y ?_
    rintro ⟨⟨j,hj⟩,⟨q,hq⟩⟩ h
    have e : F i p = F j q := congrArg Subtype.val h
    obtain ⟨rfl,hl⟩ := (he.exact_contact hi hj hp hq).mp e
    obtain ⟨k,h₁,h₂⟩ := ht.common hl
    obtain ⟨_,_,e₁⟩ := ht.climb hi hp h₁
    obtain ⟨_,_,e₂⟩ := ht.climb hj hq h₂
    exact e₁.trans e₂.symm
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi,p,hp,rfl⟩ := mem_iUnion₂.mp hz
    exact ⟨tag R hi hp,rfl⟩

theorem Embedded.unfolds (he : Embedded valid V R F) (ht : Tree valid R r)
    (hc : Catalog K valid V) (hK : IsCompact K) : Unfolds valid V R F := by
  let : Finite (Subtype valid) := ht.finite
  let : ∀ i : Subtype valid, CompactSpace ↥(V i.val) :=
    fun i => isCompact_iff_compactSpace.mp ((hc.facets i.property).compact hK)
  let e := Equiv.ofBijective (developed he) (he.bijective ht)
  have hg : Continuous e := he.continuous
  exact ⟨hg.homeoOfEquivCompactToT2,fun _ => rfl⟩

end Prismatoid.Solid

