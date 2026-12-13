import PrismatoidPerimeter

/-!
Continuous folding from the net back onto the whole polyhedron.
Every interior point has exactly one preimage of its spatial
position, even allowing a potential boundary copy.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

def forget (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop) :
    Cut valid V R → Space :=
  Quot.lift (fun x : Copies valid V => x.2.val) (fun _ _ h => h.2)

theorem continuous_forget (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop) :
    Continuous (forget valid V R) :=
  continuous_quot_lift _ (continuous_sigma (fun _ => continuous_subtype_val))

namespace Layout

abbrev net (valid : I → Prop) (V : I → Set Space) (F : I → Space → Point) :=
  region V F {i | valid i}

def flatten : Cut valid V R ≃ₜ ↥(net valid V F) :=
  (M.embedded.unfolds M.tree M.faces M.compact).choose

def fold : ↥(net valid V F) → Space := forget valid V R ∘ M.flatten.symm

theorem continuous_fold : Continuous M.fold :=
  (continuous_forget _ _ _).comp M.flatten.symm.continuous

theorem fold_on (hi : valid i) (hp : p ∈ V i) (w : F i p ∈ net valid V F) :
    M.fold ⟨F i p,w⟩ = p := by
  have h : M.flatten (tag R hi hp) = ⟨F i p,w⟩ :=
    Subtype.ext ((M.embedded.unfolds M.tree M.faces M.compact).choose_spec
      ⟨⟨i,hi⟩,⟨p,hp⟩⟩)
  rw [fold,Function.comp_apply,← h,M.flatten.symm_apply_apply]
  rfl

theorem fold_piece (hi : valid i) (hx : x ∈ placed V F i) (w : x ∈ net valid V F) :
    M.fold ⟨x,w⟩ = (M.panel hi).back x := by
  obtain ⟨p,hp,rfl⟩ := hx
  rw [M.fold_on hi hp,(M.panel hi).back_on hp]

theorem fold_range : Set.range M.fold = frontier K := by
  rw [← M.boundary]
  ext p
  constructor
  · rintro ⟨⟨x,hx⟩,rfl⟩
    obtain ⟨i,hi,q,hq,rfl⟩ := mem_iUnion₂.mp hx
    rw [M.fold_on hi hq]
    exact mem_iUnion₂.mpr ⟨i,hi,hq⟩
  · intro hp
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
    exact ⟨_,M.fold_on hi hp (part hi (mem_image_of_mem _ hp))⟩

theorem single_copy {u v : ↥(net valid V F)} (hu : u.val ∈ interior (net valid V F))
    (he : M.fold u = M.fold v) : u = v := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  obtain ⟨i,hi,p,hp,rfl⟩ := mem_iUnion₂.mp hx
  obtain ⟨j,hj,q,hq,rfl⟩ := mem_iUnion₂.mp hy
  rw [M.fold_on hi hp,M.fold_on hj hq] at he
  subst q
  exact Subtype.ext (M.agree hi hj ⟨hp,hq⟩ hu)

theorem fold_interior : Set.InjOn M.fold {x | x.val ∈ interior (net valid V F)} :=
  fun _ hu _ _ he => M.single_copy hu he

theorem boundary_range :
    M.fold '' {x | x.val ∈ frontier (net valid V F)} =
      ⋃ e ∈ cuts valid V R, V e.1 ∩ V e.2 := by
  ext p
  constructor
  · rintro ⟨⟨x,hx⟩,h,rfl⟩
    change x ∈ frontier (region V F {i | valid i}) at h
    rw [M.perimeter] at h
    obtain ⟨e,he,q,hq,rfl⟩ := mem_iUnion₂.mp h
    rw [M.fold_on he.1.1 hq.1]
    exact mem_iUnion₂.mpr ⟨e,he,hq⟩
  · intro hp
    obtain ⟨e,he,hp⟩ := mem_iUnion₂.mp hp
    have hi := he.1.1
    have h : F e.1 p ∈ frontier (net valid V F) :=
      M.cut_copy hi he.1.2.1 he.1.2.2 he.2.1 he.2.2.1 ⟨_,hp,rfl⟩
    exact ⟨_,h,M.fold_on hi hp.1 (part hi (mem_image_of_mem _ hp.1))⟩

end Layout

end Prismatoid.Solid

