import PrismatoidGraphSpec
import PrismatoidInterior

/-!
The rooted parent relation is a tree in Mathlib's sense.
Each nonroot vertex supplies one edge and the graph is connected.
-/

noncomputable section

namespace Prismatoid.Solid.Tree

open Set

variable {I : Type*} {valid : I → Prop} {R : I → I → Prop} {r : I}
    (ht : Tree valid R r)

/-- Forget the root and the direction of the parent links. -/
def graph : SimpleGraph (Subtype valid) where
  Adj i j := R i.val j.val ∨ R j.val i.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => ht.distinct (h.elim id id) rfl⟩

def start : Subtype valid := ⟨r,ht.root_valid⟩

theorem path {i : I} (h : Relation.ReflTransGen R r i) (hi : valid i) :
    ht.graph.Reachable ht.start ⟨i,hi⟩ := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail j i _ hj ih =>
    have hadj : ht.graph.Adj ⟨j,(ht.endpoints hj).1⟩ ⟨i,hi⟩ := Or.inl hj
    exact (ih (ht.endpoints hj).1).trans hadj.reachable

theorem connected : ht.graph.Connected := by
  have h (i : Subtype valid) : ht.graph.Reachable ht.start i :=
    ht.path (ht.reaches i.property) i.property
  let : Nonempty (Subtype valid) := ⟨ht.start⟩
  exact ⟨fun i j => (h i).symm.trans (h j)⟩

abbrev Children := {i : Subtype valid // i ≠ ht.start}

theorem exists_parent (x : ht.Children) :
    ∃ p : Subtype valid, R p.val x.val.val := by
  obtain ⟨p,hp,_⟩ := ht.unique_parent x.val.property (fun e => x.property (Subtype.ext e))
  exact ⟨⟨p,(ht.endpoints hp).1⟩,hp⟩

def up (x : ht.Children) : Subtype valid := Classical.choose (ht.exists_parent x)

theorem up_spec (x : ht.Children) : R (ht.up x).val x.val.val :=
  Classical.choose_spec (ht.exists_parent x)

def link (x : ht.Children) : ↥ht.graph.edgeSet := ⟨s(ht.up x,x.val),Or.inl (ht.up_spec x)⟩

theorem link_hits {i j : Subtype valid} (h : R i.val j.val) :
    ∃ x : ht.Children, (ht.link x).val = s(i,j) := by
  have hn : j.val ≠ r := fun e => ht.root_free _ (e ▸ h)
  let x : ht.Children := ⟨j,fun e => hn (congrArg Subtype.val e)⟩
  have hp : ht.up x = i :=
    Subtype.ext ((ht.unique_parent j.property hn).unique (ht.up_spec x) h)
  exact ⟨x,by change s(ht.up x,j) = _; rw [hp]⟩

theorem link_surjective : Function.Surjective ht.link := by
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ i j =>
    change R i.val j.val ∨ R j.val i.val at he
    rcases he with h | h
    · obtain ⟨x,hx⟩ := ht.link_hits h
      exact ⟨x,Subtype.ext hx⟩
    · obtain ⟨x,hx⟩ := ht.link_hits h
      exact ⟨x,Subtype.ext (hx.trans Sym2.eq_swap)⟩

theorem is_tree : ht.graph.IsTree := by
  classical
  let : Finite (Subtype valid) := ht.finite
  let := Fintype.ofFinite (Subtype valid)
  let : Nonempty (Subtype valid) := ⟨ht.start⟩
  have hc : Nat.card ht.Children + 1 = Nat.card (Subtype valid) := by
    unfold Children
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun i => i = ht.start),Fintype.card_subtype_eq]
    exact Nat.sub_add_cancel Fintype.card_pos
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨ht.connected,?_⟩
  exact le_antisymm ((Nat.add_le_add_right
    (Nat.card_le_card_of_surjective ht.link ht.link_surjective) 1).trans_eq hc)
    ht.connected.card_vert_le_card_edgeSet_add_one

end Prismatoid.Solid.Tree

