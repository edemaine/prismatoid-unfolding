import PrismatoidLabels

/-!
The retained tree keeps every actual edge of the prescribed base.
The other cap has one neighbor and its path from the root contains
one or two lateral faces. These conditions use only 3D incidence.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

namespace Solid

variable {I : Type*}

structure Catalog (K : Set Space) (valid : I → Prop) (V : I → Set Space) : Prop where
  facets : ∀ ⦃i⦄, valid i → Facet K (V i)
  covers : ∀ S, Facet K S → ∃! i, valid i ∧ V i = S

structure CapTree (valid : I → Prop) (R : I → I → Prop) (base lid : I) : Prop
    extends Tree valid R base where
  lid_valid : valid lid
  different : base ≠ lid
  one_hinge : ∃! i, R i lid ∨ R lid i
  short : ∃ i, R i lid ∧ (R base i ∨ ∃ j, R base j ∧ R j i)

structure PetalNet (B A : Set Point) (h : ℝ) (valid : I → Prop) (V : I → Set Space)
    (R : I → I → Prop) (base lid : I) (F : I → Space → Point) : Prop where
  catalog : Catalog (hull B A h) valid V
  lower : V base = layer B 0
  upper : V lid = layer A h
  kept : ∀ ⦃i⦄, valid i → (R base i ↔ EdgeSegment (V i ∩ V base))
  embedded : Embedded valid V R F

theorem edge_not_subsingleton {S : Set Space} (he : EdgeSegment S) : ¬S.Subsingleton := by
  obtain ⟨p,q,hn,rfl⟩ := he
  exact fun hs => hn (hs (left_mem_segment _ _ _) (right_mem_segment _ _ _))

end Solid

namespace Plan

variable {c : Chart} {w : Plan c} {h x : ℝ} {i j : FaceId} {S : Patch}

theorem Retain.not_lid (e : w.Retain i j S) : j ≠ .lid := by
  cases e with
  | cap => unfold socket; split <;> simp
  | _ => simp

theorem one_cap_hinge (w : Plan c) : ∃! i, w.parent i .lid ∨ w.parent .lid i := by
  refine ⟨w.socket,Or.inl ⟨_,.cap⟩,?_⟩
  rintro i (h | ⟨_,h⟩)
  · exact (w.unique_parent (i := .lid) trivial (by intro e; cases e)).unique h ⟨_,.cap⟩
  · exact (h.not_lid rfl).elim

theorem cap_path (w : Plan c) :
    w.parent .base w.socket ∨ ∃ j, w.parent .base j ∧ w.parent j w.socket := by
  rw [socket]
  split
  · rename_i he
    obtain ⟨u,hl⟩ := w.leading_wing he
    have h := Retain.start u _ (u.leads_takes hl) (u.first_hinge hl)
    rw [(u.leading_frame hl).2,id_eq] at h
    exact Or.inr ⟨_,⟨_,.bottom _ u.anchor_mem⟩,⟨_,h⟩⟩
  · exact Or.inl ⟨_,.bottom _ c.base.list.start⟩

theorem cap_tree (w : Plan c) : CapTree c.valid w.parent .base .lid :=
  ⟨w.tree,trivial,(by intro e; cases e),w.one_cap_hinge,_,⟨_,.cap⟩,w.cap_path⟩

theorem keeps (w : Plan c) (hh : 0 < h) (hf : Full c.A) (hi : c.valid i) :
    w.parent .base i ↔ EdgeSegment (c.source h i ∩ c.source h .base) := by
  constructor
  · exact fun e => ((w.embedded hh hf).uncut e).1
  intro he
  cases i with
  | base =>
    rw [inter_self] at he
    exact (not_thin_layer c.base.full _ (edge_thin he)).elim
  | lid =>
    exfalso
    apply edge_not_subsingleton he
    intro p hp _ _
    exact (hh.ne (((layer_mem.mp hp.2).2).symm.trans (layer_mem.mp hp.1).2)).elim
  | bottom n =>
    obtain ⟨x,hx,rfl⟩ := hi
    exact ⟨_,.bottom x hx⟩
  | upper x =>
    obtain ⟨a,ha⟩ := c.upper_pt x
    obtain ⟨b,hb⟩ := c.base_only (Reversal.full c.cap hi.1) hi.2
    have ht : exposed c.B x = {b} := Set.ext (fun p => hb p)
    change EdgeSegment (wall c.B c.A h x ∩ layer c.B 0) at he
    rw [lower_edge hh ha,ht,layer,image_singleton] at he
    exact (edge_not_subsingleton he (subsingleton_singleton)).elim

theorem net (w : Plan c) (hh : 0 < h) (hf : Full c.A) :
    PetalNet c.B c.A h c.valid (c.source h) w.parent .base .lid (w.placeMap h) :=
  ⟨⟨fun _ => c.facet_of_valid hh hf,fun _ => (c.facet_iff hh hf).mp⟩,rfl,rfl,
    fun _ => w.keeps hh hf,w.embedded hh hf⟩

end Plan

end Prismatoid

