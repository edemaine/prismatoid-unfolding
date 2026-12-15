import PrismatoidEvents

/-!
The base in the root chart. In a gap of consecutive bottom
normals its unique supporting vertex is the common fan pivot.
The construction accepts any translation of a full polygonal cycle.
-/

noncomputable section

namespace Prismatoid.Events

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Assembly

variable {B A : Set Point} {s t : Finset ℝ} {ℓ : ℝ → ℝ}
variable {x y L R k : ℝ} {a b o : Point}

theorem tangent_end (p : Point) : tangent (2*π) p = tangent 0 p := by
  simp [tangent,proj,cos_add_pi_div_two,sin_add_pi_div_two]

theorem outgoing_end : Outgoing A (2*π) a ↔ Outgoing A 0 a := by
  simp only [Outgoing,supports_end,tangent_end]

theorem incoming_end : Incoming A (2*π) a ↔ Incoming A 0 a := by
  simp only [Incoming,supports_end,tangent_end]

theorem same_outgoing (h : Outgoing B x a) (h' : Outgoing B x b) : a = b :=
  point_equal ((h'.1.2 _ h.1.1).antisymm (h.1.2 _ h'.1.1))
    ((h'.2 _ h.1).antisymm (h.2 _ h'.1))

theorem same_incoming (h : Incoming B x a) (h' : Incoming B x b) : a = b :=
  point_equal ((h'.1.2 _ h.1.1).antisymm (h.1.2 _ h'.1.1))
    ((h.2 _ h'.1).antisymm (h'.2 _ h.1))

theorem Full.relative (w : Full B) (o : Point) : Full (Coordinates.relative B o) := by
  intro x
  obtain ⟨a,ha,b,hb,he⟩ := w x
  exact ⟨_,rel_mem.mpr ha,_,rel_mem.mpr hb,by rw [proj_sub,proj_sub]; exact sub_lt_sub_right he _⟩

structure Pivot (B : Set Point) (L R : ℝ) (b : Point) : Prop where
  first : Outgoing B L b
  last : Incoming B R b
  inside : ∀ x ∈ Ioo L R, ∀ a, Supports B x a ↔ a = b

theorem Pivot.all (w : Pivot B L R b) : ∀ x ∈ Icc L R, Supports B x b := by
  intro x hx
  rcases hx.1.eq_or_lt with e | e
  · rw [← e]; exact w.first.1
  rcases hx.2.eq_or_lt with e' | e'
  · rw [e']; exact w.last.1
  · exact (w.inside x ⟨e,e'⟩ b).mpr rfl

theorem Pivot.rev (w : Pivot B L R b) (k : ℝ) :
    Pivot (mirror k '' B) (back R) (back L) (mirror k b) := by
  refine ⟨outgoing.mpr w.last,incoming.mpr w.first,?_⟩
  intro x hx a
  have hx' : back x ∈ Ioo L R := by
    simpa only [back_back,mem_Ioo] using
      (show back (back L) < back x ∧ back x < back (back R) from
        ⟨back_lt.mpr hx.2,back_lt.mpr hx.1⟩)
  have he := supports (k := k) (A := B) (x := back x) (a := mirror k a)
  rw [back_back,twice,w.inside _ hx'] at he
  rw [he]
  exact ⟨fun h => by rw [← h,twice],fun h => by rw [h,twice]⟩

theorem Pivot.rel (w : Pivot B L R b) (o : Point) :
    Pivot (relative B o) L R (b-o) := by
  refine ⟨rel_outgoing o w.first,rel_incoming o w.last,?_⟩
  intro x hx a
  constructor
  · intro h
    have he := (w.inside x hx _).mp (orig_support h)
    rw [← he,add_sub_cancel_left]
  · rintro rfl
    exact rel_support o ((w.inside x hx b).mpr rfl)

structure Edge (B : Set Point) (x : ℝ) : Prop where
  endpoints : ∃ a b, Incoming B x a ∧ Outgoing B x b ∧ tangent x a < tangent x b

theorem Edge.rev (w : Edge B x) (k : ℝ) : Edge (mirror k '' B) (back x) := by
  obtain ⟨a,b,ha,hb,he⟩ := w.endpoints
  refine ⟨_,_,incoming.mpr hb,outgoing.mpr ha,?_⟩
  rw [tangent_projection,tangent_projection,sub_lt_sub_iff_left]
  exact he

theorem Edge.rel (w : Edge B x) (o : Point) : Edge (relative B o) x := by
  obtain ⟨a,b,ha,hb,he⟩ := w.endpoints
  refine ⟨_,_,rel_incoming o ha,rel_outgoing o hb,?_⟩
  rwa [tangent_sub,tangent_sub,sub_lt_sub_iff_right]

theorem cycle_edge (c : Cycle s ℓ) (hx : x ∈ s) : Edge (body s ℓ) x := by
  have h₁ := full c hx
  have h₂ : Outgoing (body s ℓ) x (afterVertex s ℓ x) := by
    rcases h₁.2.eq_or_lt with h | h
    · subst x; exact c.outgoing_seam
    · exact c.outgoing ⟨h₁.1.le,h⟩
  refine ⟨_,_,c.incoming h₁,h₂,?_⟩
  rw [step hx,tangent_plus,tangent_frame,sub_self,cos_zero,mul_one,zero_mul,zero_add]
  exact lt_add_of_pos_right _ (c.strict _ hx).2

theorem cycle_pivot (c : Cycle s ℓ) (w : Gap (closed s) L R) :
    Pivot (body s ℓ) L R (before s ℓ R) := by
  have hl := ((closed_ok c).range _ w.left).1
  have hr := ((closed_ok c).range _ w.right).2
  have hg (i : ℝ) (hi : i ∈ s) (h : i < R) : i ≤ L :=
    w.empty i (by simp [closed,hi]) h
  refine ⟨?_,c.incoming ⟨hl.trans_lt w.order,hr⟩,?_⟩
  · rw [← after_eq_before w.order hg]
    exact c.outgoing ⟨hl,w.order.trans_le hr⟩
  intro i hi p
  have hn : i ∉ s := fun hm => hi.1.not_ge (hg _ hm hi.2)
  have hs := w.vertex c _ (show i ∈ Icc L R from ⟨hi.1.le,hi.2.le⟩)
  have hm : i ∈ Ioc 0 (2*π) := ⟨hl.trans_lt hi.1,hi.2.le.trans hr⟩
  exact ⟨fun h => (c.unique hm hn h).trans (c.unique hm hn hs).symm,
    fun e => e.symm ▸ hs⟩

structure Base (B : Set Point) (s : Finset ℝ) : Prop where
  list : ListOK s
  full : Full B
  compact : IsCompact B
  convex : Convex ℝ B
  edge : ∀ x ∈ s, Edge B x
  pivot : ∀ L R, Gap s L R → ∃ b, Pivot B L R b

theorem Base.exists_pt (w : Base B s) : B.Nonempty := by
  obtain ⟨b,hb,_⟩ := w.full 0
  exact ⟨b,hb⟩

theorem Base.width (w : Base B s) (g : Gap s L R) : R-L < π := by
  obtain ⟨_,hp⟩ := w.pivot _ _ g
  exact w.full.width g.order.le hp.all

theorem Base.of_cycle (c : Cycle s ℓ) (hf : Full (body s ℓ)) (he : 2*π ∈ s) (o : Point) :
    Base (relative (body s ℓ) o) (closed s) := by
  refine ⟨closed_ok c,hf.relative o,rel_compact (Polygon.compact _ _) o,
    rel_convex (Polygon.convex _ _) o,?_,fun _ _ h => ⟨_,(cycle_pivot c h).rel o⟩⟩
  intro x hx
  apply Edge.rel
  rcases Finset.mem_insert.mp hx with e | h
  · subst x
    obtain ⟨a,b,ha,hb,ht⟩ := (cycle_edge c he).endpoints
    exact ⟨_,_,incoming_end.mp ha,outgoing_end.mp hb,by rwa [tangent_end,tangent_end] at ht⟩
  · exact cycle_edge c (by simpa [he] using h)

theorem Base.rev (w : Base B s) (k : ℝ) : Base (mirror k '' B) (reverse s) := by
  refine ⟨w.list.rev,w.full.mirror k,Reversal.compact w.compact k,Reversal.convex w.convex k,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (w.edge _ hy).rev k
  · intro L R h
    have he := h.rev
    rw [reverse_reverse] at he
    obtain ⟨b,hb⟩ := w.pivot _ _ he
    exact ⟨_,by simpa only [back_back] using hb.rev k⟩

end Prismatoid.Events

