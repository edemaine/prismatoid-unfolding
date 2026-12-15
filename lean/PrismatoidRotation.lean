import PrismatoidMotion

/-!
The extrema, edge lists, and signed support gap transform
equivariantly when the chosen normal is made horizontal.
-/

noncomputable section

namespace Prismatoid.Footprint

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Motion Circular

variable {A B : Set Point} {x y a : ℝ} {p : Point}

theorem spin_proj (a x : ℝ) (p : Point) :
    proj x ((spin a).f p) = proj (x+a) p := by
  change cos x * proj a p + sin x * tangent a p = _
  rw [proj_rotate (x+a) a p,add_sub_cancel_right]
  ring

theorem shifted_proj (a x : ℝ) (p : Point) :
    proj (wrap a x) ((spin a).f p) = proj x p := by
  rw [wrap_proj,spin_proj,sub_add_cancel]

theorem shifted_tangent (a x : ℝ) (p : Point) :
    tangent (wrap a x) ((spin a).f p) = tangent x p := by
  rw [tangent,tangent,spin_proj]
  unfold wrap
  split
  · rw [show x-a+2*π+π/2+a = x+π/2+2*π by ring]
    simp [proj]
  · rw [show x-a+π/2+a = x+π/2 by ring]

theorem rotate_set (P : CapSet A) (a : ℝ) : CapSet ((spin a).f '' A) := by
  classical
  obtain ⟨f,hf⟩ := P.finite
  refine ⟨⟨f.image (spin a).f,?_⟩,P.nonempty.image _⟩
  rw [hf,(spin a).aff.convex_hull,Finset.coe_image]

theorem spun (P : Footprint A) (a : ℝ) : Footprint ((spin a).f '' A) := by
  refine ⟨rotate_set P.toCapSet a,?_⟩
  · intro x
    obtain ⟨p,hp,q,hq,he⟩ := P.full (x+a)
    exact ⟨_,mem_image_of_mem _ hp,_,mem_image_of_mem _ hq,by rwa [spin_proj,spin_proj]⟩

theorem shifted_support (a x : ℝ) (p : Point) (A : Set Point) :
    Supports ((spin a).f '' A) (wrap a x) ((spin a).f p) ↔ Supports A x p := by
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨by obtain ⟨q,hq,h⟩ := hp; exact (spin a).inj h ▸ hq,fun q hq => ?_⟩
    simpa only [shifted_proj] using he _ (mem_image_of_mem _ hq)
  · rintro ⟨hp,he⟩
    refine ⟨mem_image_of_mem _ hp,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [shifted_proj,shifted_proj]
    exact he q hq

theorem shifted_incoming (a : ℝ) (h : Incoming A x p) :
    Incoming ((spin a).f '' A) (wrap a x) ((spin a).f p) := by
  refine ⟨(shifted_support _ _ _ _).mpr h.1,?_⟩
  rintro q hq
  obtain ⟨b,_,rfl⟩ := hq.1
  rw [shifted_tangent,shifted_tangent]
  exact h.2 _ ((shifted_support _ _ _ _).mp hq)

theorem shifted_outgoing (a : ℝ) (h : Outgoing A x p) :
    Outgoing ((spin a).f '' A) (wrap a x) ((spin a).f p) := by
  refine ⟨(shifted_support _ _ _ _).mpr h.1,?_⟩
  rintro q hq
  obtain ⟨b,_,rfl⟩ := hq.1
  rw [shifted_tangent,shifted_tangent]
  exact h.2 _ ((shifted_support _ _ _ _).mp hq)

theorem spun_edge (P : Footprint A) (a x : ℝ) :
    Edge ((spin a).f '' A) (wrap a x) ↔ Edge A x := by
  rw [← (P.spun a).positive,← P.positive,CapSet.len,CapSet.len,
    same_incoming ((P.spun a).left_in _) (shifted_incoming a (P.left_in x)),
    same_outgoing ((P.spun a).right_out _) (shifted_outgoing a (P.right_out x)),
    shifted_tangent,shifted_tangent]

theorem spun_edges (P : Footprint A) (ha : a ∈ Icc 0 (2*π)) :
    (P.spun a).edges = P.edges.image (wrap a) := by
  ext y
  constructor
  · intro hy
    have hr := (P.spun a).edge_range hy
    have ha' : back a ∈ Icc 0 (2*π) := ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
    have he : wrap a (wrap (back a) y) = y := by simpa only [back_back] using wrap_back ha' hr
    refine Finset.mem_image.mpr ⟨_,P.mem_edges.mpr ⟨wrap_range ha' hr,?_⟩,he⟩
    rw [← P.spun_edge a,he]
    exact (P.spun a).edge_at hy
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (P.spun a).mem_edges.mpr ⟨wrap_range ha (P.edge_range hx),
      (P.spun_edge a x).mpr (P.edge_at hx)⟩

theorem spun_support (P : CapSet A) (a x : ℝ) :
    support ((spin a).f '' A) (wrap a x) = support A x := by
  have hp := (P.left_in x).1
  rw [support_eq ((shifted_support a x _ _).mpr hp),support_eq hp,shifted_proj]

theorem spun_score (P : Footprint B) (Q : CapSet A) (a x : ℝ) :
    score ((spin a).f '' B) ((spin a).f '' A) (wrap a x) = score B A x := by
  rw [score,score,spun_support Q,spun_support P.toCapSet]

theorem relative_score (P : Footprint B) (Q : CapSet A) (o : Point) (x : ℝ) :
    score (relative B o) (relative A o) x = score B A x := by
  have hp := (P.left_in x).1
  have hq := (Q.left_in x).1
  rw [score,score,support_eq (rel_support o hq),support_eq (rel_support o hp),support_eq hq,
    support_eq hp,proj_sub,proj_sub,sub_sub_sub_cancel_right]

end Prismatoid.Footprint

