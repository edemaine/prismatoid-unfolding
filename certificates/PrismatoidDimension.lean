import PrismatoidPeak

/-!
Dimension tests using only the original coordinates. A cap has
positive width in all horizontal directions. A side face is
two-dimensional when either horizontal support contains an edge.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions

variable {B A : Set Point} {h x z : ℝ} {a b : Point} {p q r s : Space} {S T : Set Space}

theorem edge_thin (he : EdgeSegment S) : Thin S := by
  obtain ⟨p,q,_,rfl⟩ := he
  exact ⟨p,q,Set.Subset.rfl⟩

theorem thin_empty : Thin ∅ := ⟨0,0,empty_subset _⟩

theorem thin_singleton (p : Space) : Thin {p} := ⟨p,p,by rw [segment_same]⟩

theorem thin_segment (p q : Space) : Thin (segment ℝ p q) := ⟨p,q,Set.Subset.rfl⟩

theorem not_thin_layer (hA : Full A) (z : ℝ) : ¬Thin (layer A z) := by
  rintro ⟨p,q,h⟩
  obtain ⟨x,hx⟩ := same_projection p.1 q.1
  obtain ⟨a,ha,b,hb,he⟩ := hA x
  have ht (r : Space) (hr : r ∈ layer A z) : proj x r.1 = proj x q.1 := by
    obtain ⟨u,v,_,_,e,rfl⟩ := h hr
    rw [Prod.fst_add,Prod.smul_fst,Prod.smul_fst,proj_linear,hx,← add_mul,e,one_mul]
  exact he.ne ((ht (lift z a) ⟨a,ha,rfl⟩).trans (ht (lift z b) ⟨b,hb,rfl⟩).symm)

theorem flat_segment (he : p.2 = q.2) (hr : r ∈ segment ℝ p q) : r.2 = q.2 := by
  obtain ⟨u,v,_,_,e,rfl⟩ := hr
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,he,← add_mul,e,one_mul]

theorem height_inj (he : p.2 ≠ q.2) (hr : r ∈ segment ℝ p q)
    (hs : s ∈ segment ℝ p q) (hz : r.2 = s.2) : r = s := by
  obtain ⟨u,v,_,_,h,rfl⟩ := hr
  obtain ⟨u',v',_,_,h',rfl⟩ := hs
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul] at hz
  rw [show v = 1-u by linarith,show v' = 1-u' by linarith] at hz
  have hu : u = u' := mul_right_cancel₀ (sub_ne_zero.mpr he)
    (show u*(p.2-q.2) = u'*(p.2-q.2) by linarith only [hz])
  rw [hu,show v = v' by linarith]

theorem thin_fibers (h : Thin S) (hp : p ∈ S) (hq : q ∈ S) (he : p.2 ≠ q.2)
    (hr : r ∈ S) (hs : s ∈ S) (hz : r.2 = s.2) : r = s := by
  obtain ⟨m,n,h⟩ := h
  have hn : m.2 ≠ n.2 := fun e => he ((flat_segment e (h hp)).trans (flat_segment e (h hq)).symm)
  exact height_inj hn (h hr) (h hs) hz

theorem wall_low (hb : Supports B x b) (ha : Supports A x a) (h : ℝ) :
    lift 0 b ∈ wall B A h x := mem_wall.mpr ⟨_,_,hb,ha,left_mem_segment _ _ _⟩

theorem wall_high (hb : Supports B x b) (ha : Supports A x a) (h : ℝ) :
    lift h a ∈ wall B A h x := mem_wall.mpr ⟨_,_,hb,ha,right_mem_segment _ _ _⟩

theorem thick_wall_low (hh : 0 < h) (he : Edge B x) (ha : Supports A x a) :
    ¬Thin (wall B A h x) := by
  obtain ⟨b,d,hb,hd,ht⟩ := he.endpoints
  intro hw
  have hn : (lift 0 b).2 ≠ (lift h a).2 := hh.ne
  have hu := thin_fibers hw (wall_low hb.1 ha h) (wall_high hb.1 ha h) hn
    (wall_low hb.1 ha h) (wall_low hd.1 ha h) rfl
  exact ht.ne (congrArg (fun p : Space => tangent x p.1) hu)

theorem thick_wall_high (hh : 0 < h) (he : Edge A x) (hb : Supports B x b) :
    ¬Thin (wall B A h x) := by
  obtain ⟨a,d,ha,hd,ht⟩ := he.endpoints
  intro hw
  have hn : (lift 0 b).2 ≠ (lift h a).2 := hh.ne
  have hu := thin_fibers hw (wall_low hb ha.1 h) (wall_high hb ha.1 h) hn
    (wall_high hb ha.1 h) (wall_high hb hd.1 h) rfl
  exact ht.ne (congrArg (fun p : Space => tangent x p.1) hu)

theorem single_wall (hb : ∀ p, Supports B x p ↔ p = b)
    (ha : ∀ q, Supports A x q ↔ q = a) (h : ℝ) :
    wall B A h x = segment ℝ (lift 0 b) (lift h a) := by
  ext p
  simp only [mem_wall,hb,ha]
  exact ⟨fun ⟨_,_,e,f,hp⟩ => by rwa [← e,← f],fun hp => ⟨_,_,rfl,rfl,hp⟩⟩

theorem thin_exposed (hc : Convex ℝ A)
    (ha : Incoming A x a) (hb : Outgoing A x b) (z : ℝ) :
    Thin (layer (exposed A x) z) := by
  have he : exposed A x = segment ℝ a b := Set.ext (fun _ => exposed_segment hc ha hb)
  rw [he,layer,(lift_aff z).segment]
  exact thin_segment _ _

end Prismatoid.Solid

