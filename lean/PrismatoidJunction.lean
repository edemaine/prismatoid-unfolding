import PrismatoidPose

/-!
Intersections of physical walls. On two distinct directions less
than a half-turn apart, the two supporting planes and the height
determine the point uniquely. Each retained rib is thus exactly a
whole intersection of faces.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {B A : Set Point} {x y z h : ℝ} {a b : Point} {p q : Space}

theorem two_directions (ho : x < y) (hw : y-x < π)
    (hx : proj x a = proj x b) (hy : proj y a = proj y b) : a = b := by
  have hpos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ho) hw
  rw [proj_rotate y x a,proj_rotate y x b,hx,add_right_inj] at hy
  exact point_equal hx (mul_right_cancel₀ hpos.ne' hy)

theorem cross_section (hh : 0 < h) (ho : x < y) (hw : y-x < π)
    (ha : p ∈ wall B A h x) (hb : p ∈ wall B A h y)
    (hc : q ∈ wall B A h x) (hd : q ∈ wall B A h y)
    (he : p.2 = q.2) : p = q := by
  apply Prod.ext _ he
  apply two_directions ho hw
  · rw [wall_plane hh ha,wall_plane hh hc,he]
  · rw [wall_plane hh hb,wall_plane hh hd,he]

theorem common_rib (hh : 0 < h) (ho : x < y) (hw : y-x < π)
    (hb : Supports B x b) (ha : Supports A x a)
    (hb' : Supports B y b) (ha' : Supports A y a) :
    wall B A h y ∩ wall B A h x = segment ℝ (lift 0 b) (lift h a) := by
  ext p
  have inc (q : Space) (hq : q ∈ segment ℝ (lift 0 b) (lift h a)) :
      q ∈ wall B A h y ∩ wall B A h x :=
    ⟨mem_wall.mpr ⟨_,_,hb',ha',hq⟩,mem_wall.mpr ⟨_,_,hb,ha,hq⟩⟩
  constructor
  · rintro ⟨hy,hx⟩
    obtain ⟨b',a',_,_,u,v,hu,hv,he,hp⟩ := mem_wall.mp hx
    let q := u • lift 0 b + v • lift h a
    have hq : q ∈ segment ℝ (lift 0 b) (lift h a) := ⟨u,v,hu,hv,he,rfl⟩
    have hq' := inc q hq
    have hz : p.2 = q.2 := by rw [← hp]; rfl
    rwa [cross_section hh ho hw hx hy hq'.2 hq'.1 hz]
  · exact inc p

theorem lower_edge (hh : 0 < h) (ha : Supports A x a) (B : Set Point) :
    wall B A h x ∩ layer B 0 = layer (exposed B x) 0 := by
  ext p
  constructor
  · rintro ⟨hp,hb⟩
    have hz := (layer_mem.mp hb).2
    exact layer_mem.mpr ⟨wall_base hh hp hz,hz⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨mem_wall.mpr ⟨b,a,hb,ha,left_mem_segment _ _ _⟩,⟨b,hb.1,rfl⟩⟩

theorem higher_edge (hh : 0 < h) (hb : Supports B x b) (A : Set Point) :
    layer A h ∩ wall B A h x = layer (exposed A x) h := by
  ext p
  constructor
  · rintro ⟨ha,hp⟩
    have hz := (layer_mem.mp ha).2
    exact layer_mem.mpr ⟨wall_top hh hp hz,hz⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha.1,rfl⟩,mem_wall.mpr ⟨b,a,hb,ha,right_mem_segment _ _ _⟩⟩

def EdgeSegment (S : Set Space) := ∃ p q : Space, p ≠ q ∧ S = segment ℝ p q

theorem rib_edge (hh : 0 < h) (a b : Point) : EdgeSegment (segment ℝ (lift 0 b) (lift h a)) := by
  exact ⟨_,_,fun he => hh.ne (congrArg Prod.snd he),rfl⟩

theorem exposed_edge (hc : Convex ℝ A) (he : Edge A x) (z : ℝ) :
    EdgeSegment (layer (exposed A x) z) := by
  obtain ⟨a,b,ha,hb,ht⟩ := he.endpoints
  have he' : exposed A x = segment ℝ a b := Set.ext (fun _ => exposed_segment hc ha hb)
  refine ⟨lift z a,lift z b,?_,?_⟩
  · exact fun e => ht.ne (congrArg (fun p : Space => tangent x p.1) e)
  · rw [he',layer,(lift_aff z).segment]

variable {F G : Space → Point} {S T : Set Space} {U : Set Point}

/-- The entire intersection of the two original faces is one
nondegenerate segment. Its two pointwise images coincide with U. -/
def Seam (S T : Set Space) (F G : Space → Point) (U : Set Point) :=
  EdgeSegment (S ∩ T) ∧ Set.EqOn F G (S ∩ T) ∧ F '' (S ∩ T) = U

theorem Aff.eq_on (hf : Aff F) (hg : Aff G) (ha : F p = G p) (hb : F q = G q) :
    Set.EqOn F G (_root_.segment ℝ p q) := by
  rintro _ ⟨u,v,_,_,he,rfl⟩
  rw [hf _ _ _ _ he,hg _ _ _ _ he,ha,hb]

theorem seam_rib (hh : 0 < h) (hi : S ∩ T = segment ℝ (lift 0 b) (lift h a))
    (hf : Aff F) (hg : Aff G) (h₀ : F (lift 0 b) = G (lift 0 b))
    (h₁ : F (lift h a) = G (lift h a))
    (hu : segment ℝ (F (lift 0 b)) (F (lift h a)) = U) : Seam S T F G U := by
  rw [Seam,hi,hf.segment]
  exact ⟨rib_edge hh a b,hf.eq_on hg h₀ h₁,hu⟩

end Prismatoid.Solid

