import PrismatoidLevels
import PrismatoidThinLayout
import PrismatoidParallel

/-!
Place the two caps horizontally. If the first has positive width in
every direction, unfold it by the prescribed-base construction, omitting
the lid when the other cap has no area.
-/

noncomputable section

namespace Prismatoid.Geometry

open Set Solid Euclid

variable {K B A : Set Spec.Space} {b a : Set Point} {h : ℝ}

theorem project_cap (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (hf : finiteHull B)
    (hb : B.Nonempty) (t : ℝ) (ht : ∀ p ∈ B, (g p) 2 = t) :
    ∃ b : Set Point, CapSet b ∧ g '' B = xyz '' layer b t := by
  obtain ⟨S,hs,rfl⟩ := hf
  let project : Spec.Space → Point := fun p => ((g p) 0,(g p) 1)
  have e : ((hs.image project).toFinset : Set Point) = project '' S := (hs.image _).coe_toFinset
  refine ⟨convexHull ℝ (project '' S),⟨⟨(hs.image project).toFinset,by rw [e]⟩,
    convexHull_nonempty_iff.mpr ((convexHull_nonempty_iff.mp hb).image _)⟩,?_⟩
  rw [image_hull,layer_convexHull,xyz_aff.convex_hull,layer,image_image,image_image]
  apply congrArg (convexHull ℝ)
  apply image_congr
  intro p hp
  have he := ht p (subset_convexHull ℝ _ hp)
  exact (inverse3 (g p)).symm.trans (by rw [← he]; rfl)

theorem Layers.position (hp : Layers K B A) :
    ∃ (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (b a : Set Point) (h : ℝ), CapSet b ∧ CapSet a ∧ 0 < h ∧
      K = Layout.restore g '' hull b a h ∧ B = Layout.restore g '' layer b 0 ∧
        A = Layout.restore g '' layer a h := by
  obtain ⟨v,c,d,hn,hl,hc,hd⟩ := hp.orient
  obtain ⟨g,hg⟩ := axis v hn c
  let h := (d-c)/‖v‖
  obtain ⟨b,hb,eb⟩ := project_cap g hp.bottom hp.nonempty 0
    (fun p hh => by rw [hg,hc _ hh,sub_self,zero_div])
  obtain ⟨a,ha,ea⟩ := project_cap g hp.top hp.swap.nonempty h (fun p hh => by rw [hg,hd _ hh])
  have ek : g '' K = xyz '' hull b a h := by
    rw [hp.body,image_hull,image_union,eb,ea,
      hull_eq hb.convex ha.convex hb.nonempty ha.nonempty,xyz_aff.convex_hull,image_union]
  have back (S : Set Spec.Space) (U : Set Space) (e : g '' S = xyz '' U) :
      S = Layout.restore g.symm '' U := by
    rw [Layout.restore_image,← e,image_image]
    simp
  exact ⟨g.symm,b,a,h,hb,ha,div_pos (sub_pos.mpr hl) (norm_pos_iff.mpr hn),
    back _ _ ek,back _ _ eb,back _ _ ea⟩

theorem polygon_base (hb : Footprint b) (ha : CapSet a) (hh : 0 < h)
    (hi : (interior (hull b a h)).Nonempty) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    HasNet (Layout.restore g '' hull b a h) := by
  by_cases hf : Events.Full a
  · have ha' : Footprint a := ⟨ha,hf⟩
    obtain ⟨valid,V,R,tree,H⟩ := uniform_petal hb ha'
    obtain ⟨F,hn⟩ := H h hh
    have M := (hn.realizes tree hb ha' hh).layout (hull_compact hb.compact ha.compact h)
      (hull_convex hb.convex ha.convex h) hi
    exact ⟨M.graphNet g,M.folds g,M.exact_contacts g⟩
  obtain ⟨valid,V,R,H⟩ := open_layout hb ha hf
  obtain ⟨F,M⟩ := H h hh hi
  exact ⟨M.graphNet g,M.folds g,M.exact_contacts g⟩

theorem Layers.unfold_or_segment (hp : Layers K B A) :
    HasNet K ∨ ∃ p q : Spec.Space, B = segment ℝ p q := by
  obtain ⟨g,b,a,h,hb,ha,hh,ek,eb,_⟩ := hp.position
  by_cases hf : Events.Full b
  · left
    have hi := hp.inside
    rw [ek,← (Layout.restore g).image_interior,image_nonempty] at hi
    rw [ek]
    exact polygon_base ⟨hb,hf⟩ ha hh hi g
  right
  obtain ⟨p,q,he⟩ := hb.flat hf
  rw [eb,he,layer,(lift_aff 0).segment,Layout.restore_segment]
  exact ⟨_,_,rfl⟩

end Prismatoid.Geometry

