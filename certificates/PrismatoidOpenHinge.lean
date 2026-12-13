import PrismatoidLayout

/-!
At a leaf attachment, the open hinge becomes interior to the
union. Its endpoints stay on the boundary. For either endpoint,
a disk around it would connect both pieces to a point just beyond
the hinge, using two short segments missing the hinge.
-/

noncomputable section

namespace Prismatoid.Disks

open Set Metric AffineMap Solid Directions

variable {S T U : Set Point} {a b p z : Point} {x d : ℝ}

theorem inside_hinge (hs : Body S) (ht : Body T) (hne : a ≠ b)
    (he : S ∩ T = segment ℝ a b) : openSegment ℝ a b ⊆ interior (S ∪ T) := by
  obtain ⟨C,hc,hl,hr,hi,hu⟩ := bridge hs ht hne he
  obtain ⟨p,hp⟩ := hl.inside
  obtain ⟨q,hq⟩ := hr.inside
  rw [interior_inter] at hp hq
  obtain ⟨z,hz,h₁,h₂⟩ :=
    isPreconnected_closed_iff.mp hc.convex.interior.isPreconnected S T
      hs.compact.isClosed ht.compact.isClosed (interior_subset.trans hu)
      ⟨_,hp.1,interior_subset hp.2⟩ ⟨_,hq.1,interior_subset hq.2⟩
  have h : z ∈ segment ℝ a b := he ▸ (show z ∈ S ∩ T from ⟨h₁,h₂⟩)
  rw [segment_eq_image_lineMap] at h
  have hz' := image_subset_range _ _ h
  rw [he] at hi
  apply Set.Subset.trans (openSegment_subset_union a b hz')
  apply Set.Subset.trans _ (interior_mono hu)
  exact insert_subset_iff.mpr ⟨hz,union_subset
    (hc.convex.openSegment_self_interior_subset_interior (hi (left_mem_segment _ _ _)) hz)
    (hc.convex.openSegment_interior_self_subset_interior hz (hi (right_mem_segment _ _ _)))⟩

theorem off_near (hs : Body S) (ha : a ∈ S) (hd : 0 < d) (x : ℝ) :
    ∃ p ∈ S, p ∈ ball a d ∧ proj x p ≠ proj x a := by
  have hh : a ∈ closure (interior S) := by
    rw [hs.convex.closure_interior_eq_closure_of_nonempty_interior hs.inside]
    exact subset_closure ha
  obtain ⟨p,hp,hi⟩ := mem_closure_iff.mp hh _ isOpen_ball (mem_ball_self hd)
  have h : (interior (S ∩ ball a d)).Nonempty := by
    rw [interior_inter,isOpen_ball.interior_eq]
    exact ⟨p,hi,hp⟩
  obtain ⟨q,⟨hq,hq'⟩,h₁⟩ := off_line (full_of_interior h) x (proj x a)
  exact ⟨q,hq,hq',h₁⟩

theorem miss_hinge (he : proj x a = proj x b) (hz : proj x z = proj x a)
    (hz' : z ∉ segment ℝ a b) (hp : proj x p ≠ proj x a) :
    Disjoint (segment ℝ p z) (segment ℝ a b) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨u,v,hu,hv,e,rfl⟩ h
  have h₁ := (flat_projection he h).trans he.symm
  rw [Petals.proj_linear,hz] at h₁
  have h₂ : u*(proj x p-proj x a) = 0 := by
    linarith only [h₁,congrArg (fun t => t*proj x a) e]
  have h₃ := (mul_eq_zero.mp h₂).resolve_right (sub_ne_zero.mpr hp)
  rw [h₃,show v = 1 by linarith,zero_smul,one_smul,zero_add] at h
  exact hz' h

theorem blocked (hs : IsClosed S) (ht : IsClosed T)
    (he : S ∩ T = segment ℝ a b) (h : ball a d ⊆ S ∪ T)
    (hx : proj x a = proj x b) (hz : proj x z = proj x a) (hz' : z ∉ segment ℝ a b)
    (hd : z ∈ ball a d) (hp : p ∈ S) (hp' : p ∈ ball a d) (hp'' : proj x p ≠ proj x a) :
    z ∉ T := by
  intro ht'
  obtain ⟨w,hw,hw'⟩ := isPreconnected_closed_iff.mp (convex_segment p z).isPreconnected
    S T hs ht (((convex_ball _ _).segment_subset hp' hd).trans h)
    ⟨_,left_mem_segment _ _ _,hp⟩ ⟨_,right_mem_segment _ _ _,ht'⟩
  exact Set.disjoint_left.mp (miss_hinge hx hz hz' hp'') hw (he ▸ hw')

theorem end_exposed (hs : Body S) (ht : Body T) (hu : IsClosed U) (ht' : T ⊆ U)
    (hne : a ≠ b) (he : S ∩ T = segment ℝ a b) (he' : S ∩ U ⊆ T) :
    a ∉ interior (S ∪ U) := by
  intro hi
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨x,hx⟩ := Directions.same_projection a b
  obtain ⟨t,ht₀,hz,_⟩ := Aff.small (show a ∈ interior (ball a d) by
    rw [isOpen_ball.interior_eq]; exact mem_ball_self hd) (a+(a-b)) a
  let z := lineMap a b (-t)
  have hz₁ : z ∈ ball a d := by
    rwa [show z = a+t • (a+(a-b)-a) by unfold z; rw [lineMap_apply_module]; module]
  have hz₂ : proj x z = proj x a := by unfold z; rw [proj_line,hx]; ring
  have hz₃ : z ∉ segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    rintro ⟨s,hs,eq⟩
    have e : s = -t := lineMap_injective ℝ hne eq
    exact (neg_lt_zero.mpr ht₀).not_ge (e ▸ hs.1)
  have ha : a ∈ S ∩ T := he.symm ▸ left_mem_segment ℝ a b
  have e : S ∩ U = segment ℝ a b := by
    rw [← he]
    exact Set.Subset.antisymm (fun _ hw => ⟨hw.1,he' hw⟩) (inter_subset_inter_right _ ht')
  obtain ⟨p,hp,hp',hp''⟩ := off_near hs ha.1 hd x
  obtain ⟨q,hq,hq',hq''⟩ := off_near ht ha.2 hd x
  rcases h hz₁ with h₁ | h₁
  · exact blocked hu hs.compact.isClosed ((inter_comm _ _).trans e) (by rwa [union_comm])
      hx hz₂ hz₃ hz₁ (ht' hq) hq' hq'' h₁
  · exact blocked hs.compact.isClosed hu e h hx hz₂ hz₃ hz₁ hp hp' hp'' h₁

end Prismatoid.Disks

