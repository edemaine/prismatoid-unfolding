import PrismatoidGauge

/-!
Replace one closed part of a union by a smaller convex part.
The radial map is the identity on its overlap with the rest,
so it extends continuously and bijectively to the whole union.
-/

noncomputable section

namespace Prismatoid.Disks

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {S T U : Set Point} {f : Point → Point}

theorem homeo_of_bijOn (hc : IsCompact S) (hf : ContinuousOn f S) (hb : BijOn f S T) :
    Nonempty (S ≃ₜ T) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let e : S ≃ T := hb.equiv f
  have he : Continuous e := by
    exact (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk (fun x => hb.mapsTo x.property)
  exact ⟨he.homeoOfEquivCompactToT2⟩

theorem paste (hs : Body S) (ht : Body T) (hi : T ⊆ S) (hu : IsCompact U)
    (h : S ∩ U ⊆ frontier S ∩ T) :
    Nonempty ((S ∪ U : Set Point) ≃ₜ (T ∪ U : Set Point)) := by
  classical
  obtain ⟨e,he,hi'⟩ := common_boundary hs ht hi
  let f : Point → Point := fun x => if x ∈ S then e x else x
  have h₁ : EqOn f e S := fun _ hx => ite_eq_left hx
  have h₂ : EqOn f id U := by
    intro x hx
    unfold f
    split
    · rename_i hy
      exact hi' _ (h ⟨hy,hx⟩)
    · rfl
  have hf : ContinuousOn f (S ∪ U) :=
    (e.continuous.continuousOn.congr h₁).union_of_isClosed
      (continuous_id.continuousOn.congr h₂) hs.closed hu.isClosed
  have hm : MapsTo f S T := by
    intro x hx
    rw [h₁ hx,← he]
    exact mem_image_of_mem _ hx
  have hh (x y : Point) (hx : x ∈ S) (hy : y ∈ U) (he' : f x = f y) : x = y := by
    have hsy : y ∈ S := by
      have h' := hi (hm hx)
      rw [he',h₂ hy] at h'
      exact h'
    exact e.injective ((h₁ hx).symm.trans (he'.trans (h₁ hsy)))
  apply homeo_of_bijOn (hs.compact.union hu) hf
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases hx with hx | hx
    · exact Or.inl (hm hx)
    · exact Or.inr (by rwa [h₂ hx])
  · intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact e.injective ((h₁ hx).symm.trans (hxy.trans (h₁ hy)))
    · exact hh _ _ hx hy hxy
    · exact (hh _ _ hy hx hxy.symm).symm
    · exact (h₂ hx).symm.trans (hxy.trans (h₂ hy))
  · intro y hy
    rcases hy with hy | hy
    · rw [← he] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      exact ⟨x,Or.inl hx,h₁ hx⟩
    · exact ⟨y,Or.inr hy,h₂ hy⟩

theorem Disk.pull (ht : Disk T) (he : Nonempty (S ≃ₜ T)) : Disk S := by
  obtain ⟨e⟩ := he
  obtain ⟨g⟩ := ht
  exact ⟨e.trans g⟩

end Prismatoid.Disks

