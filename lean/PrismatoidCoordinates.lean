import PrismatoidPolygon

/-!
Changes of pivot in the plane. The support comparisons use the original
lid vertex as origin. The arc test uses the common bottom pivot of
each fan. These translations identify the two coordinate systems.
-/

noncomputable section

namespace Prismatoid.Coordinates

open Set Real Petals Sectors ArcTest FanMotion Polygon

variable {A B : Set Point} {o p a b c : Point} {x h : ℝ}

def relative (A : Set Point) (o : Point) := {z | o+z ∈ A}

theorem relative_eq (A : Set Point) (o : Point) : relative A o = (· - o) '' A := by
  ext z
  constructor
  · intro h
    exact ⟨o+z,h,add_sub_cancel_left _ _⟩
  · rintro ⟨p,hp,rfl⟩
    simpa [relative] using hp

theorem rel_mem : p-o ∈ relative A o ↔ p ∈ A := by simp [relative]

theorem rel_compact (hc : IsCompact A) (o : Point) : IsCompact (relative A o) := by
  rw [relative_eq]
  exact hc.image (continuous_id.sub continuous_const)

theorem rel_convex (hv : Convex ℝ A) (o : Point) : Convex ℝ (relative A o) := by
  intro p hp q hq u v hu hvr huv
  change o+(u • p + v • q) ∈ A
  have hh := hv (show o+p ∈ A from hp) (show o+q ∈ A from hq) hu hvr huv
  have he : o+(u • p + v • q) = u • (o+p) + v • (o+q) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,huv,one_smul]
  rwa [he]

theorem proj_sub (x : ℝ) (a b : Point) : proj x (a-b) = proj x a - proj x b := by
  unfold proj
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring

theorem tangent_sub (x : ℝ) (a b : Point) : tangent x (a-b) = tangent x a-tangent x b :=
  proj_sub _ _ _

theorem rel_support (o : Point) (ha : Supports A x a) : Supports (relative A o) x (a-o) := by
  refine ⟨rel_mem.mpr ha.1,?_⟩
  intro b hb
  have hp := ha.2 _ (show o+b ∈ A from hb)
  rw [proj_plus] at hp
  rw [proj_sub]
  linarith

theorem orig_support (ha : Supports (relative A o) x a) : Supports A x (o+a) := by
  refine ⟨ha.1,?_⟩
  intro b hb
  have hp := ha.2 _ (rel_mem.mpr hb)
  rw [proj_sub] at hp
  rw [proj_plus]
  linarith

theorem rel_outgoing (o : Point) (ha : Outgoing A x a) : Outgoing (relative A o) x (a-o) := by
  refine ⟨rel_support _ ha.1,?_⟩
  intro z hz
  have ht := ha.2 _ (orig_support hz)
  rw [tangent_plus] at ht
  rw [tangent_sub]
  linarith

theorem rel_incoming (o : Point) (ha : Incoming A x a) : Incoming (relative A o) x (a-o) := by
  refine ⟨rel_support _ ha.1,?_⟩
  intro z hz
  have ht := ha.2 _ (orig_support hz)
  rw [tangent_plus] at ht
  rw [tangent_sub]
  linarith

theorem rel_at_pivot (hb : Supports B x b) : Supports (relative B b) x 0 := by
  simpa using rel_support b hb

theorem orig_located (w : located (relative B o) (relative A o) h x (p-o)) :
    located B A h x p := by
  obtain ⟨b,a,t,d,h'⟩ := w
  have he : difference x (o+b) (o+a) = difference x b a := by
    simp [difference,proj_plus]
  refine ⟨o+b,o+a,t,d,orig_support h'.base,orig_support h'.lid,h'.pos,h'.le,?_,?_,?_⟩
  · rw [sub_eq_iff_eq_add.mp h'.place]
    module
  · rw [he]
    exact h'.amount
  · rw [he]
    exact h'.exact

/-- The base pivot is supported throughout the gap, even when
one end of the interval is a comparison direction. -/
theorem support_interval (ha : Supports B x b) {y : ℝ} (hb : Supports B y b)
    (ho : x < y) (hw : y-x < π) :
    ∀ t ∈ Icc x y, Supports (relative B b) t 0 :=
  fun _ ht => rel_at_pivot (exposed_between ha hb ho hw ht)

theorem tri_change :
    p ∈ triangle a b c ↔ p-o ∈ triangle (a-o) (b-o) (c-o) := by
  rw [triangle,triangle,← convexJoin_singleton_segment,← convexJoin_singleton_segment]
  simp only [mem_convexJoin,mem_singleton_iff,exists_eq_left]
  constructor
  · rintro ⟨z,hz,hp⟩
    have shifted (x y w : Point) (hxy : w ∈ segment ℝ x y) :
        w-o ∈ segment ℝ (x-o) (y-o) := by
      obtain ⟨u,v,hu,hv,he,rfl⟩ := hxy
      exact ⟨u,v,hu,hv,he,by rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]⟩
    exact ⟨z-o,shifted _ _ _ hz,shifted _ _ _ hp⟩
  · rintro ⟨z,hz,hp⟩
    have shifted (x y w : Point) (hxy : w-o ∈ segment ℝ (x-o) (y-o)) :
        w ∈ segment ℝ x y := by
      obtain ⟨u,v,hu,hv,he,hv'⟩ := hxy
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul] at hv'
      exact ⟨u,v,hu,hv,he,sub_left_inj.mp hv'⟩
    refine ⟨o+z,shifted _ _ _ (by simpa using hz),shifted _ _ _ (by simpa using hp)⟩

theorem tri_cycle : triangle a b c = triangle c a b := by
  unfold triangle
  congr 1
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem tri_pivot (o p a b : Point) :
    p ∈ triangle a b o ↔ p-o ∈ triangle 0 (a-o) (b-o) := by
  rw [tri_cycle,tri_change (o := o),sub_self]

theorem rib_eq : p-o ∈ rib (a-o) ↔ p ∈ segment ℝ o a := by
  constructor
  · rintro ⟨t,ht,he⟩
    refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,?_⟩
    have h' := sub_eq_iff_eq_add.mp he
    rw [h']
    module
  · rintro ⟨u,v,hu,hv,he,rfl⟩
    refine ⟨v,⟨hv,by linarith⟩,?_⟩
    rw [show u = 1-v by linarith]
    module

end Prismatoid.Coordinates
