import PrismatoidDisk

/-!
Relate the coordinate definition of a facet to the topological
boundary. The convex hull has interior. Every boundary point
maximizes some nonconstant affine functional, and a proper exposed
face lies entirely on the boundary.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Disks Directions

open scoped Topology

variable {K S : Set Space} {p : Space} {f : Space → ℝ} {B A : Set Point} {h : ℝ}

theorem hull_inside (hb : (interior B).Nonempty) (ha : (interior A).Nonempty)
    (hh : 0 < h) : (interior (hull B A h)).Nonempty := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨a,ha⟩ := ha
  let mid (z : ℝ) := (1-z/h) • b + (z/h) • a
  let d (p : Space) := p.1-mid p.2
  let U := {p : Space | p.2 ∈ Ioo 0 h ∧ b+d p ∈ interior B ∧ a+d p ∈ interior A}
  have ho : IsOpen U := by
    have hc : Continuous d := by unfold d mid; fun_prop
    exact (isOpen_Ioo.preimage continuous_snd).inter
      ((isOpen_interior.preimage (continuous_const.add hc)).inter
        (isOpen_interior.preimage (continuous_const.add hc)))
  have hu : U ⊆ hull B A h := by
    rintro p ⟨hz,hb',ha'⟩
    have hl := (div_pos hz.1 hh).le
    have hr := (div_lt_one hh).mpr hz.2
    refine mem_hull.mpr ⟨_,interior_subset hb',_,interior_subset ha',
      1-p.2/h,p.2/h,sub_nonneg.mpr hr.le,hl,sub_add_cancel _ _,?_⟩
    apply Prod.ext
    · change (1-p.2/h) • (b+d p) + (p.2/h) • (a+d p) = p.1
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,sub_add_cancel,one_smul]
      exact add_sub_cancel _ _
    · simp [lift,div_mul_cancel₀ _ hh.ne']
  refine ⟨(mid (h/2),h/2),interior_maximal hu ho ?_⟩
  have hd : d (mid (h/2),h/2) = 0 := sub_self _
  exact ⟨⟨half_pos hh,half_lt_self hh⟩,by rwa [hd,add_zero],by rwa [hd,add_zero]⟩

theorem Aff.local_constant (hf : Aff f) (hp : p ∈ peak K f) (hi : p ∈ interior K)
    (q : Space) : f q = f p := by
  let g (t : ℝ) := (1-t) • p+t • q
  have hc : Continuous g := by unfold g; fun_prop
  have hm : g 0 ∈ interior K := by simpa [g] using hi
  have ho : g ⁻¹' K ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hm)
  have hn : (fun t : ℝ => -t) ⁻¹' (g ⁻¹' K) ∈ 𝓝 (0 : ℝ) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa using ho)
  obtain ⟨t,ht,h₁,h₂⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))
      (nhdsWithin_le_nhds (Filter.inter_mem ho hn)))
  have h₃ := hp.2 (g t) h₁
  have h₄ := hp.2 (g (-t)) h₂
  unfold g at h₃ h₄
  rw [hf _ _ _ _ (sub_add_cancel _ _),smul_eq_mul,smul_eq_mul] at h₃ h₄
  exact mul_left_cancel₀ ht.1.ne' (show t*f q = t*f p by linarith only [h₃,h₄])

theorem Facet.frontier (he : Facet K S) : S ⊆ _root_.frontier K := by
  obtain ⟨_,hn,f,hf,rfl⟩ := he
  intro p hp
  refine ⟨subset_closure hp.1,fun hi => hn (Set.Subset.antisymm (peak_subset _ _) ?_)⟩
  exact fun q hq => (peak_iff hp).mpr ⟨hq,hf.local_constant hp hi q⟩

theorem has_support (hc : Convex ℝ K) (hk : IsClosed K) (hi : (interior K).Nonempty)
    (hp : p ∈ frontier K) : ∃ f : Space → ℝ, Aff f ∧ p ∈ peak K f ∧ peak K f ≠ K := by
  obtain ⟨g,hn,he⟩ := geometric_hahn_banach_of_nonempty_interior_point hc hp.2 hi
  have hg : Aff ⇑g := by
    intro a b u v _
    rw [map_add,map_smul,map_smul]
  refine ⟨g,hg,⟨hk.closure_eq ▸ hp.1,he⟩,?_⟩
  intro h
  obtain ⟨q,hq⟩ := hi
  have ht (r : Space) := hg.local_constant
    (show q ∈ peak K g by rw [h]; exact interior_subset hq) hq r
  apply hn
  apply DFunLike.ext
  intro r
  exact (ht r).trans ((ht 0).symm.trans (map_zero g))

theorem Aff.continuous_space {G : Space → Space} (hG : Aff G) : Continuous G := by
  have h : Aff (Prod.snd : Space → ℝ) := fun _ _ _ _ _ => rfl
  exact (fst_aff.comp hG).continuous_point.prodMk (h.comp hG).continuous_real

theorem frontier_preimage (m : Motion) (K : Set Space) :
    m.over ⁻¹' frontier K = frontier (m.over ⁻¹' K) := by
  let e : Space ≃ Space := Equiv.ofBijective _ ⟨m.over_inj,m.over_onto⟩
  have ha : Aff e.symm := m.over_aff.inverse e.left_inv e.right_inv
  let g : Space ≃ₜ Space := ⟨e,m.over_aff.continuous_space,ha.continuous_space⟩
  exact g.preimage_frontier K

end Prismatoid.Solid

