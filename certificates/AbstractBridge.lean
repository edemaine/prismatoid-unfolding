import PrismatoidBloomAbstract

/-!
# Transfer to the formal abstract

Expose the hinge graph and maps as ordinary witnesses. For the all-height
theorem, identify exposed polygonal pieces with supporting sections so that
both statements use exactly the same notion of face.
-/

noncomputable section

namespace Prismatoid.AbstractBridge

open Spec Set

def flat {K : Set Spec.Space} (T : SimpleGraph (Faces K)) (p : Faces K → Spec.Space → Plane) : Prop :=
  T.IsTree ∧
  (∀ i j, T.Adj i j → affineDimension (i.val ∩ j.val) = 1) ∧
  (∀ i, ∀ x ∈ i.val, ∀ y ∈ i.val, dist (p i x) (p i y) = dist x y) ∧
  (∀ i j, T.Adj i j → ∀ x ∈ i.val ∩ j.val, p i x = p j x) ∧
  (∀ i j, i ≠ j → Disjoint (interior (p i '' i.val)) (interior (p j '' j.val))) ∧
  (∀ i j : Faces K, ∀ x ∈ i.val, ∀ y ∈ j.val, p i x = p j y ↔ x = y ∧
    Relation.EqvGen (fun a b : Faces K => T.Adj a b ∧ x ∈ a.val ∩ b.val) i j) ∧
  ∃ (U : Set Plane) (f : U → Spec.Space), IsNetOf (frontier K) U f ∧
    U = ⋃ i, p i '' i.val ∧ ∀ i, ∀ x ∈ i.val, ∃ hx : p i x ∈ U, f ⟨p i x,hx⟩ = x

def motion {K : Set Spec.Space} (T : SimpleGraph (Faces K)) (p : Faces K → Spec.Space → Plane) : Prop :=
  ∃ f : ℝ → Faces K → Spec.Space → Spec.Space, ∃ e : Plane →ᵃⁱ[ℝ] Spec.Space,
    (∀ i, ContinuousOn (fun z : ℝ × Spec.Space => f z.1 i z.2) (Icc 0 1 ×ˢ i.val)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ i.val, ∀ y ∈ i.val,
      dist (f t i x) (f t i y) = dist x y) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, T.Adj i j → ∀ x ∈ i.val ∩ j.val, f t i x = f t j x) ∧
    (∀ i, ∀ x ∈ i.val, f 0 i x = x ∧ f 1 i x = e (p i x)) ∧
    ContactsDecrease (P := fun i => i.val) f

theorem flatten {K : Set Spec.Space} (D : EdgeUnfolding K) (h : D.Folds) (c : D.NoExtraContacts) :
    flat D.hinges D.place :=
  ⟨D.tree, D.original_edges, D.rigid, D.joined, D.nonoverlap, c, h⟩

theorem general {K : Set Spec.Space} (h : OnTwoPlanes K := by assumption) :
    ∃ (T : SimpleGraph (Faces K)), ∃ p, flat T p ∧ motion T p := by
  obtain ⟨D,f,c,m⟩ := two_planes_bloom h
  exact ⟨D.hinges,D.place,flatten D f c,m⟩

theorem prescribed {K B A : Set Spec.Space} (h : IsPrismatoid K B A := by assumption) :
    ∃ (T : SimpleGraph (Faces K)), ∃ p, flat T p ∧ motion T p ∧
      ∃ b a : Faces K, b.val = B ∧ a.val = A ∧
        (∀ i, T.Adj b i ↔ affineDimension (B ∩ i.val) = 1) ∧
        (∃! i, T.Adj i a) ∧
        ∃ i, T.Adj i a ∧ (T.Adj b i ∨ ∃ j, T.Adj b j ∧ T.Adj j i) := by
  obtain ⟨D,t,f,c,m⟩ := parallel_planes_bloom h
  exact ⟨D.hinges,D.place,flatten D f c,m,t⟩

open Solid Euclid

theorem inside {b a : Finset Spec.Plane} {h : ℝ}
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty) (hh : 0 < h) :
    (interior (Spec.prism b a h)).Nonempty := by
  obtain ⟨s,hs,hs'⟩ := points_of_euclidean b hb
  obtain ⟨t,ht,ht'⟩ := points_of_euclidean a ha
  have he := hull_points (convexHull_nonempty_iff.mp (Footprint.of_interior s hs').nonempty)
    (convexHull_nonempty_iff.mp (Footprint.of_interior t ht').nonempty) h
  have hi := (hull_inside hs' ht' hh).image xyz
  rw [xyz.image_interior,he,xyz_aff.convex_hull,image_union,xyz_layer,xyz_layer,hs,ht] at hi
  exact hi

def facetPieces (K : Set Spec.Space) (U : Set Spec.Plane) (f : U → Spec.Space) : Prop :=
    ∃ n : ℕ, ∃ P : Fin n → Set Spec.Plane, ∃ G : Fin n → Spec.Plane →ᵃⁱ[ℝ] Spec.Space,
      (∀ i, Spec.Polygon (P i)) ∧
      Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
      (⋃ i, P i) = U ∧
      (∀ i (x : P i), ∃ hx : x.val ∈ U, f ⟨x.val,hx⟩ = G i x.val) ∧
      (∀ i, SupportingFace K (G i '' P i)) ∧
      (∀ S, SupportingFace K S → ∃! i, G i '' P i = S)

theorem pieces {K : Set Spec.Space} {U : Set Spec.Plane} {f : U → Spec.Space}
    (hi : (interior K).Nonempty) (hp : WholeFacets K U f) : facetPieces K U f := by
  obtain ⟨n,P,G,hp,hd,hu,hf,hs,ha⟩ := hp
  exact ⟨n,P,G,hp,hd,hu,hf,fun i => Geometry.to_support (hs i)
    (Geometry.dimension_plane (hp i).2.1 (G i)),fun S h => ha S (Geometry.of_support h hi)⟩

/-- Expose the path, its leaves, and the fold without the implementation records. -/
theorem all_heights {b a : Finset Spec.Plane}
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty := by assumption)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty := by assumption) :
    ∃ C : Set (Set Spec.Space), C.Finite ∧ ∀ h : ℝ, 0 < h →
      let B := Spec.cap b 0
      let A := Spec.cap a h
      let K := Spec.prism b a h
      let D := (fun E => Spec.stretch h '' E) '' C
      (Disjoint B A ∧ K.extremePoints ℝ = B.extremePoints ℝ ∪ A.extremePoints ℝ ∧
        ∃ n : ℕ, ∃ path : Fin (n+1) → Spec.Space, Function.Injective path ∧
          Set.range path = A.extremePoints ℝ ∧
          ∃ tip : Spec.Space → Spec.Space, (∀ x ∈ B.extremePoints ℝ, tip x ∈ A.extremePoints ℝ) ∧
          D = Set.range (fun i : Fin n => segment ℝ (path i.castSucc) (path i.succ)) ∪
            (fun x => segment ℝ x (tip x)) '' B.extremePoints ℝ) ∧
      ∃ (U : Set Spec.Plane) (f : U → Spec.Space), IsNetOf (frontier K) U f ∧
        (∀ x y : U, x.val ∈ interior U → f x = f y → x = y) ∧ facetPieces K U f ∧
        (∀ E ∈ D, Spec.Edge K E) ∧ f '' {x : U | x.val ∈ frontier U} = ⋃₀ D ∧
        (∀ E ∈ D, ∃ p q : Spec.Space, p ≠ q ∧ E = segment ℝ p q ∧
          ∀ z ∈ openSegment ℝ p q, ∃ x y : U, x ≠ y ∧ x.val ∈ frontier U ∧
            y.val ∈ frontier U ∧ f x = z ∧ f y = z) ∧
        (∀ E ∈ D, ¬ E ⊆ B) ∧ (∃! E, Spec.Edge K E ∧ E ⊆ A ∧ E ∉ D) := by
  obtain ⟨C,hC,works⟩ := caterpillar_unfolding b a hb ha
  refine ⟨C,hC,fun h hh => ?_⟩
  obtain ⟨tree,U,f,net⟩ := works h hh
  exact ⟨⟨tree.separate,tree.vertices,tree.cuts⟩, U, f, net.net, net.unique,
    pieces (inside hb ha hh) net.pieces,
    net.edges,net.boundary,net.split,net.base,net.lid⟩

end Prismatoid.AbstractBridge
