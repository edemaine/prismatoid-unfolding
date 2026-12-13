import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Piecewise

/-!
# Petal unfoldings of prismatoids with a prescribed base

Lean and Mathlib 4.35.0. This single file requires no other local imports.
Generated with check_prismatoid_lean.py --bloom --bundle FILE.lean.

Read PrismatoidSpec, PrismatoidCutSpec and PrismatoidGraphSpec first.
Their definitions use Mathlib alone. PrismatoidTwoPlanes proves
two_planes when the vertices lie on two parallel planes, including
point and segment sections. PrismatoidParallel proves
parallel_planes for the actual supporting faces in arbitrary coordinates.
PrismatoidAbstract proves all_prismatoids, prismatoid_net and
caterpillar_unfolding with a single choice of cuts for all heights.
PrismatoidTheorem proves edge_unfolding with a dual tree and a
homeomorphism from the cut surface. The last lines report the axioms
of the public theorems.
-/

/-!
PrismatoidBloomSpec specifies the motion on closed face copies.
PrismatoidBloomAbstract proves two_planes_bloom for all prismatoids
and parallel_planes_bloom with a prescribed polygonal base.
The motion preserves each hinge and never creates new contacts.
-/

/-! ## PrismatoidSpec -/

/-!
# Edge unfolding of a prismatoid

The public statement uses Mathlib alone. Read this file independently
of the construction. The coordinate spaces use Euclidean distance.
The definitions Polygon and IsNetOf agree with the corresponding
predicates in Unfoldings.SourceAbstract.
-/

noncomputable section

namespace Prismatoid.Spec

open Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A bounded, full-dimensional intersection of finitely many closed halfplanes. -/
def Polygon (s : Set Plane) : Prop :=
  IsCompact s ∧ (interior s).Nonempty ∧
    ∃ n : ℕ, ∃ L : Fin n → Plane →ᵃ[ℝ] ℝ, s = {x | ∀ i, 0 ≤ L i x}

/-- A planar disk folding continuously onto a spatial surface, injectively
on the interior, by a finite polygonal decomposition into rigid pieces. -/
def IsNetOf (surface : Set Space) (U : Set Plane) (fold : U → Space) : Prop :=
  Nonempty (U ≃ₜ Metric.closedBall (0 : Plane) 1) ∧
  Continuous fold ∧ Set.range fold = surface ∧
  Set.InjOn fold {z : U | z.val ∈ interior U} ∧
  (∃ n : ℕ, ∃ P : Fin n → Set Plane,
    (∀ i, Polygon (P i)) ∧
    Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
    (⋃ i, P i) = U ∧
    ∃ G : Fin n → Plane →ᵃⁱ[ℝ] Space,
      ∀ i (x : P i), ∃ hx : x.val ∈ U, fold ⟨x.val, hx⟩ = G i x.val) ∧
  ∃ n : ℕ, ∃ a b : Fin n → Plane, frontier U = ⋃ i, segment ℝ (a i) (b i)

/-- In a full-dimensional compact polytope in three-space these are
the proper exposed faces of dimension two. -/
def Facet (K S : Set Space) : Prop :=
  IsExposed ℝ K S ∧ S ≠ K ∧ ¬∃ p q : Space, S ⊆ segment ℝ p q

def Edge (K E : Set Space) : Prop :=
  IsExposed ℝ K E ∧ ∃ p q : Space, p ≠ q ∧ E = segment ℝ p q

/-- The pieces of the net are exactly the full, original facets,
one copy of each. -/
def WholeFacets (K : Set Space) (U : Set Plane) (fold : U → Space) : Prop :=
  ∃ n : ℕ, ∃ P : Fin n → Set Plane, ∃ G : Fin n → Plane →ᵃⁱ[ℝ] Space,
    (∀ i, Polygon (P i)) ∧
    Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
    (⋃ i, P i) = U ∧
    (∀ i (x : P i), ∃ hx : x.val ∈ U, fold ⟨x.val, hx⟩ = G i x.val) ∧
    (∀ i, Facet K (G i '' P i)) ∧
    (∀ S, Facet K S → ∃! i, G i '' P i = S)

/-- The cuts are entire exposed edges. Both copies of each open
cut edge lie on the net boundary. -/
structure Petal (K B A : Set Space) (cuts : Set (Set Space))
    (U : Set Plane) (fold : U → Space) : Prop where
  net : IsNetOf (frontier K) U fold
  unique : ∀ x y : U, x.val ∈ interior U → fold x = fold y → x = y
  pieces : WholeFacets K U fold
  edges : ∀ E ∈ cuts, Edge K E
  boundary : fold '' {x : U | x.val ∈ frontier U} = ⋃₀ cuts
  split : ∀ E ∈ cuts, ∃ p q : Space, p ≠ q ∧ E = segment ℝ p q ∧
    ∀ z ∈ openSegment ℝ p q, ∃ x y : U, x ≠ y ∧ x.val ∈ frontier U ∧
      y.val ∈ frontier U ∧ fold x = z ∧ fold y = z
  base : ∀ E ∈ cuts, ¬ E ⊆ B
  lid : ∃! E, Edge K E ∧ E ⊆ A ∧ E ∉ cuts

def level (h : ℝ) (p : Plane) : Space := !₂[p 0, p 1, h]
def stretch (h : ℝ) (p : Space) : Space := !₂[p 0, p 1, h * p 2]

/-- The prismatoid is just the convex hull of the two finite point
sets, lifted to the two specified heights. -/
def prism (b a : Finset Plane) (h : ℝ) : Set Space :=
  convexHull ℝ (level 0 '' (b : Set Plane) ∪ level h '' (a : Set Plane))

def cap (b : Finset Plane) (h : ℝ) : Set Space :=
  level h '' convexHull ℝ (b : Set Plane)

/-- One finite set of physical cuts at unit height. At every positive
height the vertically stretched cuts give an edge unfolding, keeping
the whole boundary of the prescribed base and just one lid edge. -/
def UniformPetal (b a : Finset Plane) : Prop :=
  ∃ C : Set (Set Space), C.Finite ∧
    ∀ h : ℝ, 0 < h → ∃ U : Set Plane, ∃ fold : U → Space,
      Petal (prism b a h) (cap b 0) (cap a h) ((fun E => stretch h '' E) '' C) U fold

/-- The ordinary edge-net conclusion follows by forgetting the heights
other than the requested one and the extra petal conditions. -/
theorem UniformPetal.net {b a : Finset Plane} (hp : UniformPetal b a) {h : ℝ} (hh : 0 < h) :
    ∃ U : Set Plane, ∃ fold : U → Space, IsNetOf (frontier (prism b a h)) U fold := by
  obtain ⟨_,_,hC⟩ := hp
  obtain ⟨U,fold,hu⟩ := hC h hh
  exact ⟨U,fold,hu.net⟩

end Prismatoid.Spec

end

/-! ## PrismatoidCutSpec -/

/-!
Additional public specification of the cut tree. Everything is
stated in terms of actual 3D vertices and segments.
-/

noncomputable section

namespace Prismatoid.Spec

open Set

/-- The cuts form a spanning caterpillar. The spine goes once through
all the vertices of the lid, with a leaf for each base vertex. -/
structure Caterpillar (K B A : Set Space) (C : Set (Set Space)) : Prop where
  separate : Disjoint B A
  vertices : K.extremePoints ℝ = B.extremePoints ℝ ∪ A.extremePoints ℝ
  cuts : ∃ n : ℕ, ∃ path : Fin (n+1) → Space, Function.Injective path ∧
    range path = A.extremePoints ℝ ∧
    ∃ f : Space → Space, (∀ b ∈ B.extremePoints ℝ, f b ∈ A.extremePoints ℝ) ∧
    C = range (fun i : Fin n => segment ℝ (path i.castSucc) (path i.succ)) ∪
      (fun b => segment ℝ b (f b)) '' B.extremePoints ℝ

def UniformCaterpillar (b a : Finset Plane) : Prop :=
  ∃ C : Set (Set Space), C.Finite ∧
    ∀ h : ℝ, 0 < h →
      let D := (fun E => stretch h '' E) '' C
      Caterpillar (prism b a h) (cap b 0) (cap a h) D ∧
        ∃ U : Set Plane, ∃ fold : U → Space,
          Petal (prism b a h) (cap b 0) (cap a h) D U fold

theorem UniformCaterpillar.petal {b a : Finset Plane} (hc : UniformCaterpillar b a) :
    UniformPetal b a := by
  obtain ⟨C,hf,h⟩ := hc
  exact ⟨C,hf,fun t ht => (h t ht).2⟩

end Prismatoid.Spec

end

/-! ## PrismatoidGraphSpec -/

/-!
A second statement in arbitrary spatial coordinates. This file needs
only Mathlib and Spec.
Face labels are the actual planar sections of the body. The tree
is a SimpleGraph on those sections.
-/

noncomputable section

namespace Prismatoid.Spec

open Set

def affineDimension (S : Set Space) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ S).direction

/-- K is the hull of two polygons on distinct parallel planes. -/
def IsPrismatoid (K B A : Set Space) : Prop :=
  K = convexHull ℝ (B ∪ A) ∧
  (∃ b : Finset Space, B = convexHull ℝ (b : Set Space)) ∧
  (∃ a : Finset Space, A = convexHull ℝ (a : Set Space)) ∧
  affineDimension B = 2 ∧ affineDimension A = 2 ∧
    ∃ (v : Space) (c d : ℝ), v ≠ 0 ∧ c < d ∧
      (∀ x ∈ B, inner ℝ v x = c) ∧ (∀ x ∈ A, inner ℝ v x = d)

/-- A three-dimensional convex polytope whose vertices all lie in the
union of two distinct parallel planes. A level may contain just one
or two vertices. -/
def OnTwoPlanes (K : Set Space) : Prop :=
  (interior K).Nonempty ∧
  (∃ T : Finset Space, K = convexHull ℝ (T : Set Space)) ∧
    ∃ (v : Space) (c d : ℝ), v ≠ 0 ∧ c < d ∧
      ∀ p ∈ K.extremePoints ℝ, inner ℝ v p = c ∨ inner ℝ v p = d

/-- A whole two-dimensional section by a supporting plane. -/
def SupportingFace (K S : Set Space) : Prop :=
  affineDimension S = 2 ∧
    ∃ (v : Space) (c : ℝ), v ≠ 0 ∧ (∀ p ∈ K, inner ℝ v p ≤ c) ∧
      S = {p ∈ K | inner ℝ v p = c}

abbrev Faces (K : Set Space) := {S : Set Space // SupportingFace K S}

/-- In the dual graph an edge keeps one original polyhedron edge intact. -/
structure EdgeUnfolding (K : Set Space) where
  place : Faces K → Space → Plane
  hinges : SimpleGraph (Faces K)
  tree : hinges.IsTree
  original_edges : ∀ i j, hinges.Adj i j → affineDimension (i.val ∩ j.val) = 1
  rigid : ∀ i, ∀ p ∈ i.val, ∀ q ∈ i.val, dist (place i p) (place i q) = dist p q
  joined : ∀ i j, hinges.Adj i j → ∀ p ∈ i.val ∩ j.val, place i p = place j p
  nonoverlap : ∀ i j, i ≠ j →
    Disjoint (interior (place i '' i.val)) (interior (place j '' j.val))

/-- Every edge of B stays intact and A has a single hinge. The path
between B and A uses at most two other faces. -/
def EdgeUnfolding.PetalChoice {K : Set Space} (D : EdgeUnfolding K) (B A : Set Space) : Prop :=
  ∃ b a : Faces K, b.val = B ∧ a.val = A ∧
    (∀ i, D.hinges.Adj b i ↔ affineDimension (B ∩ i.val) = 1) ∧
    (∃! i, D.hinges.Adj i a) ∧
    (∃ i, D.hinges.Adj i a ∧ (D.hinges.Adj b i ∨ ∃ j, D.hinges.Adj b j ∧ D.hinges.Adj j i))

/-- Two closed face copies meet exactly at points identified along
chains of uncut edges. Each edge of the chain must contain the point. -/
def EdgeUnfolding.NoExtraContacts {K : Set Space} (D : EdgeUnfolding K) : Prop :=
  ∀ i j : Faces K, ∀ p ∈ i.val, ∀ q ∈ j.val,
    D.place i p = D.place j q ↔ p = q ∧
      Relation.EqvGen (fun a b : Faces K => D.hinges.Adj a b ∧ p ∈ a.val ∩ b.val) i j

/-- The same face placements give a closed disk folding back onto
the entire boundary. -/
def EdgeUnfolding.Folds {K : Set Space} (D : EdgeUnfolding K) : Prop :=
  ∃ (U : Set Plane) (f : U → Space), IsNetOf (frontier K) U f ∧
    U = ⋃ i, D.place i '' i.val ∧
    ∀ i, ∀ x ∈ i.val, ∃ hx : D.place i x ∈ U, f ⟨D.place i x,hx⟩ = x

theorem IsPrismatoid.swap {K B A : Set Space} (hp : IsPrismatoid K B A) :
    IsPrismatoid K A B := by
  obtain ⟨hK,hB,hA,db,da,v,c,d,hn,hl,hc,hd⟩ := hp
  refine ⟨by rwa [union_comm],hA,hB,da,db,-v,-d,-c,neg_ne_zero.mpr hn,neg_lt_neg hl,?_,?_⟩
  · intro x hx
    rw [inner_neg_left,hd _ hx]
  · intro x hx
    rw [inner_neg_left,hc _ hx]

end Prismatoid.Spec

end

/-! ## PrismatoidBloomSpec -/

/-!
Each time slice places every closed face rigidly in space. Retained
edges stay joined. Across cuts, two material points may separate but
cannot come back into contact. The end of the motion realizes the
specified planar development in a plane in three-space.
-/

noncomputable section

namespace Prismatoid.Spec

/-- Nonincreasing contact relation on the closed face copies. -/
def ContactsDecrease {I V : Type*} {P : I → Set V} (f : ℝ → I → V → V) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
    ∀ i j, ∀ p ∈ P i, ∀ q ∈ P j, f t i p = f t j q → f s i p = f s j q

/-- A continuous opening from the original polyhedron to the given
net. All face copies, including their boundary points, take part in
the no-new-contact condition. -/
def EdgeUnfolding.Blooms {K : Set Space} (D : EdgeUnfolding K) : Prop :=
  ∃ f : ℝ → Faces K → Space → Space, ∃ embed : Plane →ᵃⁱ[ℝ] Space,
    (∀ i, ContinuousOn (fun z : ℝ × Space => f z.1 i z.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ i.val)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, ∀ p ∈ i.val, ∀ q ∈ i.val,
      dist (f t i p) (f t i q) = dist p q) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, D.hinges.Adj i j →
      ∀ p ∈ i.val ∩ j.val, f t i p = f t j p) ∧
    (∀ i, ∀ p ∈ i.val, f 0 i p = p ∧ f 1 i p = embed (D.place i p)) ∧
    ContactsDecrease (P := fun i => i.val) f

end Prismatoid.Spec

end

/-! ## PrismatoidBloomCompose -/

/-!
Collision-free steps compose. The endpoints of each step carry
the same material point labels, so equality at a contact can be
tracked across a junction, including contacts on cut edges.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set

variable {I V : Type*} [PseudoMetricSpace V]

/-- A motion of a family of closed faces from placement `a` to
placement `b`, through placements satisfying the required rigidity
and hinge constraints `admissible`. -/
structure MotionBetween (P : I → Set V) (admissible : (I → V → V) → Prop)
    (a b : I → V → V) where
  position : ℝ → I → V → V
  continuous : ∀ i, ContinuousOn (fun z : ℝ × V => position z.1 i z.2)
    (Icc (0 : ℝ) 1 ×ˢ P i)
  allowed : ∀ t ∈ Icc (0 : ℝ) 1, admissible (position t)
  start : ∀ i, ∀ p ∈ P i, position 0 i p = a i p
  finish : ∀ i, ∀ p ∈ P i, position 1 i p = b i p
  contacts : Spec.ContactsDecrease (P := P) position

namespace MotionBetween

variable {P : I → Set V} {admissible : (I → V → V) → Prop}
variable {a b c : I → V → V}

def constant (h : admissible a) (ha : ∀ i, ContinuousOn (a i) (P i)) :
    MotionBetween P admissible a a where
  position _ := a
  continuous i := (ha i).comp continuous_snd.continuousOn (fun _ hz => hz.2)
  allowed _ _ := h
  start _ _ _ := rfl
  finish _ _ _ := rfl
  contacts := by intro s hs t ht hst i j p hp q hq hz; exact hz

def concatenatePosition (f : MotionBetween P admissible a b)
    (g : MotionBetween P admissible b c) (t : ℝ) : I → V → V :=
  if t ≤ 1/2 then f.position (2*t) else g.position (2*t-1)

theorem leftTime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (he : t ≤ 1/2) :
    2*t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith⟩

theorem rightTime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (he : 1/2 ≤ t) :
    2*t-1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩

theorem contact_concat (f : MotionBetween P admissible a b)
    (g : MotionBetween P admissible b c) :
    Spec.ContactsDecrease (P := P) (concatenatePosition f g) := by
  intro s hs t ht hst i j p hp q hq he
  by_cases hx : t ≤ 1/2
  · have hs' := hst.trans hx
    simp only [concatenatePosition,ite_eq_left hx,ite_eq_left hs'] at *
    exact f.contacts _ (leftTime hs hs') _ (leftTime ht hx) (by linarith) i j p hp q hq he
  · have hx' := (lt_of_not_ge hx).le
    have hct := rightTime ht hx'
    simp only [concatenatePosition,ite_eq_right hx] at he
    by_cases hy : s ≤ 1/2
    · have hb := g.contacts 0 (by simp) _ hct hct.1 i j p hp q hq he
      rw [g.start i p hp,g.start j q hq,← f.finish i p hp,← f.finish j q hq] at hb
      simp only [concatenatePosition,ite_eq_left hy]
      exact f.contacts _ (leftTime hs hy) 1 (by simp) (leftTime hs hy).2 i j p hp q hq hb
    · simp only [concatenatePosition,ite_eq_right hy]
      exact g.contacts _ (rightTime hs (lt_of_not_ge hy).le) _ hct (by linarith) i j p hp q hq he

theorem continuous_concat (f : MotionBetween P admissible a b)
    (g : MotionBetween P admissible b c) (hP : ∀ i, IsClosed (P i)) (i : I) :
    ContinuousOn (fun z : ℝ × V => concatenatePosition f g z.1 i z.2) (Icc (0 : ℝ) 1 ×ˢ P i) := by
  let L : Set (ℝ × V) := Icc (0 : ℝ) (1/2) ×ˢ P i
  let R : Set (ℝ × V) := Icc (1/2 : ℝ) 1 ×ˢ P i
  have hL : IsClosed L := isClosed_Icc.prod (hP i)
  have hR : IsClosed R := isClosed_Icc.prod (hP i)
  have hf : Continuous (fun z : ℝ × V => (2*z.1,z.2)) := by fun_prop
  have hg : Continuous (fun z : ℝ × V => (2*z.1-1,z.2)) := by fun_prop
  have hl : ContinuousOn (fun z : ℝ × V => f.position (2*z.1) i z.2) L :=
    (f.continuous i).comp hf.continuousOn (fun z hz => ⟨leftTime
      ⟨hz.1.1,hz.1.2.trans (by norm_num)⟩ hz.1.2,hz.2⟩)
  have hr : ContinuousOn (fun z : ℝ × V => g.position (2*z.1-1) i z.2) R :=
    (g.continuous i).comp hg.continuousOn (fun z hz => ⟨rightTime
      ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans hz.1.1,hz.1.2⟩ hz.1.1,hz.2⟩)
  have hl' := hl.congr (fun z (hz : z ∈ L) => show
      concatenatePosition f g z.1 i z.2 = f.position (2*z.1) i z.2 by
        rw [concatenatePosition,ite_eq_left hz.1.2])
  have hr' := hr.congr (fun z (hz : z ∈ R) => show
      concatenatePosition f g z.1 i z.2 = g.position (2*z.1-1) i z.2 by
    rcases hz.1.1.eq_or_lt with eq | h
    · rw [← eq,concatenatePosition,ite_eq_left le_rfl]
      norm_num
      rw [f.finish i z.2 hz.2,g.start i z.2 hz.2]
    · rw [concatenatePosition,ite_eq_right h.not_ge])
  apply (hl'.union_of_isClosed hr' hL hR).mono
  intro z hz
  rcases le_or_gt z.1 (1/2) with ht | ht
  · exact Or.inl ⟨⟨hz.1.1,ht⟩,hz.2⟩
  · exact Or.inr ⟨⟨ht.le,hz.1.2⟩,hz.2⟩

/-- Concatenate two motions by running each in half the unit
interval. No coincidence can be reintroduced at the join. -/
def concatenate (f : MotionBetween P admissible a b) (g : MotionBetween P admissible b c)
    (hP : ∀ i, IsClosed (P i)) : MotionBetween P admissible a c where
  position := concatenatePosition f g
  continuous := continuous_concat f g hP
  allowed t ht := by
    by_cases he : t ≤ 1/2
    · rw [concatenatePosition,ite_eq_left he]
      exact f.allowed _ (leftTime ht he)
    · rw [concatenatePosition,ite_eq_right he]
      exact g.allowed _ (rightTime ht (lt_of_not_ge he).le)
  start i p hp := by simpa [concatenatePosition] using f.start i p hp
  finish i p hp := by
    rw [concatenatePosition,ite_eq_right (by norm_num : ¬(1 : ℝ) ≤ 1/2)]
    norm_num
    exact g.finish i p hp
  contacts := contact_concat f g

/-- Only the restrictions of the endpoint maps to the material
faces affect a motion. -/
def retarget (m : MotionBetween P admissible a b) {a' b' : I → V → V}
    (ha : ∀ i, EqOn (a i) (a' i) (P i)) (hb : ∀ i, EqOn (b i) (b' i) (P i)) :
    MotionBetween P admissible a' b' where
  position := m.position
  continuous := m.continuous
  allowed := m.allowed
  start i p hp := (m.start i p hp).trans (ha i hp)
  finish i p hp := (m.finish i p hp).trans (hb i hp)
  contacts := m.contacts

end MotionBetween

end Prismatoid.Bloom

end

/-! ## PrismatoidMarks -/

/-!
The choice of the two cap hinges in petal-unfolding.tex. A and B
are finite sets of angles. For the global choice take one complete
turn in a half-open interval. For the local run use consecutive lifts
of the enclosing upper normals and all events between them.
-/

noncomputable section

namespace Prismatoid.Marks

open Real

variable {B A : Finset ℝ} {x y z a b θ P : ℝ} {p : ℝ → ℝ}

def between (x y z : ℝ) : Prop := (x < z ∧ z < y) ∨ (y < z ∧ z < x)

def neighbor (B A : Finset ℝ) (x y : ℝ) : Prop :=
  (∀ z ∈ B ∪ A, ¬between x y z) ∨
    (∀ z ∈ B ∪ A, z ≠ x → z ≠ y → between x y z)

def marked (B A : Finset ℝ) (x : ℝ) : Prop :=
  x ∈ B ∧ (x ∈ A ∨ ∃ y ∈ A, y ∉ B ∧ neighbor B A x y)

theorem neighbor.symm (h : neighbor B A x y) : neighbor A B y x := by
  rw [neighbor,Finset.union_comm]
  rcases h with h | h
  · exact Or.inl fun z hz h' => h z hz (Or.symm h')
  · exact Or.inr fun z hz hx hy => Or.symm (h z hz hy hx)

theorem both (hx : x ∈ B) (hy : y ∈ A) (h : neighbor B A x y) :
    marked B A x ∨ marked A B y := by
  by_cases hb : y ∈ B
  · exact Or.inr ⟨hy,Or.inl hb⟩
  · exact Or.inl ⟨hx,Or.inr ⟨y,hy,hb,h⟩⟩

theorem closer (h : between x y z) : |x-z| < |x-y| ∧ |z-y| < |x-y| := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [abs_of_neg (sub_neg.mpr ha), abs_of_neg (sub_neg.mpr (ha.trans hb)),
      abs_of_neg (sub_neg.mpr hb)]
    constructor <;> linarith
  · rw [abs_of_pos (sub_pos.mpr hb),abs_of_pos (sub_pos.mpr (ha.trans hb)),
      abs_of_pos (sub_pos.mpr ha)]
    constructor <;> linarith

theorem mark_exists (hb : B.Nonempty) (ha : A.Nonempty) :
    ∃ x, marked B A x := by
  obtain ⟨⟨x,y⟩,hm,hmin⟩ := Finset.exists_min_image (B ×ˢ A)
    (fun t => |t.1-t.2|) (hb.product ha)
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  by_cases he : x = y
  · exact ⟨x,hx,Or.inl (he.symm ▸ hy)⟩
  have hn : neighbor B A x y := by
    left
    intro z hz h
    obtain ⟨hl,hr⟩ := closer h
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hr.not_ge (hmin (z,y) (Finset.mem_product.mpr ⟨hz,hy⟩))
    · exact hl.not_ge (hmin (x,z) (Finset.mem_product.mpr ⟨hx,hz⟩))
  have hne : y ∉ B := by
    intro h
    have he' : |x-y| ≤ |y-y| := hmin (y,y) (Finset.mem_product.mpr ⟨h,hy⟩)
    rw [sub_self,abs_zero] at he'
    exact (abs_pos.mpr (sub_ne_zero.mpr he)).not_ge he'
  exact ⟨x,hx,Or.inr ⟨y,hy,hne,hn⟩⟩

/-- Maximality on each side gives the condition used at the
adjacent hinge, and only bottom maximality is needed afterwards. -/
structure Choice (B A : Finset ℝ) (p : ℝ → ℝ) (x : ℝ) : Prop where
  root : marked B A x
  bottom : ∀ z, marked B A z → p z ≤ p x
  upper : ∀ z, marked A B z → -p z ≤ p x

theorem Choice.hinge (c : Choice B A p x) :
    x ∈ A ∨ ∃ y ∈ A, y ∉ B ∧ neighbor B A x y ∧ -p y ≤ p x := by
  rcases c.root.2 with hx | ⟨y,hy,hn,hadj⟩
  · exact Or.inl hx
  · by_cases he : x ∈ A
    · exact Or.inl he
    exact Or.inr ⟨y,hy,hn,hadj,
      c.upper y ⟨hy,Or.inr ⟨x,c.root.1,he,hadj.symm⟩⟩⟩

theorem maximum_mark (hb : B.Nonempty) (ha : A.Nonempty) (p : ℝ → ℝ) :
    ∃ x, marked B A x ∧ ∀ y, marked B A y → p y ≤ p x := by
  classical
  obtain ⟨x,hx⟩ := mark_exists hb ha
  let M := B.filter (marked B A)
  obtain ⟨z,hz,hmax⟩ := M.exists_max_image p ⟨x,Finset.mem_filter.mpr ⟨hx.1,hx⟩⟩
  exact ⟨z,(Finset.mem_filter.mp hz).2,fun y hy => hmax y (Finset.mem_filter.mpr ⟨hy.1,hy⟩)⟩

theorem choice (hb : B.Nonempty) (ha : A.Nonempty) (p : ℝ → ℝ) :
    (∃ x, Choice B A p x) ∨ ∃ y, Choice A B (fun z => -p z) y := by
  obtain ⟨x,hx,hu⟩ := maximum_mark hb ha p
  obtain ⟨y,hy,hv⟩ := maximum_mark ha hb (fun z => -p z)
  rcases le_total (-p y) (p x) with h | h
  · exact Or.inl ⟨x,hx,hu,fun z hz => (hv z hz).trans h⟩
  · right
    refine ⟨y,hy,hv,fun z hz => ?_⟩
    linarith [hu z hz]

/-- The local interval [a,b] is a gap of upper normals.
The endpoints may be shared. The bounding marks need not themselves
be at the upper normals. -/
theorem enclose (ha : a ∈ A) (hb : b ∈ A) (hw : b-a < π)
    (hg : ∀ z ∈ A, a < z → b ≤ z) (hθ : θ ∈ B)
    (hl : a < θ) (hr : θ < b) (hu : ¬marked B A θ) :
    ∃ L R, marked B A L ∧ marked B A R ∧ a ≤ L ∧ L < θ ∧ θ < R ∧
      R ≤ b ∧ R-L < π ∧ (∀ z ∈ A, z < R → z ≤ L) := by
  let left := B.filter fun z => a ≤ z
  let right := B.filter fun z => z ≤ b
  have hleft : θ ∈ left := Finset.mem_filter.mpr ⟨hθ,hl.le⟩
  have hright : θ ∈ right := Finset.mem_filter.mpr ⟨hθ,hr.le⟩
  obtain ⟨L,hL,hmin⟩ := left.exists_min_image id ⟨θ,hleft⟩
  obtain ⟨R,hR,hmax⟩ := right.exists_max_image id ⟨θ,hright⟩
  obtain ⟨hLB,hLa⟩ := Finset.mem_filter.mp hL
  obtain ⟨hRB,hRb⟩ := Finset.mem_filter.mp hR
  have hLθ : L ≤ θ := hmin _ hleft
  have hRθ : θ ≤ R := hmax _ hright
  have mL : marked B A L := by
    by_cases he : L = a
    · exact ⟨hLB,Or.inl (he.symm ▸ ha)⟩
    have ha' : a ∉ B := fun h => he (le_antisymm (hmin _ (Finset.mem_filter.mpr ⟨h,le_rfl⟩)) hLa)
    refine ⟨hLB,Or.inr ⟨a,ha,ha',Or.inl ?_⟩⟩
    intro z hz he'
    rcases he' with ⟨_,_⟩ | ⟨h1,h2⟩
    · linarith
    rcases Finset.mem_union.mp hz with h | h
    · exact h2.not_ge (hmin z (Finset.mem_filter.mpr ⟨h,h1.le⟩))
    · linarith [hg z h h1]
  have mR : marked B A R := by
    by_cases he : R = b
    · exact ⟨hRB,Or.inl (he.symm ▸ hb)⟩
    have hb' : b ∉ B := fun h => he (le_antisymm hRb (hmax _ (Finset.mem_filter.mpr ⟨h,le_rfl⟩)))
    refine ⟨hRB,Or.inr ⟨b,hb,hb',Or.inl ?_⟩⟩
    intro z hz he'
    rcases he' with ⟨h1,h2⟩ | ⟨_,_⟩
    · rcases Finset.mem_union.mp hz with h | h
      · exact h1.not_ge (hmax z (Finset.mem_filter.mpr ⟨h,h2.le⟩))
      · linarith [hg z h (hl.trans (hRθ.trans_lt h1))]
    · linarith
  refine ⟨L,R,mL,mR,hLa,hLθ.lt_of_ne (fun he => hu (he ▸ mL)),
    hRθ.lt_of_ne (fun he => hu (he.symm ▸ mR)),hRb,by linarith,?_⟩
  · intro z hz hz'
    by_contra! hzL
    linarith [hg z hz (hLa.trans_lt hzL)]

/-- No interior event of this run can be the chosen root. This
justifies reading the lifted interval without crossing the origin. -/
theorem interior_unmarked {L R : ℝ} (hl : L ∈ B) (hr : R ∈ B)
    (hg : ∀ z ∈ A, z < R → z ≤ L) (hx : L < x) (hy : x < R) : ¬marked B A x := by
  rintro ⟨_,ha | ⟨y,ha,hb,hadj⟩⟩
  · exact hx.not_ge (hg _ ha hy)
  have hL := Finset.mem_union_left A hl
  have hR := Finset.mem_union_left A hr
  rcases lt_or_ge y R with h | h
  · have h' := (hg _ ha h).lt_of_ne (by rintro rfl; exact hb hl)
    rcases hadj with hn | hn
    · exact hn _ hL (Or.inr ⟨h',hx⟩)
    · rcases hn R hR hy.ne' h.ne' with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
  · have h' := h.lt_of_ne (by rintro rfl; exact hb hr)
    rcases hadj with hn | hn
    · exact hn _ hR (Or.inl ⟨hy,h'⟩)
    · rcases hn L hL hx.ne (by linarith) with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith

theorem marks_in_frame (c : Choice B A p 0) (hpos : 0 < θ)
    (ha : a ∈ A) (hb : b ∈ A) (hw : b-a < π) (hg : ∀ z ∈ A, a < z → b ≤ z)
    (hθ : θ ∈ B) (hl : a < θ) (hr : θ < b) (hp : p 0 < p θ) :
    ∃ L R, marked B A L ∧ marked B A R ∧ 0 ≤ L ∧ L < θ ∧ θ < R ∧ R-L < π ∧
      p L ≤ p 0 ∧ p R ≤ p 0 ∧ (∀ z ∈ A, z < R → z ≤ L) := by
  obtain ⟨L,R,hL,hR,_,hx,hy,_,hW,hgap⟩ := enclose ha hb hw hg hθ hl hr
    (fun m => hp.not_ge (c.bottom _ m))
  have h0 : 0 ≤ L := le_of_not_gt fun he =>
    interior_unmarked hL.1 hR.1 hgap he (hpos.trans hy) c.root
  exact ⟨L,R,hL,hR,h0,hx,hy,hW,c.bottom _ hL,c.bottom _ hR,hgap⟩

/-- A native face carrying a nonempty fan is marked. -/
theorem fan_root (hx : x ∈ B) (hy : y ∈ A) (hn : y ∉ B) (hadj : neighbor B A x y) :
    marked B A x := ⟨hx,Or.inr ⟨y,hy,hn,hadj⟩⟩

def split (L R : ℝ) := max (max L (R - π/2)) (min π (min R (L + π/2)))

variable {L R : ℝ}

theorem split_range (hl : L ≤ R) (hw : R-L < π) :
    L ≤ split L R ∧ split L R ≤ R ∧ split L R-L ≤ π/2 ∧ R-split L R ≤ π/2 := by
  have hlo : max L (R-π/2) ≤ min R (L+π/2) := by
    rw [max_le_iff,le_min_iff,le_min_iff]
    exact ⟨⟨hl,by linarith [pi_pos]⟩,⟨by linarith [pi_pos],by linarith⟩⟩
  have h1 : max L (R-π/2) ≤ split L R := le_max_left _ _
  have h2 : split L R ≤ min R (L+π/2) := max_le hlo (min_le_right _ _)
  rw [max_le_iff] at h1
  rw [le_min_iff] at h2
  exact ⟨h1.1,h2.1,by linarith [h2.2],by linarith [h1.2]⟩

theorem left_split (hl : L ≤ R) (hw : R-L < π) (ha : L < π/2) :
    split L R = min R (L+π/2) := by
  unfold split
  rw [min_eq_right (by exact (min_le_right R (L+π/2)).trans (by linarith) :
    min R (L+π/2) ≤ π),max_eq_right]
  rw [max_le_iff,le_min_iff,le_min_iff]
  exact ⟨⟨hl,by linarith [pi_pos]⟩,⟨by linarith [pi_pos],by linarith⟩⟩

theorem right_split (ha : 3*π/2 < R) :
    split L R = max L (R-π/2) := by
  unfold split
  apply max_eq_left
  exact (min_le_left _ _).trans ((show π ≤ R-π/2 by linarith).trans (le_max_right _ _))

theorem left_fan (h1 : R ≤ 2*π) (hw : R-L < π)
    (hl : L < x) (hr : x < R) (hx : x ≤ split L R) :
    x-L ≤ π/2 ∧ (L < π/2 ∨ (π/2 ≤ L ∧ x ≤ 3*π/2)) := by
  have h := hl.trans hr
  refine ⟨by linarith [(split_range h.le hw).2.2.1],?_⟩
  rcases lt_or_ge L (π/2) with hn | hn
  · exact Or.inl hn
  right
  refine ⟨hn,?_⟩
  by_cases he : R ≤ 3*π/2
  · exact hr.le.trans he
  rw [right_split (lt_of_not_ge he)] at hx
  rcases le_max_iff.mp hx with ha | ha <;> linarith

theorem right_fan (h0 : 0 ≤ L) (hw : R-L < π)
    (hl : L < x) (hr : x < R) (hx : split L R ≤ x) :
    R-x ≤ π/2 ∧ (2*π-R < π/2 ∨ (π/2 ≤ x ∧ R ≤ 3*π/2)) := by
  have h := hl.trans hr
  refine ⟨by linarith [(split_range h.le hw).2.2.2],?_⟩
  rcases lt_or_ge (2*π-R) (π/2) with hn | hn
  · exact Or.inl hn
  right
  refine ⟨?_,by linarith⟩
  by_cases he : π/2 ≤ L
  · exact he.trans hl.le
  rw [left_split h.le hw (lt_of_not_ge he)] at hx
  rcases min_le_iff.mp hx with ha | ha <;> linarith

theorem first_fan (h0 : 0 < x) (hx : x < R) (hr : R < π) :
    (x ≤ π/2 → x ≤ split 0 R ∧ split 0 R ≤ π) ∧
      (π/2 < x → R-x < π/2 ∧ π/2 < x ∧ R < 3*π/2) := by
  rw [left_split (h0.trans hx).le (by linarith) (by linarith [pi_pos]),zero_add]
  exact ⟨fun h => ⟨le_min hx.le h,(min_le_left _ _).trans hr.le⟩,
    fun h => ⟨by linarith,h,by linarith⟩⟩

end Prismatoid.Marks

end

/-! ## PrismatoidAngles -/

/-!
The finite comparison for the petal construction. A linear height
functional vanishes on the horizontal tangents and is positive on
the upward ribs. No differentiability or small-height limit is used.
-/

noncomputable section

namespace Prismatoid.Angles

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {u v w : V} {T α x y : ℝ}

def tilt (u w : V) : ℝ := π/2 - angle u w

theorem tilt_eq (u w : V) : tilt u w = arcsin (⟪u,w⟫ / (‖u‖*‖w‖)) := by
  unfold tilt angle
  rw [arccos_eq_pi_div_two_sub_arcsin]
  ring

theorem tilt_comm (u w : V) : tilt u w = tilt w u := by
  unfold tilt
  rw [angle_comm]

theorem latitude (u v w : V) : |tilt u w - tilt v w| ≤ angle u v := by
  have h := angle_le_angle_add_angle v u w
  rw [angle_comm v u] at h
  unfold tilt
  exact abs_le.mpr ⟨by linarith [angle_le_angle_add_angle u v w],by linarith⟩

theorem no_straight (Z : V →ₗ[ℝ] ℝ) (hu : Z u = 0) (hw : 0 < Z w) : angle u w ≠ π := by
  intro e
  obtain ⟨_,r,_,hr⟩ := angle_eq_pi_iff.mp e
  rw [hr, map_smul, hu, smul_zero] at hw
  exact lt_irrefl _ hw

theorem no_between (Z : V →ₗ[ℝ] ℝ) (hu : Z u = 0) (hv : Z v = 0) (hw : 0 < Z w)
    (hd : 0 < angle u v) (hv' : v ≠ 0) : angle u w < angle u v + angle v w := by
  refine lt_of_le_of_ne (angle_le_angle_add_angle u v w) ?_
  intro e
  rcases (angle_eq_angle_add_angle_iff hv').mp e with h | h
  · exact no_straight Z hu hw h
  rw [Submodule.mem_span_pair] at h
  obtain ⟨a,b,he⟩ := h
  have hb := congrArg Z he
  rw [map_add,NNReal.smul_def,NNReal.smul_def,map_smul,map_smul,hu,smul_zero,
    zero_add,hv,smul_eq_mul] at hb
  have h0 := (mul_eq_zero.mp hb).resolve_right hw.ne'
  rw [NNReal.smul_def b,h0,zero_smul,add_zero,NNReal.smul_def a] at he
  have ha : (0 : ℝ) < a := by
    rcases a.coe_nonneg.eq_or_lt with hz | hz
    · rw [← hz,zero_smul] at he
      exact (hv' he.symm).elim
    · exact hz
  have hu' : u ≠ 0 := by
    intro hu0
    rw [hu0,smul_zero] at he
    exact hv' he.symm
  exact hd.ne' (angle_eq_zero_iff.mpr ⟨hu',a,ha,he.symm⟩)

theorem strict_latitude (Z : V →ₗ[ℝ] ℝ) (hu : Z u = 0) (hv : Z v = 0) (hw : 0 < Z w)
    (hd : 0 < angle u v) (hu' : u ≠ 0) (hv' : v ≠ 0) :
    |tilt u w - tilt v w| < angle u v := by
  have ht := no_between Z hv hu hw (show 0 < angle v u by rwa [angle_comm]) hu'
  rw [angle_comm v u] at ht
  unfold tilt
  exact abs_lt.mpr ⟨by linarith [no_between Z hu hv hw hd hv'],by linarith⟩

/-- One common rib. The two frames have been lifted so the expressed
direction of this rib is identical on both sides. -/
theorem one_gap (Z : V →ₗ[ℝ] ℝ) (hu : Z u = 0) (hv : Z v = 0)
    (hw : 0 < Z w) (hu' : u ≠ 0) (hv' : v ≠ 0) (hxy : x < y)
    (hd : angle u v = y-x) {β γ : ℝ}
    (he : β + tilt w u = γ + tilt w v) : -(y-x) < γ-β ∧ γ-β < y-x := by
  have hh := strict_latitude Z hu hv hw (by rw [hd]; exact sub_pos.mpr hxy) hu' hv'
  rw [hd, tilt_comm u w,tilt_comm v w,abs_lt] at hh
  constructor <;> linarith [hh.1,hh.2]


/-- At an upper edge the two successive upward ribs differ by the
oriented edge itself. Thus their spherical angle equals the increase
in tilt measured at the event, with no orientation hypothesis. -/
theorem jump {l : ℝ} (hl : 0 ≤ l) (hv : v ≠ 0) (he : v = u + l • w) :
    tilt v w - tilt u w = angle u v := by
  have ha : angle u w = angle u v + angle v w := by
    apply (angle_eq_angle_add_angle_iff hv).mpr
    right
    rw [Submodule.mem_span_pair]
    refine ⟨1,⟨l,hl⟩,?_⟩
    rw [one_smul]
    exact he.symm
  unfold tilt
  linarith

theorem nonzero (Z : V →ₗ[ℝ] ℝ) (h : 0 < Z u) : u ≠ 0 := by
  intro e
  rw [e,map_zero] at h
  exact lt_irrefl _ h

theorem jump_pos (Z : V →ₗ[ℝ] ℝ) (hu : 0 < Z u) (hw : Z w = 0) (hne : w ≠ 0)
    {l : ℝ} (hl : 0 < l) (he : v = u + l • w) : 0 < angle u v := by
  refine lt_of_le_of_ne (angle_nonneg _ _) ?_
  intro h
  obtain ⟨_,c,_,hc⟩ := angle_eq_zero_iff.mp h.symm
  have hh := congrArg Z (he.symm.trans hc)
  rw [map_add,map_smul,hw,smul_zero,add_zero,map_smul,smul_eq_mul] at hh
  have hc1 : c = 1 := mul_right_cancel₀ hu.ne' (by rwa [one_mul,eq_comm])
  rw [hc1,one_smul] at hc
  have h0 := he.symm.trans hc
  exact (smul_ne_zero hl.ne' hne) (add_left_cancel (h0.trans (add_zero _).symm))

/-- Data of a fan traversed from its root in its travel frame.
Event 0 is the native bottom face. At event i+1 the incoming rib r i
is followed by rib r (i+1) along an upper edge. Zero length permits
an auxiliary direction or an incoming rib as the final sample. -/
structure Fan (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  Z : V →ₗ[ℝ] ℝ
  t : ℝ → V
  horiz : ∀ x, Z (t x) = 0
  regular : ∀ x, t x ≠ 0
  continuous : Continuous t
  separation : ∀ {x y}, x < y → y-x < π → angle (t x) (t y) = y-x
  n : ℕ
  x : ℕ → ℝ
  ψ : ℕ → ℝ
  r : ℕ → V
  l : ℕ → ℝ
  root : ψ 0 = x 0
  up : ∀ i, i ≤ n → 0 < Z (r i)
  gap : ∀ i, i < n → x i < x (i+1) ∧ x (i+1) - x i < π
  frame : ∀ i, i < n → ψ i + tilt (r i) (t (x i)) = ψ (i+1) + tilt (r i) (t (x (i+1)))
  length : ∀ i, i < n → 0 ≤ l i
  edge : ∀ i, i < n → r (i+1) = r i + l i • t (x (i+1))

namespace Fan

variable (f : Fan V) {i j : ℕ}

def native (u : V) (s : ℝ) : ℝ := s + tilt u (f.t s)

def bearing (i : ℕ) : ℝ := f.ψ i + tilt (f.r i) (f.t (f.x i))

theorem native_lt (hu : 0 < f.Z u) (ha : x < y) (hd : y-x < π) :
    f.native u x < f.native u y := by
  have he := f.separation ha hd
  have hh := strict_latitude f.Z (f.horiz x) (f.horiz y) hu
    (by rw [he]; exact sub_pos.mpr ha) (f.regular x) (f.regular y)
  rw [he, tilt_comm (f.t x), tilt_comm (f.t y),abs_lt] at hh
  unfold native
  linarith [hh.2]

theorem native_continuous (hu : 0 < f.Z u) : Continuous (f.native u) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have ha := continuousAt_angle (x := (u, f.t s)) (nonzero f.Z hu) (f.regular s)
  have hc : ContinuousAt (fun x => (u,f.t x)) s :=
    continuousAt_const.prodMk f.continuous.continuousAt
  exact continuousAt_id.add (continuousAt_const.sub (ha.comp (f := fun x : ℝ => (u,f.t x)) hc))

theorem step (hi : i < f.n) :
    -(f.x (i+1) - f.x i) < f.ψ (i+1) - f.ψ i ∧
      f.ψ (i+1) - f.ψ i < f.x (i+1) - f.x i :=
  one_gap f.Z (f.horiz _) (f.horiz _) (f.up i hi.le) (f.regular _) (f.regular _)
    (f.gap i hi).1 (f.separation (f.gap i hi).1 (f.gap i hi).2) (f.frame i hi)

theorem contraction (hij : i < j) (hj : j ≤ f.n) :
    -(f.x j - f.x i) < f.ψ j - f.ψ i ∧ f.ψ j - f.ψ i < f.x j - f.x i := by
  induction j with
  | zero => exact (Nat.not_lt_zero _ hij).elim
  | succ j ih =>
    obtain ⟨ha,hb⟩ := f.step hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hij | hij
    · obtain ⟨hc,hd⟩ := ih hij (Nat.le_of_succ_le hj)
      constructor <;> linarith
    · subst i
      exact ⟨ha,hb⟩

theorem increase (hi : i < f.n) :
    f.bearing (i+1) - f.bearing i = angle (f.r i) (f.r (i+1)) := by
  unfold bearing
  rw [f.frame i hi,add_sub_add_left_eq_sub]
  exact jump (f.length i hi) (nonzero f.Z (f.up (i+1) hi)) (f.edge i hi)

theorem strict_increase (hi : i < f.n) (hl : 0 < f.l i) :
    f.bearing i < f.bearing (i+1) := by
  apply sub_pos.mp
  rw [f.increase hi]
  exact jump_pos f.Z (f.up i hi.le) (f.horiz _) (f.regular _) hl (f.edge i hi)

theorem lower (hi : i ≤ f.n) : f.native (f.r i) (f.x 0) ≤ f.bearing i := by
  induction i with
  | zero => simp [bearing,native,f.root]
  | succ i ih =>
    have he := f.increase hi
    have hx := ih (Nat.le_of_succ_le hi)
    have hl := (abs_le.mp (latitude (f.r i) (f.r (i+1)) (f.t (f.x 0)))).1
    unfold native at *
    linarith

theorem upper (h0 : 0 < i) (hi : i ≤ f.n) :
    f.bearing i < f.native (f.r i) (f.x i) := by
  have hb := (f.contraction h0 hi).2
  rw [f.root] at hb
  unfold bearing native
  linarith

/-- The direction to a developed upper vertex occurs on its native
comparison arc. The comparison parameter is strictly below the event. -/
theorem envelope (h0 : 0 < i) (hi : i ≤ f.n) :
    ∃ s ∈ Ico (f.x 0) (f.x i), f.native (f.r i) s = f.bearing i := by
  obtain ⟨ha,hb⟩ := f.contraction h0 hi
  have hx : f.x 0 ≤ f.x i := by linarith
  exact intermediate_value_Ico hx (f.native_continuous (f.up i hi)).continuousOn
    ⟨f.lower hi, f.upper h0 hi⟩

end Fan


/-- In root coordinates let the tangential coordinate of the common
rib be q, with normal coordinate -P. At η the normal coordinate
is -p. Comparing the two marked scores implies β ≤ 0. -/
theorem adjacent_sign {P p q η β : ℝ} (h0 : 0 < η) (hπ : η < π)
    (hp : p = P*cos η-q*sin η) (hmax : -p ≤ P)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huq : ⟪w,u⟫ = q)
    (hvq : ⟪w,v⟫ = P*sin η+q*cos η)
    (hframe : tilt w u = β+tilt w v) : β ≤ 0 := by
  have hs := sin_pos_of_pos_of_lt_pi h0 hπ
  have hc := cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
  rw [cos_pi] at hc
  have hq : q ≤ P*sin η+q*cos η := by
    have he : (P*sin η+q*cos η-q)*(1+cos η) = (P+p)*sin η := by
      rw [hp]
      linarith only [congrArg (fun t => q*t) (sin_sq_add_cos_sq η)]
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_left
      (he.symm ▸ mul_nonneg (by linarith : 0 ≤ P+p) hs.le) (by linarith)
  have ht : tilt w u ≤ tilt w v := by
    rw [tilt_eq,tilt_eq,hu,hv,huq,hvq]
    exact arcsin_le_arcsin (div_le_div_of_nonneg_right hq (by simp))
  linarith

theorem adjacent_frame (Z : V →ₗ[ℝ] ℝ) {P p q η β : ℝ} (h0 : 0 < η) (hπ : η < π)
    (hp : p = P*cos η-q*sin η) (hmax : -p ≤ P) (zu : Z u = 0) (zv : Z v = 0)
    (hw : 0 < Z w) (hd : angle u v = η) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huq : ⟪w,u⟫ = q) (hvq : ⟪w,v⟫ = P*sin η+q*cos η)
    (hframe : tilt w u = β+tilt w v) : -η < β ∧ β ≤ 0 ∧ 0 < η+β ∧ η+β ≤ η := by
  have he := adjacent_sign h0 hπ hp hmax hu hv huq hvq hframe
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hh := strict_latitude Z zu zv hw (hd.symm ▸ h0) hu' hv'
  rw [hd,tilt_comm u w,tilt_comm v w,abs_lt] at hh
  refine ⟨?_,he,?_,?_⟩ <;> linarith [hh.1]

end Prismatoid.Angles

end

/-! ## PrismatoidComparisons -/

/-!
Real inequalities for the long sweep in prismatoid-unfolding.tex.

Angles are in radians. An upper edge of length L and normal θ contributes
L (-sin θ, cos θ) to the original cap boundary. In the forward strip its
normal becomes ψ. In a reverse fan, ν is measured in the reflected frame.
All projections are relative to the initial developed upper vertex.

This file checks the comparisons given the scalar constraints derived
geometrically in the paper. It does not formalize the polyhedral surface.
-/

noncomputable section

namespace Prismatoid

open Real

variable {ι : Type*}

def nativeProjection (s : Finset ι) (L θ : ι → ℝ) (d r : ℝ) : ℝ :=
  ∑ i ∈ s, if θ i < r then L i * sin (d - θ i) else 0

def stripProjection (s : Finset ι) (L θ ψ : ι → ℝ) (d x : ℝ) : ℝ :=
  ∑ i ∈ s, if θ i < x then L i * sin (d + ψ i) else 0

def reverseProjection (s : Finset ι) (L θ ν : ι → ℝ) (γ r : ℝ) : ℝ :=
  ∑ i ∈ s, if θ i < r then 0 else L i * (-sin (γ + ν i))

structure Cap (s : Finset ι) (L θ : ι → ℝ) : Prop where
  length : ∀ i ∈ s, 0 ≤ L i
  angle : ∀ i ∈ s, 0 ≤ θ i ∧ θ i ≤ 2 * π
  closedX : ∑ i ∈ s, L i * sin (θ i) = 0
  closedY : ∑ i ∈ s, L i * cos (θ i) = 0

/- x is the current event and -d its developed angle. Only the preceding
upper angles are needed, from the first upper hinge through the prefix. -/
structure Sweep (s : Finset ι) (θ ψ : ι → ℝ) (d x : ℝ) : Prop where
  range : π / 2 ≤ d ∧ d ≤ x ∧ x ≤ π
  reach : ∀ i ∈ s, θ i < x → x - θ i ≤ π / 2
  turn : ∀ i ∈ s, θ i < x → -θ i ≤ ψ i ∧ 0 ≤ d + ψ i ∧ d + ψ i ≤ x - θ i

/- The original reverse prefix consists of exactly the edges with θ ≥ r.
For each such edge α = 2π - θ is its original clockwise angle. Before
the fan starts use ν = α. After that the two turn bounds follow from
contraction on a fan of width at most π/2. -/
def ReverseFan (s : Finset ι) (θ ν : ι → ℝ) (r : ℝ) : Prop :=
  ∀ i ∈ s, r ≤ θ i →
    0 ≤ 2 * π - θ i + ν i ∧ 2 * π - θ i + ν i ≤ 2 * π ∧
    0 ≤ 2 * π - θ i - ν i ∧ 2 * π - θ i - ν i ≤ π

variable {s : Finset ι} {L θ ψ ν : ι → ℝ} {d x r : ℝ}

theorem Cap.closedProjection (h : Cap s L θ) (d : ℝ) :
    ∑ i ∈ s, L i * sin (d - θ i) = 0 := by
  calc
    _ = sin d * (∑ i ∈ s, L i * cos (θ i)) -
        cos d * (∑ i ∈ s, L i * sin (θ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [sin_sub]
      ring
    _ = 0 := by rw [h.closedX, h.closedY]; ring

/- For a strip face with developed normal P x, choose any support
direction ρ up to η + P η - P x. The choice at the upper end of this
range separates the lid. Taking ρ = -P x handles the opposite fans.
At a shared root, put the initial upper edge at 2π in the cyclic list. -/
structure FaceTurn (s : Finset ι) (θ : ι → ℝ) (P : ℝ → ℝ) (η x : ℝ) : Prop where
  start : ∀ i ∈ s, η ≤ θ i
  prior : x ≤ η → P η ≤ P x
  decrease : ∀ i ∈ s, θ i < x → P x ≤ P (θ i)
  contract : ∀ a b, a < b → -(b-a) < P b - P a ∧ P b - P a < b-a
  reach : x ≤ η + π / 2

variable {P : ℝ → ℝ} {η ρ : ℝ}

theorem FaceTurn.early (f : FaceTurn s θ P η x) (hd : ρ ≤ η + P η - P x)
    {i : ι} (hi : i ∈ s) (he : θ i < ρ ∨ (η < θ i ∧ θ i ≤ ρ)) : θ i < x := by
  rcases lt_or_ge η x with hx | hx
  · have h := (f.contract η x hx).1
    rcases he with h' | h' <;> linarith
  · have h := f.prior hx
    rcases he with h' | h' <;> linarith [f.start i hi]

theorem FaceTurn.increment (f : FaceTurn s θ P η x)
    {i : ι} (hi : i ∈ s) (hx : θ i < x) :
    0 ≤ -P x + P (θ i) ∧ -P x + P (θ i) < π/2 :=
  ⟨by linarith [f.decrease i hi hx],
   by linarith [(f.contract (θ i) x hx).1, f.start i hi, f.reach]⟩

theorem FaceTurn.surplus (f : FaceTurn s θ P η x) (hd : ρ ≤ η + P η - P x)
    {i : ι} (hi : i ∈ s) :
    ρ - θ i ≤ -P x + P (θ i) ∧ (η < θ i → ρ - θ i < -P x + P (θ i)) := by
  have hstrict (hlt : η < θ i) : ρ - θ i < -P x + P (θ i) := by
    linarith [(f.contract η (θ i) hlt).1]
  refine ⟨?_,hstrict⟩
  rcases lt_or_eq_of_le (f.start i hi) with hlt | heq
  · exact (hstrict hlt).le
  · rw [← heq]
    linarith

theorem face_support (h : Cap s L θ) (f : FaceTurn s θ P η x)
    (hd : ρ ≤ η + P η - P x) :
    nativeProjection s L θ ρ ρ ≤ stripProjection s L θ (fun i => P (θ i)) (-P x) x ∧
    (∀ i ∈ s, 0 < L i → η < θ i → θ i ≤ ρ →
      nativeProjection s L θ ρ ρ < stripProjection s L θ (fun j => P (θ j)) (-P x) x) := by
  unfold nativeProjection stripProjection
  have le (i) (hi : i ∈ s) :
      (if θ i < ρ then L i * sin (ρ-θ i) else 0) ≤
      (if θ i < x then L i * sin (-P x + P (θ i)) else 0) := by
    by_cases he : θ i < ρ
    · have hx := f.early hd hi (.inl he)
      rw [ite_eq_left he, ite_eq_left hx]
      apply mul_le_mul_of_nonneg_left _ (h.length i hi)
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
        (f.increment hi hx).2.le (f.surplus hd hi).1
    rw [ite_eq_right he]
    split
    · next hx =>
        obtain ⟨h0,hq⟩ := f.increment hi hx
        exact mul_nonneg (h.length i hi) (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos]))
    · exact le_rfl
  refine ⟨Finset.sum_le_sum le,?_⟩
  intro i hi hl hη hρ
  have hx := f.early hd hi (.inr ⟨hη,hρ⟩)
  apply Finset.sum_lt_sum le
  refine ⟨i,hi,?_⟩
  rw [ite_eq_left hx]
  have hs := mul_lt_mul_of_pos_left (sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π/2) ≤ ρ-θ i by linarith [pi_pos]) (f.increment hi hx).2.le
    ((f.surplus hd hi).2 hη)) hl
  rcases lt_or_eq_of_le hρ with hlt | heq
  · rwa [ite_eq_left hlt]
  · simpa [heq] using hs

theorem strip_nonneg (h : Cap s L θ) (w : Sweep s θ ψ d x) :
    0 ≤ stripProjection s L θ ψ d x := by
  unfold stripProjection
  apply Finset.sum_nonneg
  intro i hi
  split
  · next hix =>
      obtain ⟨_, h0, h1⟩ := w.turn i hi hix
      exact mul_nonneg (h.length i hi)
        (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [w.reach i hi hix, pi_pos]))
  · exact le_rfl

/- A prefix of developed increments covers every native projection at ρ
if it pays for each native increase up to ρ. For r past π+ρ, where
the summands change sign a second time, use closure of the cap. -/
theorem cap_comparison (h : Cap s L θ) {ρ φ : ℝ}
    (wrap : ∀ i ∈ s, θ i ≤ 2 * π + ρ) (hρ : ρ ≤ x)
    (positive : ∀ i ∈ s, θ i < x → 0 ≤ φ + ψ i ∧ φ + ψ i ≤ π)
    (compare : ∀ i ∈ s, θ i < ρ → ρ - θ i ≤ φ + ψ i ∧ φ + ψ i ≤ π / 2)
    (r : ℝ) :
    nativeProjection s L θ ρ r ≤ stripProjection s L θ ψ φ x := by
  have hlocal (i) (hi : i ∈ s) :
      0 ≤ if θ i < x then L i * sin (φ + ψ i) else 0 := by
    split
    · next hix =>
        obtain ⟨h0, h1⟩ := positive i hi hix
        exact mul_nonneg (h.length i hi) (sin_nonneg_of_nonneg_of_le_pi h0 h1)
    · exact le_rfl
  by_cases hr : r ≤ π + ρ
  · unfold nativeProjection stripProjection
    apply Finset.sum_le_sum
    intro i hi
    by_cases hir : θ i < r
    · rw [ite_eq_left hir]
      by_cases hiρ : θ i < ρ
      · rw [ite_eq_left (hiρ.trans_le hρ)]
        obtain ⟨h1, h2⟩ := compare i hi hiρ
        exact mul_le_mul_of_nonneg_left
          (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h2 h1) (h.length i hi)
      · have hs : 0 ≤ sin (θ i - ρ) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [← neg_sub (θ i) ρ, sin_neg]
        exact (mul_nonpos_of_nonneg_of_nonpos (h.length i hi)
          (neg_nonpos.mpr hs)).trans (hlocal i hi)
    · rw [ite_eq_right hir]
      exact hlocal i hi
  · refine le_trans ?_ (show 0 ≤ stripProjection s L θ ψ φ x from Finset.sum_nonneg hlocal)
    rw [← h.closedProjection ρ]
    unfold nativeProjection
    apply Finset.sum_le_sum
    intro i hi
    split
    · exact le_rfl
    · next hir =>
        apply mul_nonneg (h.length i hi)
        rw [← sin_add_two_pi (ρ - θ i)]
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith [wrap i hi]) (by linarith)

theorem native_le_strip (h : Cap s L θ) (w : Sweep s θ ψ d x) (r : ℝ) :
    nativeProjection s L θ d r ≤ stripProjection s L θ ψ d x := by
  obtain ⟨hd, hdx, _⟩ := w.range
  apply cap_comparison h _ hdx _ _ r
  · intro i hi
    linarith [(h.angle i hi).2, pi_pos]
  · intro i hi hix
    obtain ⟨_, h0, h1⟩ := w.turn i hi hix
    exact ⟨h0, by linarith [w.reach i hi hix, pi_pos]⟩
  · intro i hi hid
    have hix := hid.trans_le hdx
    obtain ⟨hψ, _, h1⟩ := w.turn i hi hix
    exact ⟨by linarith, h1.trans (w.reach i hi hix)⟩

theorem reverse_sine {α ν γ : ℝ} (hg : 0 ≤ γ ∧ γ ≤ π / 2)
    (h : 0 ≤ α + ν ∧ α + ν ≤ 2 * π ∧ 0 ≤ α - ν ∧ α - ν ≤ π) :
    -sin (γ + ν) ≤ sin (α - γ) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨hg0, hg1⟩ := hg
  rw [neg_le_iff_add_nonneg']
  rw [sin_add_sin]
  exact mul_nonneg (mul_nonneg (by norm_num)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))

theorem reverse_le_native (h : Cap s L θ) (w : Sweep s θ ψ d x)
    (f : ReverseFan s θ ν r) :
    reverseProjection s L θ ν (π - d) r ≤ nativeProjection s L θ d r := by
  obtain ⟨hd, hdx, hx⟩ := w.range
  apply sub_nonpos.mp
  unfold reverseProjection nativeProjection
  rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [← neg_zero, ← h.closedProjection d, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hir : θ i < r
  · rw [ite_eq_left hir, ite_eq_left hir, zero_sub]
  · rw [ite_eq_right hir, ite_eq_right hir, sub_zero, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (h.length i hi)
    have hs := reverse_sine (γ := π - d) ⟨by linarith, by linarith⟩ (f i hi (le_of_not_gt hir))
    rw [show 2 * π - θ i - (π - d) = π - (-(d - θ i)) by ring,
        sin_pi_sub, sin_neg] at hs
    exact hs

theorem reverse_le_strip (h : Cap s L θ) (w : Sweep s θ ψ d x)
    (f : ReverseFan s θ ν r) :
    reverseProjection s L θ ν (π - d) r ≤ stripProjection s L θ ψ d x :=
  (reverse_le_native h w f).trans (native_le_strip h w r)

theorem offset_le {a γ u v : ℝ} (ha : 0 ≤ a ∧ a ≤ π / 2)
    (hg : 0 ≤ γ ∧ γ ≤ π / 2) (hu : 0 ≤ u ∧ u ≤ v) :
    u * cos (a + γ) ≤ v * cos γ := by
  have hc := cos_le_cos_of_nonneg_of_le_pi hg.1
    (show a + γ ≤ π by linarith [ha.2, hg.2]) (by linarith [ha.1])
  exact (mul_le_mul_of_nonneg_left hc hu.1).trans
    (mul_le_mul_of_nonneg_right hu.2
      (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hg.1, pi_pos]) hg.2))

/- Lid comparison. Here b is the fan root angle, σ is signed according
to the walk, and j is the upper triangle under consideration. The prefix
up to b uses the native angles. Edges after b use their developed angles. -/
structure LidFan (s : Finset ι) (θ ν : ι → ℝ) (b σ : ℝ) (j : ι) : Prop where
  root : 0 ≤ b ∧ b < π / 2
  edge : j ∈ s ∧ b < θ j ∧ θ j ≤ b + π / 2
  cone : ∀ i ∈ s, σ ≤ θ i ∧ θ i ≤ 2 * π + σ
  before : ∀ i ∈ s, θ i ≤ b → ν i = θ i
  turn : ∀ i ∈ s, b < θ i → θ i ≤ θ j →
    2 * b - θ i < ν i ∧ ν i ≤ θ i ∧ σ ≤ θ i + ν i
  spread : ∀ i ∈ s, b < θ i → θ i ≤ θ j →
    ∀ k ∈ s, b < θ k → θ k ≤ θ j → ν i - ν k ≤ π / 2

def LidBound (s : Finset ι) (L θ ν : ι → ℝ) (b σ u v φ x : ℝ) : Prop :=
  ∀ r, nativeProjection s L θ (σ + φ) r ≤
    v * cos φ - u * cos (b + φ) + stripProjection s L θ ν φ x

/- The normal -φ separates the lid from the start of edge j. The other
endpoint can only lose projection. For φ>0 a preceding edge k or j itself
also has this bound and is perpendicular to that normal, which controls
the common pivot. When φ=0 the pivot is already behind the root edge. -/
theorem lid_separator {b σ u v : ℝ} {j : ι} (h : Cap s L θ)
    (f : LidFan s θ ν b σ j) (hoff : 0 ≤ u ∧ u ≤ v) :
    ∃ φ, 0 ≤ φ ∧ φ < π / 2 ∧ 0 ≤ sin (φ + ν j) ∧
      LidBound s L θ ν b σ u v φ (θ j) ∧
      (φ = 0 ∨ ∃ k ∈ s, b < θ k ∧ θ k ≤ θ j ∧ φ + ν k = 0 ∧
        LidBound s L θ ν b σ u v φ (θ k)) := by
  obtain ⟨hb, hbQ⟩ := f.root
  obtain ⟨hj, hbj, hjQ⟩ := f.edge
  let members := s.filter fun i => b < θ i ∧ θ i ≤ θ j
  have mem (i) (hi : i ∈ s) (hbi : b < θ i) (hij : θ i ≤ θ j) : i ∈ members :=
    Finset.mem_filter.mpr ⟨hi, hbi, hij⟩
  obtain ⟨k, hkm, hmin⟩ :=
    Finset.exists_min_image members ν ⟨j, mem j hj hbj le_rfl⟩
  obtain ⟨hk, hbk, hkj⟩ := Finset.mem_filter.mp hkm
  have wrap (i) (hi : i ∈ s) := (f.cone i hi).2
  have base : 0 ≤ b ∧ b ≤ π / 2 := ⟨hb, hbQ.le⟩
  by_cases hn : 0 ≤ ν k
  · have angle_range (i) (hi : i ∈ s) (hij : θ i ≤ θ j) :
        0 ≤ 0 + ν i ∧ 0 + ν i ≤ π := by
      by_cases hbi : b < θ i
      · have hlo := hn.trans (hmin i (mem i hi hbi hij))
        have hhi := (f.turn i hi hbi hij).2.1
        exact ⟨by linarith, by linarith⟩
      · rw [f.before i hi (le_of_not_gt hbi)]
        exact ⟨by linarith [(h.angle i hi).1], by linarith⟩
    obtain ⟨h0, hπ⟩ := angle_range j hj le_rfl
    refine ⟨0, le_rfl, by linarith, sin_nonneg_of_nonneg_of_le_pi h0 hπ, ?_, Or.inl rfl⟩
    intro r
    have ho := offset_le base (γ := 0) ⟨le_rfl, by linarith⟩ hoff
    refine le_trans ?_ (le_add_of_nonneg_left (sub_nonneg.mpr ho))
    apply cap_comparison h _ (show σ + 0 ≤ θ j by linarith [(f.cone j hj).1]) _ _ r
    · intro i hi
      linarith [wrap i hi]
    · intro i hi hij
      exact angle_range i hi hij.le
    · intro i hi hiσ
      exfalso
      linarith [(f.cone i hi).1]
  · let φ := -ν k
    have hφ : 0 < φ := neg_pos.mpr (lt_of_not_ge hn)
    have hφk : φ + ν k = 0 := neg_add_cancel (ν k)
    obtain ⟨hklo, _, hkσ⟩ := f.turn k hk hbk hkj
    have hbφ : b + φ < π / 2 := by linarith
    have hf : φ < π / 2 := by linarith
    have bounds (i) (hi : i ∈ s) (hij : θ i ≤ θ j) :
        0 ≤ φ + ν i ∧ φ + ν i ≤ π / 2 ∧ σ ≤ θ i + ν i := by
      by_cases hbi : b < θ i
      · have h1 := hmin i (mem i hi hbi hij)
        have h2 := f.spread i hi hbi hij k hk hbk hkj
        exact ⟨by linarith, by linarith, (f.turn i hi hbi hij).2.2⟩
      · rw [f.before i hi (le_of_not_gt hbi)]
        have hz := (h.angle i hi).1
        exact ⟨by linarith, by linarith, by linarith [(f.cone i hi).1]⟩
    have bound (y : ℝ) (hky : θ k ≤ y) (hyj : y ≤ θ j) :
        LidBound s L θ ν b σ u v φ y := by
      intro r
      have ho := offset_le base ⟨hφ.le, hf.le⟩ hoff
      have need : σ + φ ≤ y := by linarith
      refine le_trans ?_ (le_add_of_nonneg_left (sub_nonneg.mpr ho))
      apply cap_comparison h _ need _ _ r
      · intro i hi
        linarith [wrap i hi]
      · intro i hi hiy
        obtain ⟨h0, h1, _⟩ := bounds i hi (hiy.le.trans hyj)
        exact ⟨h0, by linarith⟩
      · intro i hi hiσ
        obtain ⟨_, h1, h2⟩ := bounds i hi ((hiσ.le.trans need).trans hyj)
        exact ⟨by linarith, h1⟩
    obtain ⟨h0, h1, _⟩ := bounds j hj le_rfl
    exact ⟨φ, hφ.le, hf, sin_nonneg_of_nonneg_of_le_pi h0 (by linarith),
      bound _ hkj le_rfl, Or.inr ⟨k, hk, hbk, hkj, hφk, bound _ le_rfl hkj⟩⟩

abbrev Point := ℝ × ℝ

def proj (γ : ℝ) (p : Point) : ℝ := cos γ * p.1 + sin γ * p.2

def bary (u v w : ℝ) (a b c : Point) : Point :=
  (u * a.1 + v * b.1 + w * c.1, u * a.2 + v * b.2 + w * c.2)

theorem bary_le {u v w D γ : ℝ} {a b c : Point}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1)
    (ha : proj γ a ≤ D) (hb : proj γ b ≤ D) (hc : proj γ c ≤ D) :
    proj γ (bary u v w a b c) ≤ D := by
  calc
    _ = u * proj γ a + v * proj γ b + w * proj γ c := by unfold proj bary; dsimp; ring
    _ ≤ u * D + v * D + w * D := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv))
      (mul_le_mul_of_nonneg_left hc hw)
    _ = D := by rw [← add_mul, ← add_mul, hs, one_mul]

private theorem change_axis {φ γ : ℝ} {p : Point}
    (hf : 0 < sin φ) (hg : 0 ≤ sin γ)
    (hx : p.1 * (sin φ * cos γ - cos φ * sin γ) ≤ 0)
    (hp : proj φ p ≤ 0) : proj γ p ≤ 0 := by
  have h : sin φ * proj γ p ≤ 0 := by
    calc
      _ = p.1 * (sin φ * cos γ - cos φ * sin γ) + sin γ * proj φ p := by
        unfold proj
        ring
      _ ≤ 0 := add_nonpos hx (mul_nonpos_of_nonneg_of_nonpos hg hp)
  by_contra! hpos
  exact (not_lt_of_ge h) (mul_pos hf hpos)

/- The triangle is on the nonpositive side of the lid comparison at φ.
The pivot c has x ≤ 0. Only the two upper vertices a,b need the new
bound at γ. This algebraic proof avoids any general position convention. -/
theorem clipped_triangle {u v w D γ φ : ℝ} {a b c : Point}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1)
    (hf : 0 < sin φ) (hg : 0 ≤ sin γ) (hD : 0 ≤ D)
    (hfa : proj φ a ≤ 0) (hfb : proj φ b ≤ 0) (hfc : proj φ c ≤ 0)
    (ha : proj γ a ≤ D) (hb : proj γ b ≤ D)
    (hc : c.1 ≤ 0) (hx : 0 ≤ (bary u v w a b c).1) :
    proj γ (bary u v w a b c) ≤ D := by
  rcases le_total (sin φ * cos γ - cos φ * sin γ) 0 with h | h
  · exact (change_axis hf hg (mul_nonpos_of_nonneg_of_nonpos hx h)
      (bary_le hu hv hw hs hfa hfb hfc)).trans hD
  · exact bary_le hu hv hw hs ha hb
      ((change_axis hf hg (mul_nonpos_of_nonpos_of_nonneg hc h) hfc).trans hD)

/- A reverse upper vertex is reached from the initial vertex by a native
offset change and a reverse prefix. Different endpoints may use different
prefixes. Coordinates are relative to e₀. -/
def ReverseEndpoint (s : Finset ι) (L θ : ι → ℝ) (γ : ℝ) (p : Point) : Prop :=
  ∃ (ν : ι → ℝ) (r a u v : ℝ), ReverseFan s θ ν r ∧
    (0 ≤ a ∧ a ≤ π / 2) ∧ (0 ≤ u ∧ u ≤ v) ∧
    proj γ p = u * cos (a + γ) - v * cos γ + reverseProjection s L θ ν γ r

theorem endpoint_le_strip (h : Cap s L θ) (sweep : Sweep s θ ψ d x)
    {p : Point} (hp : ReverseEndpoint s L θ (π - d) p) :
    proj (π - d) p ≤ stripProjection s L θ ψ d x := by
  obtain ⟨ν, r, a, u, v, fan, ha, hu, he⟩ := hp
  obtain ⟨hd, hdx, hx⟩ := sweep.range
  have hoff := offset_le (γ := π - d) ha ⟨by linarith, by linarith⟩ hu
  rw [he]
  exact (add_le_of_nonpos_left (sub_nonpos.mpr hoff)).trans (reverse_le_strip h sweep fan)

/- No point of the reverse triangle past the initial altitude can be a
point of the moved face with positive distance to its upper support. -/
theorem long_face_clear (h : Cap s L θ) (sweep : Sweep s θ ψ d x)
    {u v w φ : ℝ} {a b c p : Point}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1)
    (hf : 0 < φ ∧ φ < π / 2)
    (hfa : proj φ a ≤ 0) (hfb : proj φ b ≤ 0) (hfc : proj φ c ≤ 0)
    (ha : ReverseEndpoint s L θ (π - d) a) (hb : ReverseEndpoint s L θ (π - d) b)
    (hc : c.1 ≤ 0) (hx : 0 ≤ p.1)
    (hmoved : stripProjection s L θ ψ d x < proj (π - d) p) :
    p ≠ bary u v w a b c := by
  intro he
  subst p
  obtain ⟨hd, hdx, hπ⟩ := sweep.range
  have hφ := sin_pos_of_pos_of_lt_pi hf.1 (by linarith [hf.2, pi_pos])
  have hγ : 0 ≤ sin (π - d) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [pi_pos])
  exact (not_lt_of_ge (clipped_triangle hu hv hw hs hφ hγ (strip_nonneg h sweep)
    hfa hfb hfc (endpoint_le_strip h sweep ha) (endpoint_le_strip h sweep hb) hc hx)) hmoved

end Prismatoid

end

/-! ## PrismatoidPetals -/

/-!
The marked-edge argument in petal-unfolding.tex. P is the largest
protrusion over marked edges. An unmarked edge of protrusion p lies
between two marked edges at L,R. The same opposite vertex is exposed
throughout this interval. q is the tangential coordinate of a point
of the unmarked edge relative to that vertex.
-/

noncomputable section

namespace Prismatoid.Petals

open Real

def U (h p : ℝ) := √(h^2+p^2)+p

variable {h p P L θ R q φ σ : ℝ}

theorem offset_pos (hh : 0 < h) (p : ℝ) : 0 < U h p := by
  have he := Real.sq_sqrt (show 0 ≤ h^2+p^2 by positivity)
  have hn := Real.sqrt_nonneg (h^2+p^2)
  unfold U
  nlinarith [sq_pos_of_pos hh]

theorem offset_mono (hh : 0 < h) (hp : p ≤ P) : U h p ≤ U h P := by
  have he : (U h p - U h P) * (U h p * U h P + h^2) = 2*(p-P)*U h p*U h P := by
    have ha : U h p ^ 2 = 2*p*U h p+h^2 := by
      unfold U
      linarith only [Real.sq_sqrt (show 0 ≤ h^2+p^2 by positivity)]
    have hb : U h P ^ 2 = 2*P*U h P+h^2 := by
      unfold U
      linarith only [Real.sq_sqrt (show 0 ≤ h^2+P^2 by positivity)]
    linarith only [congrArg (fun z => z*U h P) ha, congrArg (fun z => z*U h p) hb]
  have hp' := offset_pos hh p
  have hP' := offset_pos hh P
  by_contra! hf
  have hl := mul_pos (sub_pos.mpr hf)
    (add_pos (mul_pos hp' hP') (sq_pos_of_pos hh))
  have hr := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (show 2*(p-P) ≤ 0 by linarith) hp'.le) hP'.le
  linarith

theorem scaled_offset (hh : 0 < h) (hp : 0 < p) {c C : ℝ} (hc : 0 ≤ c)
    (hC : c < C) (hle : p*c ≤ P*C) : U h p * c < U h P * C := by
  have he : (√(h^2+p^2)*c)^2 < (√(h^2+P^2)*C)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h1 := mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hC) (sq_pos_of_pos hh)
    have h2 := pow_le_pow_left₀ (mul_nonneg hp.le hc) hle 2
    linarith
  have hl := mul_nonneg (Real.sqrt_nonneg (h^2+P^2)) (hc.trans hC.le)
  have hlt : √(h^2+p^2)*c < √(h^2+P^2)*C := by nlinarith
  unfold U
  linarith

def leftSupport (P p L θ q : ℝ) := p*cos (θ-L)-q*sin (θ-L) ≤ P
def rightSupport (P p θ R q : ℝ) := p*cos (R-θ)+q*sin (R-θ) ≤ P

structure Run (P p L θ R : ℝ) : Prop where
  start : 0 ≤ L
  left : L < θ
  right : θ < R
  width : R-L < π
  near : θ < π/2
  endBounds : ∃ q, leftSupport P p L θ q ∧ rightSupport P p θ R q

namespace Run

theorem interpolate (r : Run P p L θ R) :
    p * sin (R-L) ≤ P * (sin (θ-L) + sin (R-θ)) := by
  obtain ⟨q,hl,hr⟩ := r.endBounds
  unfold leftSupport at hl
  unfold rightSupport at hr
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr r.left) (by linarith [r.width,r.right])
  have ht := sin_pos_of_pos_of_lt_pi (sub_pos.mpr r.right) (by linarith [r.width,r.left])
  rw [show R-L = (θ-L)+(R-θ) by ring,sin_add]
  linarith only [mul_le_mul_of_nonneg_right hl ht.le, mul_le_mul_of_nonneg_right hr hs.le]

theorem positive (r : Run P p L θ R) (hp : P < p) : 0 < P := by
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr r.left) (by linarith [r.width,r.right])
  have ht := sin_pos_of_pos_of_lt_pi (sub_pos.mpr r.right) (by linarith [r.width,r.left])
  have hwide : sin (R-L) ≤ sin (θ-L) + sin (R-θ) := by
    rw [show R-L = (θ-L)+(R-θ) by ring,sin_add]
    linarith only [mul_le_mul_of_nonneg_left (cos_le_one (R-θ)) hs.le,
      mul_le_mul_of_nonneg_left (cos_le_one (θ-L)) ht.le]
  have hn := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (r.left.trans r.right)) r.width
  by_contra! hP
  linarith only [r.interpolate,mul_lt_mul_of_pos_right hp hn,mul_le_mul_of_nonpos_left hwide hP]

theorem lower_bound (r : Run P p L θ R) (hP : 0 < P) (hp : P < p)
    (hφ : 0 ≤ φ) (hQ : θ+φ ≤ π/2) (hb : leftSupport P p L θ q) :
    p*cos (θ+φ)-q*sin (θ+φ) ≤ P*cos φ := by
  have hθ := r.start.trans_lt r.left
  have hw := sub_pos.mpr r.left
  have hs := sin_pos_of_pos_of_lt_pi hw (by linarith [r.width,r.right])
  have ht := sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ θ+φ by linarith) (by linarith [pi_pos])
  have hl := sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ L+φ by linarith [r.start]) (by linarith [pi_pos,r.left])
  have hc := cos_le_cos_of_nonneg_of_le_pi hφ
    (show L+φ ≤ π by linarith [pi_pos,r.left]) (by linarith [r.start])
  have he : sin (θ+φ)*cos (θ-L)-cos (θ+φ)*sin (θ-L) = sin (L+φ) := by
    rw [← sin_sub,show (θ+φ)-(θ-L)=L+φ by ring]
  have hf : sin (θ-L)*cos (L+φ)+cos (θ-L)*sin (L+φ) = sin (θ+φ) := by
    rw [← sin_add,show (θ-L)+(L+φ)=θ+φ by ring]
  unfold leftSupport at hb
  apply le_of_mul_le_mul_right _ hs
  linarith only [mul_le_mul_of_nonneg_right hb ht,congrArg (fun x => p*x) he,
    congrArg (fun x => P*x) hf,mul_le_mul_of_nonneg_right hp.le hl,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cos_le_one (θ-L)) hP.le) hl,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hP.le) hs.le]

/-- Tilt as far as R when R is in the first quadrant. The sine
interpolation estimate becomes strict after projecting. -/
theorem tilted (r : Run P p L θ R) (hP : 0 < P) (hp : 0 < p) (hR : R ≤ π/2) :
    p*cos R < P*cos (R-θ) := by
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr r.left) (by linarith [r.width,r.right])
  have hz := sub_pos.mpr (r.left.trans r.right)
  have h1 := cos_lt_cos_of_nonneg_of_le_pi le_rfl r.width.le hz
  rw [cos_zero] at h1
  have hc : 0 ≤ cos (R-L) := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_pos]) (by linarith [r.start])
  have he : sin (R-L) * cos (R-θ) - sin (R-θ) * cos (R-L) = sin (θ-L) := by
    rw [mul_comm (sin (R-θ)) (cos (R-L)),← sin_sub,show (R-L)-(R-θ) = θ-L by ring]
  have hstrict : (sin (θ-L) + sin (R-θ)) * cos (R-L) < sin (R-L) * cos (R-θ) := by
    linarith only [he, mul_lt_mul_of_pos_left h1 hs]
  have hc' := cos_le_cos_of_nonneg_of_le_pi hz.le (show R ≤ π by linarith [pi_pos])
    (by linarith [r.start])
  have hh := mul_le_mul_of_nonneg_left hc' hp.le
  apply lt_of_le_of_lt hh
  apply lt_of_mul_lt_mul_right _ (sin_pos_of_pos_of_lt_pi hz r.width).le
  linarith only [mul_le_mul_of_nonneg_right r.interpolate hc,mul_lt_mul_of_pos_left hstrict hP]

end Run


/-- A direction for which every point of the bottom edge, and the tip,
lie strictly below the projection $U(P) cos φ$ relative to a. -/
structure Safe (h P p L θ R σ φ : ℝ) : Prop where
  angle : 0 ≤ φ ∧ θ + φ ≤ π/2
  reaches : σ + φ ≤ R
  tip : U h p * cos (θ+φ) < U h P * cos φ
  lower : ∀ q, leftSupport P p L θ q →
    p*cos (θ+φ)-q*sin (θ+φ) < U h P * cos φ

theorem Run.separator (hh : 0 < h) (r : Run P p L θ R) (hp : P < p) (hs : σ ≤ θ) :
    ∃ φ, Safe h P p L θ R σ φ := by
  have hP := r.positive hp
  have hpos := hP.trans hp
  have hθ := r.start.trans_lt r.left
  let φ := min R (π/2) - θ
  have hφ : 0 < φ := sub_pos.mpr (lt_min r.right r.near)
  have hR : θ + φ ≤ R := by
    dsimp [φ]
    linarith [min_le_left R (π/2)]
  have hQ : θ + φ ≤ π/2 := by
    dsimp [φ]
    linarith [min_le_right R (π/2)]
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hQ
  have hc1 := cos_lt_cos_of_nonneg_of_le_pi hφ.le
    (show θ+φ ≤ π by linarith [pi_pos]) (by linarith)
  have hb : p*cos (θ+φ) < P*cos φ := by
    by_cases hle : R ≤ π/2
    · simp only [φ,min_eq_left hle,show θ+(R-θ)=R by ring]
      exact r.tilted hP hpos hle
    · have he : θ+φ = π/2 := by
        dsimp [φ]
        rw [min_eq_right (le_of_not_ge hle)]
        ring
      have hcφ := cos_pos_of_mem_Ioo
        (show φ ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith⟩)
      rw [he,cos_pi_div_two,mul_zero]
      exact mul_pos hP hcφ
  have ho := scaled_offset hh hpos hc hc1 hb.le
  refine ⟨φ, ⟨hφ.le,hQ⟩, by linarith [r.left], ho, ?_⟩
  intro q hq
  have hcφ := cos_pos_of_mem_Ioo
    (show φ ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith⟩)
  have hu : P < U h P := by
    unfold U
    exact lt_add_of_pos_left _ (Real.sqrt_pos.mpr (by positivity))
  exact (r.lower_bound hP hp hφ.le hQ hq).trans_lt (mul_lt_mul_of_pos_right hu hcφ)

end Prismatoid.Petals

end

/-! ## PrismatoidCuts -/

/-!
Separating projections at a first zero and the wide terminal fan.

At a first zero r, ψ is the developed angle there and θ = arctan(q/h).
The native terminal rib has length D and direction r+θ. The developed
one has the same length and direction ψ+θ. A projection on t_a is a
signed distance to a line in direction n_a.
-/

noncomputable section

namespace Prismatoid.Cuts

open Real

variable {ι : Type*} {r ψ θ D a : ℝ}

structure Crossing (r ψ θ : ℝ) : Prop where
  stop : 0 < r ∧ r < π / 2
  turn : -r < ψ ∧ ψ < 0
  rib : 0 < θ ∧ θ < π / 2

def Axis (r ψ a : ℝ) : Prop := a ≤ ψ + π / 2 ∧ (r ≤ a ∨ a = ψ + π / 2)

def advances (ψ a : ℝ) : Prop := ∀ p, ψ ≤ p → p ≤ 0 → 0 ≤ cos (p-a)

def displacement (s : Finset ι) (L x p : ι → ℝ) (a : ℝ) : ℝ :=
  ∑ i ∈ s, L i * (cos (p i - a) - cos (x i - a))

structure BottomEdges (s : Finset ι) (L x p : ι → ℝ) (r ψ : ℝ) : Prop where
  length : ∀ i ∈ s, 0 < L i
  angle : ∀ i ∈ s, 0 < x i ∧ x i < r
  turn : ∀ i ∈ s, -x i ≤ p i ∧ ψ ≤ p i ∧ p i ≤ 0 ∧ p i - ψ ≤ r - x i

variable {s : Finset ι} {L x p : ι → ℝ}

theorem axis_advances (c : Crossing r ψ θ) (h : Axis r ψ a) : advances ψ a := by
  obtain ⟨hr, hr'⟩ := c.stop
  obtain ⟨hl, _⟩ := c.turn
  obtain ⟨ha, he⟩ := h
  intro q hq hq'
  apply cos_nonneg_of_neg_pi_div_two_le_of_le
  · linarith
  · rcases he with h | h <;> linarith

theorem moved_edge (c : Crossing r ψ θ) (h : Axis r ψ a)
    (e : BottomEdges s L x p r ψ) (i : ι) (hi : i ∈ s) :
    L i * (cos (p i - a) - cos (x i - a)) < 0 := by
  obtain ⟨h0, h1⟩ := e.angle i hi
  obtain ⟨hl, hp, hp0, hreach⟩ := e.turn i hi
  obtain ⟨ha, he⟩ := h
  have hmid : x i + p i < 2*a := by
    rcases he with h | h <;> linarith [c.stop.2]
  have habs : |x i - a| < -(p i - a) := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hc := cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) (by linarith) habs
  rw [cos_abs, cos_neg] at hc
  exact mul_neg_of_pos_of_neg (e.length i hi) (sub_neg.mpr hc)

theorem moved_nonpos (c : Crossing r ψ θ) (h : Axis r ψ a)
    (e : BottomEdges s L x p r ψ) : displacement s L x p a ≤ 0 :=
  Finset.sum_nonpos fun i hi => (moved_edge c h e i hi).le

/- The chosen line puts the actual strip and the native segment on
opposite sides. Either this already clears the ray, or the direction
r is a second advancing axis on which both end projections are lower
than the level D sin θ of the ray. -/
theorem first_cut (c : Crossing r ψ θ) (e : BottomEdges s L x p r ψ) (hd : 0 < D) :
    ∃ ω, advances ψ ω ∧ displacement s L x p ω ≤ 0 ∧
      displacement s L x p ω + D * sin (ψ + θ - ω) < 0 ∧
      0 ≤ D * sin (r + θ - ω) ∧
      (0 ≤ sin (r - ω) ∨
        (advances ψ r ∧ displacement s L x p r ≤ 0 ∧
         displacement s L x p r + D * sin (ψ + θ - r) < D * sin θ)) := by
  let ω := min (r+θ) (ψ+π/2)
  obtain ⟨hr, hr'⟩ := c.stop
  obtain ⟨hψ, hψ'⟩ := c.turn
  obtain ⟨ht, ht'⟩ := c.rib
  have hlo : 0 < ω := lt_min (by linarith) (by linarith)
  have h1 : ω ≤ r + θ := min_le_left _ _
  have h2 : ω ≤ ψ + π/2 := min_le_right _ _
  have h3 : ψ + θ < ω := lt_min (by linarith) (by linarith)
  have axis : Axis r ψ ω := by
    refine ⟨h2, ?_⟩
    rcases le_total (r+θ) (ψ+π/2) with h | h
    · left
      exact le_trans (le_add_of_nonneg_right ht.le) (min_eq_left h).ge
    · exact Or.inr (min_eq_right h)
  have hs := moved_nonpos c axis e
  refine ⟨ω, axis_advances c axis, hs, ?_, ?_, ?_⟩
  · have hsin : 0 < sin (ω - (ψ+θ)) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [← neg_sub ω (ψ+θ), sin_neg, mul_neg]
    linarith [mul_pos hd hsin]
  · exact mul_nonneg hd.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · by_cases hw : ω ≤ r
    · exact Or.inl (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    right
    have ar : Axis r ψ r := ⟨by linarith, Or.inl le_rfl⟩
    have hsr := moved_nonpos c ar e
    refine ⟨axis_advances c ar, hsr, ?_⟩
    have hsin : sin (ψ + θ - r) < sin θ := by
      apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
    linarith [mul_lt_mul_of_pos_left hsin hd]

/- In the frame of the left comparison arc, a native vertex (X,Y)
with Y below q can only occur after an edge beyond a quarter-turn.
At the developed vertex, even equality with q forces X' ≤ 0. -/
theorem wide_vertex {X Y q u α s : ℝ} (hx : X ≤ 0) (hbelow : Y < q → π / 2 < α)
    (hs : 0 < s ∧ s < π) (ha : α ≤ s) (hu : 0 < u)
    (hy : Y + u * sin s ≤ q) : X + u * cos s ≤ 0 := by
  have hp := mul_pos hu (sin_pos_of_pos_of_lt_pi hs.1 hs.2)
  have hw := hbelow (by linarith)
  exact add_nonpos hx (mul_nonpos_of_nonneg_of_nonpos hu.le
    (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hs.2, pi_pos])))

private theorem polar_y {L a q : ℝ} (hL : 0 < L) (hq : q < 0)
    (ha : -(π/2) < a) (ha' : a < π)
    (safe : L * sin a ≤ q → L * cos a ≤ 0) : q < L * sin a := by
  by_contra! h
  rcases lt_or_ge a 0 with hneg | hpos
  · have hp := cos_pos_of_mem_Ioo (x := a) ⟨ha, by linarith [pi_pos]⟩
    exact (not_lt_of_ge (safe h)) (mul_pos hL hp)
  · have hp := mul_nonneg hL.le (sin_nonneg_of_nonneg_of_le_pi hpos ha'.le)
    linarith

/- A closed triangle with its pivot at the origin cannot hit (x,q)
with x positive. This includes boundary contacts with the open ray. -/
theorem terminal_ray {a b U V q u v : ℝ}
    (ha : -(π/2) < a) (hb : b < π + π/2) (hab : a < b) (hwidth : b-a < π)
    (hU : 0 < U) (hV : 0 < V) (hq : q < 0)
    (sa : U * sin a ≤ q → U * cos a ≤ 0)
    (sb : V * sin b ≤ q → V * cos b ≤ 0)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u + v ≤ 1)
    (hx : 0 < u * (U * cos a) + v * (V * cos b))
    (hy : u * (U * sin a) + v * (V * sin b) = q) : False := by
  have hbπ : b < π := by
    by_contra! hπ
    have ha0 : 0 < a := by linarith
    have hal : a < π/2 := by
      by_contra! hl
      have hc := cos_nonpos_of_pi_div_two_le_of_le hl (hab.le.trans hb.le)
      have hd := cos_nonpos_of_pi_div_two_le_of_le (hπ.trans' (by linarith [pi_pos])) hb.le
      exact (not_lt_of_ge (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hu (mul_nonpos_of_nonneg_of_nonpos hU.le hc))
        (mul_nonpos_of_nonneg_of_nonpos hv (mul_nonpos_of_nonneg_of_nonpos hV.le hd)))) hx
    have hc := cos_pos_of_mem_Ioo (x := a) ⟨ha, hal⟩
    have hs := sin_pos_of_pos_of_lt_pi ha0 (by linarith)
    have hdet := mul_nonneg (mul_nonneg hv hV.le)
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hab.le) hwidth.le)
    rw [sin_sub] at hdet
    have hn := mul_neg_of_pos_of_neg hc hq
    rw [← hy] at hn
    linarith [mul_pos hs hx]
  have ya := polar_y hU hq ha (hab.trans hbπ) sa
  have yb := polar_y hV hq (ha.trans hab) hbπ sb
  have hsum : 0 < u+v := by
    by_contra! hn
    rw [show u = 0 by linarith, show v = 0 by linarith] at hx
    linarith
  have hstrict : (u+v)*q < u*(U*sin a)+v*(V*sin b) := by
    rcases lt_or_ge 0 u with hp | hnp
    · linarith [mul_lt_mul_of_pos_left ya hp, mul_le_mul_of_nonneg_left yb.le hv]
    · linarith [mul_lt_mul_of_pos_left yb (show 0 < v by linarith),
        mul_le_mul_of_nonneg_left ya.le hu]
  linarith [mul_le_mul_of_nonpos_right hw hq.le]

/- The wide adjacent case. Translate the initial tip to 0 and write
the pivot as (X,Y) and the other hinge endpoint as z=(x,y).
The pivot is strictly on the interior side of that upper edge. -/
theorem wide_hinge {X Y x y β ℓ : ℝ}
    (hβ : -π < β) (hturn : β < -(π/2)) (hl : 0 < ℓ)
    (hx : x = -ℓ * sin β) (hy : y = ℓ * cos β) (hX : X < 0)
    (hp : X * cos β + Y * sin β < 0) :
    x > 0 ∧ y < 0 ∧ Y > 0 ∧ x*Y-y*X > 0 := by
  have hsin := sin_pos_of_pos_of_lt_pi (show 0 < -β by linarith [pi_pos])
    (show -β < π by linarith)
  rw [sin_neg] at hsin
  have hcos : cos β < 0 := by
    rw [← cos_neg,← cos_pi_div_two] -- compare with the right angle
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) (by linarith)
  have hx' : 0 < x := by rw [hx,neg_mul,← mul_neg]; exact mul_pos hl hsin
  have hy' : y < 0 := by rw [hy]; exact mul_neg_of_pos_of_neg hl hcos
  have hd : 0 < x*Y-y*X := by
    rw [hx,hy]
    linarith only [mul_neg_of_pos_of_neg hl hp]
  have hY := pos_of_mul_pos_right (show 0 < x*Y by linarith [mul_pos_of_neg_of_neg hy' hX]) hx'.le
  exact ⟨hx',hy',hY,hd⟩

/-- The part of the closed triangle on y ≤ 0 is a nonnegative
horizontal translate of the hinge, strictly positive off that edge. -/
theorem wide_translate {X Y x y w v : ℝ}
    (hy : y < 0) (hY : 0 < Y) (hd : 0 < x*Y-y*X)
    (hw : 0 ≤ w) (ht : w+v ≤ 1) (hp : w*Y+v*y ≤ 0) :
    ∃ t δ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ δ ∧ (0 < w → 0 < δ) ∧
      w*X+v*x = t*x+δ ∧ w*Y+v*y = t*y := by
  let t := (w*Y+v*y)/y
  have he : t*y = w*Y+v*y := div_mul_cancel₀ _ hy.ne
  have ht0 : 0 ≤ t := div_nonneg_of_nonpos hp hy.le
  have htv : t ≤ v := le_of_mul_le_mul_right
    (show t*(-y) ≤ v*(-y) by linarith [mul_nonneg hw hY.le]) (neg_pos.mpr hy)
  let δ := w*X+v*x-t*x
  have hδ : δ * (-y) = w*(x*Y-y*X) := by
    unfold δ
    linarith only [congrArg (fun s => x*s) he]
  have hδ0 : 0 ≤ δ :=
    nonneg_of_mul_nonneg_left (hδ.ge.trans' (mul_nonneg hw hd.le)) (neg_pos.mpr hy)
  refine ⟨t,δ,ht0,by linarith,hδ0,?_,by unfold δ; ring,he.symm⟩
  intro hw'
  exact pos_of_mul_pos_left ((mul_pos hw' hd).trans_eq hδ.symm) (neg_pos.mpr hy).le

end Prismatoid.Cuts

end

/-! ## PrismatoidLid -/

/-!
Planar separation for the petal theorem, with the origin at the original
upper vertex a₀. A closed cyclic edge list (s,ℓ,α) gives the lid as a
convex hull of reflected prefix sums. The comparisons below quantify
over every point of that hull, including all its boundary edges.
-/

noncomputable section

namespace Prismatoid.Petals

open Set Real

variable {ι : Type*} {s : Finset ι} {ℓ α γ : ι → ℝ}
variable {φ σ h P p θ L R q : ℝ} {A B : Set Point} {a b z : Point}

def frame (θ u v : ℝ) : Point := (u*cos θ - v*sin θ,u*sin θ + v*cos θ)

theorem frame_proj (d θ u v : ℝ) :
    proj d (frame θ u v) = u*cos (d-θ)+v*sin (d-θ) := by
  unfold proj frame
  simp only [cos_sub,sin_sub]
  ring

theorem frame_tilt (φ θ u v : ℝ) :
    proj (-φ) (frame θ u v) = u*cos (θ+φ)-v*sin (θ+φ) := by
  rw [frame_proj, show -φ-θ = -(θ+φ) by ring, sin_neg,cos_neg]
  ring

theorem proj_plus (d : ℝ) (a b : Point) : proj d (a+b) = proj d a + proj d b := by
  unfold proj
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem proj_linear (d u v : ℝ) (a b : Point) :
    proj d (u • a + v • b) = u*proj d a + v*proj d b := by
  rw [proj_plus]
  unfold proj
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem hull_le {d C : ℝ} (ha : a ∈ convexHull ℝ A)
    (h : ∀ x ∈ A, proj d x ≤ C) : proj d a ≤ C := by
  suffices convexHull ℝ A ⊆ {x | proj d x ≤ C} from this ha
  apply convexHull_min (fun _ hx => h _ hx)
  intro x hx y hy u v hu hv huv
  change proj d x ≤ C at hx
  change proj d y ≤ C at hy
  change proj d (u • x + v • y) ≤ C
  rw [proj_linear]
  linarith only [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
    congrArg (fun t => t*C) huv]

theorem hull_ge {d C : ℝ} (ha : a ∈ convexHull ℝ A)
    (h : ∀ x ∈ A, C ≤ proj d x) : C ≤ proj d a := by
  suffices convexHull ℝ A ⊆ {x | C ≤ proj d x} from this ha
  apply convexHull_min (fun _ hx => h _ hx)
  intro x hx y hy u v hu hv huv
  change C ≤ proj d x at hx
  change C ≤ proj d y at hy
  change C ≤ proj d (u • x + v • y)
  rw [proj_linear]
  linarith only [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
    congrArg (fun t => t*C) huv]

def chain (s : Finset ι) (ℓ α γ : ι → ℝ) (r : ℝ) : Point :=
  ∑ i ∈ s, if α i < r then frame (γ i) 0 (ℓ i) else 0

theorem proj_chain (s : Finset ι) (ℓ α γ : ι → ℝ) (r d : ℝ) :
    proj d (chain s ℓ α γ r) = ∑ i ∈ s, if α i < r then ℓ i * sin (d - γ i) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chain,proj]
  | @insert i s hi ih =>
    unfold chain at *
    rw [Finset.sum_insert hi, Finset.sum_insert hi, proj_plus, ih]
    by_cases h : α i < r <;> simp [h,frame_proj]
    simp [proj]

theorem loss_chain (s : Finset ι) (ℓ α γ : ι → ℝ) (r φ : ℝ) :
    proj (-φ) (chain s ℓ α γ r) = -stripProjection s ℓ α γ φ r := by
  rw [proj_chain]
  unfold stripProjection
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : α i < r
  · rw [ite_eq_left hi,ite_eq_left hi,show -φ-γ i = -(φ+γ i) by ring,sin_neg,mul_neg]
  · simp [hi]

def reflect (σ v : ℝ) (a : Point) : Point :=
  (v - a.1*cos σ - a.2*sin σ, -a.1*sin σ + a.2*cos σ)

def lid (s : Finset ι) (ℓ α : ι → ℝ) (σ v : ℝ) : Set Point :=
  convexHull ℝ (Set.range fun r : ℝ => reflect σ v (chain s ℓ α α r))

theorem reflected_proj (φ σ v : ℝ) (a : Point) :
    proj (-φ) (reflect σ v a) = v*cos φ - proj (σ+φ) a := by
  unfold proj reflect
  simp only [cos_neg,sin_neg,cos_add,sin_add]
  ring

theorem lid_ge {C v : ℝ} (hx : ∀ r, nativeProjection s ℓ α (σ+φ) r ≤ C)
    (hz : z ∈ lid s ℓ α σ v) : v*cos φ-C ≤ proj (-φ) z := by
  apply hull_ge hz
  rintro _ ⟨r,rfl⟩
  rw [reflected_proj,proj_chain]
  exact sub_le_sub_left (hx r) _

/-- Every bound concerns the entire geometric sets. A positive
first component also excludes the open rightward sweep of the lid. -/
def Clears (A B : Set Point) : Prop :=
  ∃ φ, 0 < cos φ ∧ ∀ x ∈ A, ∀ z ∈ B, proj (-φ) x ≤ proj (-φ) z

def StrictlyClears (A B : Set Point) : Prop :=
  ∃ φ, 0 < cos φ ∧ ∀ x ∈ A, ∀ z ∈ B, proj (-φ) x < proj (-φ) z

theorem StrictlyClears.weak (h : StrictlyClears A B) : Clears A B := by
  obtain ⟨φ,hc,hm⟩ := h
  exact ⟨φ,hc,fun x hx z hz => (hm x hx z hz).le⟩

theorem Clears.translate (h : Clears A B) {δ : ℝ} (hd : 0 < δ) (hz : z ∈ B) :
    z + (δ, 0) ∉ A := by
  obtain ⟨φ,hc,hm⟩ := h
  intro he
  have h' := hm _ he z hz
  rw [proj_plus] at h'
  have hh : proj (-φ) (δ,0) = cos φ * δ := by simp [proj]
  linarith [mul_pos hc hd]


/-- In the travel frame, σ ranges from the preceding edge to the
following edge at the starting vertex of the original lid. No original
upper edge is strictly between θ and R. -/
structure RunCap (s : Finset ι) (ℓ α : ι → ℝ) (θ R σ : ℝ) : Prop where
  cap : Cap s ℓ α
  cone : ∀ i ∈ s, σ ≤ α i ∧ α i ≤ 2*π+σ
  gap : ∀ i ∈ s, α i < R → α i ≤ θ

theorem RunCap.support (c : RunCap s ℓ α θ R σ)
    (ha : 0 ≤ φ ∧ θ+φ ≤ π/2) (hb : σ+φ ≤ R) {v : ℝ}
    (hz : z ∈ lid s ℓ α σ v) :
    proj (-φ) (chain s ℓ α α R)+v*cos φ ≤ proj (-φ) z := by
  have hm : ∀ r, nativeProjection s ℓ α (σ+φ) r ≤ stripProjection s ℓ α α φ R := by
    intro r
    apply cap_comparison c.cap _ hb _ _ r
    · intro i hi
      linarith [(c.cone i hi).2,ha.1]
    · intro i hi hir
      exact ⟨add_nonneg ha.1 (c.cap.angle i hi).1,
        by linarith [ha.2,c.gap i hi hir,pi_pos]⟩
    · intro i hi hir
      exact ⟨by linarith [(c.cone i hi).1,(c.cap.angle i hi).1],
        by linarith [ha.2,c.gap i hi (hir.trans_le hb)]⟩
  rw [loss_chain]
  linarith only [lid_ge hm hz]

def triangle (a b c : Point) := convexHull ℝ ({a,b,c} : Set Point)

theorem tri_le {d C : ℝ} {c x : Point} (hx : x ∈ triangle a b c)
    (ha : proj d a ≤ C) (hb : proj d b ≤ C) (hc : proj d c ≤ C) :
    proj d x ≤ C := by
  apply hull_le hx
  intro y hy
  simp only [mem_insert_iff,mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

theorem tri_lt {d C : ℝ} {c x : Point} (hx : x ∈ triangle a b c)
    (ha : proj d a < C) (hb : proj d b < C) (hc : proj d c < C) :
    proj d x < C := by
  apply lt_of_le_of_lt _ (max_lt ha (max_lt hb hc))
  exact tri_le hx (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

def bottomTriangle (a : Point) (h p θ q₁ q₂ : ℝ) :=
  triangle (a + frame θ (U h p) 0) (a + frame θ p q₁) (a + frame θ p q₂)

/-- The tilted separator for the entire unmarked triangle against the
entire reflected lid. For p ≤ P use the horizontal bound instead. -/
theorem tilted_separator (hh : 0 < h) (c : RunCap s ℓ α θ R σ)
    (r : Run P p L θ R) (hp : P < p) (hs : σ ≤ θ) {q₁ q₂ : ℝ}
    (h₁ : leftSupport P p L θ q₁) (h₂ : leftSupport P p L θ q₂) :
    StrictlyClears (bottomTriangle (chain s ℓ α α R) h p θ q₁ q₂)
      (lid s ℓ α σ (U h P)) := by
  obtain ⟨φ,hf⟩ := r.separator hh hp hs
  refine ⟨φ, cos_pos_of_mem_Ioo ⟨by linarith [hf.angle.1,pi_pos],
    by linarith [hf.angle.2,r.start,r.left]⟩, ?_⟩
  intro x hx z hz
  apply lt_of_lt_of_le _ (c.support hf.angle hf.reaches hz)
  apply tri_lt hx
  · rw [proj_plus,frame_tilt,zero_mul,sub_zero]
    exact add_lt_add_right hf.tip _
  · rw [proj_plus,frame_tilt]
    exact add_lt_add_right (hf.lower _ h₁) _
  · rw [proj_plus,frame_tilt]
    exact add_lt_add_right (hf.lower _ h₂) _



/- The first coordinate in this frame is measured from a₀. The start
of edge i is the sum of all preceding edges, native through θ and
developed thereafter, plus the native offset at the root of the fan. -/
def fanStart (s : Finset ι) (ℓ α γ : ι → ℝ) (θ u r : ℝ) :=
  chain s ℓ α γ r + frame θ u 0

def fanTriangle (s : Finset ι) (ℓ α γ : ι → ℝ) (θ u : ℝ) (j : ι) (b : Point) :=
  let x := fanStart s ℓ α γ θ u (α j)
  triangle x (x + frame (γ j) 0 (ℓ j)) b

theorem start_below {u v r : ℝ} (h : LidBound s ℓ α γ θ σ u v φ r)
    (hz : z ∈ lid s ℓ α σ v) :
    proj (-φ) (fanStart s ℓ α γ θ u r) ≤ proj (-φ) z := by
  unfold fanStart
  rw [proj_plus,loss_chain,frame_tilt,zero_mul,sub_zero]
  linarith only [lid_ge h hz]

theorem lid_forward {v : ℝ} (c : Cap s ℓ α)
    (cone : ∀ i ∈ s, σ ≤ α i ∧ α i ≤ 2*π+σ)
    (hz : z ∈ lid s ℓ α σ v) : v ≤ z.1 := by
  have hb : ∀ r, nativeProjection s ℓ α (σ+0) r ≤
      stripProjection s ℓ α α 0 (σ+0) := by
    intro r
    refine cap_comparison c ?_ le_rfl ?_ ?_ r
    · intro i hi
      linarith [(cone i hi).2]
    · intro i hi hlt
      exfalso
      linarith [(cone i hi).1]
    · intro i hi hlt
      exfalso
      linarith [(cone i hi).1]
  have he : stripProjection s ℓ α α 0 (σ+0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [ite_eq_right (show ¬ α i < σ+0 by linarith [(cone i hi).1])]
  have hle := lid_ge hb hz
  rw [he] at hle
  simpa [proj] using hle

/-- The common pivot is on the negative side of every incident upper
edge, and has strictly smaller first coordinate than the root tip. -/
structure Pivot (s : Finset ι) (ℓ α γ : ι → ℝ) (θ u v : ℝ) (j : ι) (b : Point) : Prop where
  back : b.1 < v
  edge : ∀ k ∈ s, θ < α k → α k ≤ α j →
    proj (γ k) b < proj (γ k) (fanStart s ℓ α γ θ u (α k))

/-- With a marked fan root, the separating direction can be chosen
simultaneously for the closed fan triangle and the closed lid. There
is strict separation at the pivot, so interiors are disjoint. -/
theorem fan_separator {j : ι} (hh : 0 < h) (hp : p ≤ P)
    (c : Cap s ℓ α) (f : LidFan s α γ θ σ j)
    (k : Pivot s ℓ α γ θ (U h p) (U h P) j b) :
    ∃ φ, 0 < cos φ ∧ ∀ z ∈ lid s ℓ α σ (U h P),
      proj (-φ) b < proj (-φ) z ∧ ∀ x ∈ fanTriangle s ℓ α γ θ (U h p) j b,
        proj (-φ) x ≤ proj (-φ) z := by
  obtain ⟨φ,h0,hQ,hj,hx,hs⟩ :=
    lid_separator c f ⟨(offset_pos hh p).le,offset_mono hh hp⟩
  refine ⟨φ,cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hQ⟩,?_⟩
  intro z hz
  have he := start_below hx hz
  have hb : proj (-φ) b < proj (-φ) z := by
    rcases hs with h | ⟨i,hi,ht,hij,heq,hs⟩
    · rw [h]
      simpa [proj] using (k.back.trans_le (lid_forward c f.cone hz))
    · have hr := k.edge i hi ht hij
      rw [show γ i = -φ by linarith] at hr
      exact hr.trans_le (start_below hs hz)
  refine ⟨hb,?_⟩
  intro x hxf
  refine tri_le hxf he ?_ hb.le
  rw [proj_plus,frame_tilt,zero_mul,zero_sub,add_comm (γ j) φ]
  linarith only [he,mul_nonneg (c.length j f.edge.1) hj]

theorem fan_clears {j : ι} (hh : 0 < h) (hp : p ≤ P)
    (c : Cap s ℓ α) (f : LidFan s α γ θ σ j)
    (k : Pivot s ℓ α γ θ (U h p) (U h P) j b) :
    Clears (fanTriangle s ℓ α γ θ (U h p) j b) (lid s ℓ α σ (U h P)) := by
  obtain ⟨φ,hc,hs⟩ := fan_separator hh hp c f k
  exact ⟨φ,hc,fun x hx z hz => (hs z hz).2 x hx⟩

/-- The wedge of a wide first triangle that exits its ordinary
region cannot hit any face that passed the directional comparison.
Positions in the local spill formula are relative to the hinge start. -/
theorem spill_clear {X Y x y w v : ℝ} {e : Point} (hc : Clears A B)
    (seg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → e + (t*x,t*y) ∈ B)
    (hy : y < 0) (hY : 0 < Y) (hd : 0 < x*Y-y*X)
    (hw : 0 < w) (ht : w+v ≤ 1) (hp : w*Y+v*y ≤ 0) :
    e + (w*X+v*x,w*Y+v*y) ∉ A := by
  obtain ⟨t,δ,h0,h1,_,hd',hx',hy'⟩ := Cuts.wide_translate hy hY hd hw.le ht hp
  rw [hx',hy',show (t*x+δ,t*y) = ((t*x,t*y) : Point)+(δ,0) by simp,← add_assoc]
  exact hc.translate (hd' hw) (seg t h0 h1)


end Prismatoid.Petals

end

/-! ## PrismatoidAssembly -/

/-!
Connecting the marking, development and separator lemmas. For each
local comparison the origin is a₀. The angles of the cyclic upper
edge list s are in (0,2π], with a shared root recorded at 2π.
The event sets A,B use a one-turn chart containing zero and the gap
being considered. This chart may extend to negative angles.
-/

noncomputable section

namespace Prismatoid.Assembly

open Real Petals Marks

variable {B A s : Finset ℝ} {p ℓ γ : ℝ → ℝ} {b : Point}
variable {q q₁ q₂ h L θ R σ : ℝ}

def afterVertex (s : Finset ℝ) (ℓ : ℝ → ℝ) (θ : ℝ) : Point :=
  ∑ i ∈ s, if i ≤ θ then frame i 0 (ℓ i) else 0

theorem same_vertex (hl : L ≤ θ) (hr : θ < R)
    (hg : ∀ z ∈ s, z < R → z ≤ L) :
    afterVertex s ℓ θ = chain s ℓ id id R := by
  apply Finset.sum_congr rfl
  intro i hi
  have he : i ≤ θ ↔ i < R := ⟨fun h => h.trans_lt hr,fun h => (hg i hi h).trans hl⟩
  simp [he]

theorem before_support (hg : ∀ z ∈ s, z < R → z ≤ L) (hw : L < R) :
    proj L (chain s ℓ id id L) = proj L (chain s ℓ id id R) := by
  rw [proj_chain,proj_chain]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [id]
  by_cases he : i < L
  · simp [he,he.trans hw]
  by_cases hf : i < R
  · have h : i = L := le_antisymm (hg _ hi hf) (le_of_not_gt he)
    simp [h]
  · simp [he,hf]

/-- These are the base support inequalities in the original coordinates.
For a normal x of B, p x is s_B-s_A and the prefix before x ends
at a supporting vertex of A in that direction. -/
def onBase (B s : Finset ℝ) (p ℓ : ℝ → ℝ) (b : Point) : Prop :=
  ∀ x ∈ B, 0 ≤ x → proj x b ≤ p x + proj x (chain s ℓ id id x)

theorem onBase.first (hb : onBase B s p ℓ b) (h0 : 0 ∈ B)
    (c : Cap s ℓ id) : b.1 ≤ p 0 := by
  have he : chain s ℓ id id 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (not_lt.mpr (c.angle i hi).1)
  have hh := hb _ h0 le_rfl
  rw [he] at hh
  simpa [proj] using hh

theorem onBase.left (hb : onBase B s p ℓ
    (afterVertex s ℓ θ + frame θ (p θ) q))
    (hL : L ∈ B) (h0 : 0 ≤ L) (hl : L < θ) (hr : θ < R)
    (hg : ∀ z ∈ s, z < R → z ≤ L) (hmax : p L ≤ p 0) :
    leftSupport (p 0) (p θ) L θ q := by
  have hh := hb _ hL h0
  rw [proj_plus,same_vertex hl.le hr hg,before_support hg (hl.trans hr),frame_proj,
    show L-θ = -(θ-L) by ring,cos_neg,sin_neg] at hh
  unfold leftSupport
  linarith

theorem onBase.right (hb : onBase B s p ℓ
    (afterVertex s ℓ θ + frame θ (p θ) q))
    (hR : R ∈ B) (h0 : 0 ≤ L) (hl : L < θ) (hr : θ < R)
    (hg : ∀ z ∈ s, z < R → z ≤ L) (hmax : p R ≤ p 0) :
    rightSupport (p 0) (p θ) θ R q := by
  have hh := hb _ hR (by linarith)
  rw [proj_plus,same_vertex hl.le hr hg,frame_proj] at hh
  unfold rightSupport
  linarith

theorem native_x (c : Cap s ℓ id) (hθ : θ ≤ π) : (afterVertex s ℓ θ).1 ≤ 0 := by
  unfold afterVertex
  rw [Prod.fst_sum]
  apply Finset.sum_nonpos
  intro i hi
  split
  · next h =>
    have hs := sin_nonneg_of_nonneg_of_le_pi (c.angle i hi).1 (show id i ≤ π from h.trans hθ)
    simpa [frame] using neg_nonpos.mpr (mul_nonneg (c.length i hi) hs)
  · exact le_rfl

theorem offset_strict (hh : 0 < h) (hp : p θ ≤ p 0) (hθ : 0 < θ) (hπ : θ ≤ π) :
    U h (p θ)*cos θ < U h (p 0) := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ hθ
  rw [cos_zero] at hc
  exact lt_of_lt_of_le ((mul_lt_mul_of_pos_left hc (offset_pos hh _)).trans_eq (mul_one _))
    (offset_mono hh hp)

/-- A non-root native triangle in the near quadrant. The unmarked-edge
case starts from the two ordinary bottom endpoints and an enclosing gap
of upper normals. The two marked witnesses, projection bounds and
tilted separating line are all obtained inside the proof. -/
theorem bottom_clear (hh : 0 < h) (m : Choice B A p 0) (c : Cap s ℓ id)
    (hc : ∀ i ∈ s, σ ≤ i ∧ i ≤ 2*π+σ)
    (he : θ ∈ B) (hθ : 0 < θ) (hn : θ < π/2) (hs : σ ≤ θ)
    {a d : ℝ} (ha : a ∈ A) (hd : d ∈ A) (hw : d-a < π)
    (hl : a < θ) (hr : θ < d) (hg : ∀ z ∈ A, a < z → d ≤ z)
    (hsA : ∀ z ∈ s, z < d → z ∈ A)
    (hb₁ : onBase B s p ℓ (afterVertex s ℓ θ + frame θ (p θ) q₁))
    (hb₂ : onBase B s p ℓ (afterVertex s ℓ θ + frame θ (p θ) q₂)) :
    StrictlyClears (bottomTriangle (afterVertex s ℓ θ) h (p θ) θ q₁ q₂)
      (lid s ℓ id σ (U h (p 0))) := by
  rcases le_or_gt (p θ) (p 0) with hp | hp
  · refine ⟨0,by simp,?_⟩
    intro x hx z hz
    have hπ : θ ≤ π := by linarith [pi_pos]
    have ht := add_lt_add_of_le_of_lt (native_x c hπ) (offset_strict hh hp hθ hπ)
    have hu : p 0 < U h (p 0) := by
      unfold U
      exact lt_add_of_pos_left _ (Real.sqrt_pos.mpr (by positivity))
    have hz' := lid_forward c hc hz
    have h1 := (hb₁.first m.root.1 c).trans_lt (hu.trans_le hz')
    have h2 := (hb₂.first m.root.1 c).trans_lt (hu.trans_le hz')
    apply tri_lt hx
    · rw [zero_add] at ht
      simpa [proj,frame] using ht.trans_le hz'
    · simpa [proj] using h1
    · simpa [proj] using h2
  obtain ⟨L,R,hL,hR,h0,hx,hy,hW,hpL,hpR,hgap⟩ :=
    marks_in_frame m hθ ha hd hw hg he hl hr hp
  have hrd : R ≤ d := by
    by_contra! h
    linarith [hgap _ hd h]
  have hhg : ∀ z ∈ s, z < R → z ≤ L :=
    fun z hz hz' => hgap z (hsA z hz (hz'.trans_le hrd)) hz'
  have h1 := hb₁.left hL.1 h0 hx hy hhg hpL
  have h2 := hb₂.left hL.1 h0 hx hy hhg hpL
  have h3 := hb₁.right hR.1 h0 hx hy hhg hpR
  have r : Run (p 0) (p θ) L θ R := ⟨h0,hx,hy,hW,hn,q₁,h1,h3⟩
  have rc : RunCap s ℓ id θ R σ := ⟨c,hc,fun z hz hz' => (hhg z hz hz').trans hx.le⟩
  rw [same_vertex hx.le hy hhg]
  exact tilted_separator hh rc r hp hs h1 h2


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {f : Angles.Fan V} {j : ℝ}

/-- An initial part of a developed fan in the frame used for
the lid comparison. Angles on the cap up to the bottom root
are copied unchanged. Every subsequent upper edge through j
is an event of the fan. -/
structure Prefix (s : Finset ℝ) (γ : ℝ → ℝ) (θ σ j : ℝ) (f : Angles.Fan V) : Prop where
  root : f.x 0 = θ
  edge : j ∈ s ∧ θ < j ∧ j ≤ θ + π/2
  near : 0 ≤ θ ∧ θ < π/2
  cone : ∀ i ∈ s, σ ≤ i ∧ i ≤ 2*π+σ
  before : ∀ i ∈ s, i ≤ θ → γ i = i
  developed : ∀ i ∈ s, θ < i → i ≤ j →
    ∃ k : ℕ, 0 < k ∧ k ≤ f.n ∧ f.x k = i ∧ f.ψ k = γ i
  hinge : σ ≤ 2*θ ∨ σ = f.x 1 + f.ψ 1

theorem Prefix.angle_bounds (u : Prefix s γ θ σ j f) {i : ℝ}
    (hi : i ∈ s) (hl : θ < i) (hr : i ≤ j) :
    2*θ-i < γ i ∧ γ i < i ∧ σ ≤ i+γ i := by
  obtain ⟨k,h0,hk,hx,he⟩ := u.developed i hi hl hr
  obtain ⟨ha,hb⟩ := f.contraction h0 hk
  rw [f.root,u.root,hx,he] at ha hb
  refine ⟨by linarith,by linarith,?_⟩
  rcases u.hinge with hs | hs
  · linarith
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k from h0) with h | h
  · rw [hs,h,hx,he]
  · linarith [(f.contraction h hk).1]

theorem Prefix.spread (u : Prefix s γ θ σ j f) {i z : ℝ}
    (hi : i ∈ s) (hl : θ < i) (hr : i ≤ j)
    (hz : z ∈ s) (hl' : θ < z) (hr' : z ≤ j) :
    γ i - γ z < π/2 := by
  obtain ⟨k,_,hk,hx,he⟩ := u.developed i hi hl hr
  obtain ⟨m,_,hm,hy,hd⟩ := u.developed z hz hl' hr'
  have hj := u.edge.2.2
  rcases lt_trichotomy k m with h | h | h
  · linarith [(f.contraction h hm).1]
  · rw [h] at he
    linarith [pi_pos]
  · linarith [(f.contraction h hk).2]

theorem Prefix.toLidFan (u : Prefix s γ θ σ j f) :
    LidFan s id γ θ σ j := by
  refine ⟨u.near,u.edge,u.cone,u.before,?_,?_⟩
  · intro i hi hl hr
    obtain ⟨ha,hb,hc⟩ := u.angle_bounds hi hl hr
    exact ⟨ha,hb.le,hc⟩
  · intro i hi hl hr z hz hl' hr'
    exact (u.spread hi hl hr hz hl' hr').le

theorem proj_own (x u v : ℝ) : proj x (frame x u v) = u := by simp [frame_proj]

/-- The fan root is adjacent to an upper triangle. Subtract the
pivot from each initial upper endpoint in the local frame of the
edge. Its normal component is the positive altitude, and the
tangential component can be arbitrary. -/
theorem fan_clear (hh : 0 < h) (m : Choice B A p 0) (c : Cap s ℓ id)
    (u : Prefix s γ θ σ j f) (ht : θ ∈ B)
    {i : ℝ} (he : i ∈ A) (hn : i ∉ B) (hadj : neighbor B A θ i)
    (hb : b.1 ≤ p 0)
    (hrib : ∀ k ∈ s, θ < k → k ≤ j → ∃ q : ℝ,
      fanStart s ℓ id γ θ (U h (p θ)) k = b + frame (γ k) (√(h^2+p k^2)) q) :
    ∃ φ, 0 < cos φ ∧ ∀ z ∈ lid s ℓ id σ (U h (p 0)),
      proj (-φ) b < proj (-φ) z ∧ ∀ x ∈ fanTriangle s ℓ id γ θ (U h (p θ)) j b,
        proj (-φ) x ≤ proj (-φ) z := by
  have hmax := m.bottom θ (fan_root ht he hn hadj)
  apply fan_separator hh hmax c u.toLidFan
  constructor
  · exact hb.trans_lt (lt_add_of_pos_left _ (Real.sqrt_pos.mpr (by positivity)))
  · intro k hk hl hr
    obtain ⟨q,hq⟩ := hrib k hk hl hr
    simp only [id,hq,proj_plus,proj_own]
    exact lt_add_of_pos_right _ (Real.sqrt_pos.mpr (by positivity))

end Prismatoid.Assembly

end

/-! ## PrismatoidSectors -/

/-!
Angular sectors of the developed upper triangles. The common bottom
vertex is the origin. Angles are lifted to ℝ, including for a sector
that crosses the positive horizontal axis.
-/

noncomputable section

namespace Prismatoid.Sectors

open Real Set Petals

variable {x y l r L R t u v : ℝ} {a b c p : Point}

def tangent (x : ℝ) (a : Point) := proj (x+π/2) a

def Polar (x : ℝ) (a : Point) : Prop := ∃ u : ℝ, 0 < u ∧ a = frame x u 0

theorem proj_frame (x y u : ℝ) : proj x (frame y u 0) = u * cos (y-x) := by
  rw [frame_proj,← neg_sub y x,cos_neg]
  ring

theorem tangent_frame (x y u v : ℝ) :
    tangent x (frame y u v) = u*sin (y-x)+v*cos (y-x) := by
  rw [tangent,frame_proj,show x+π/2-y = π/2-(y-x) by ring,
    cos_pi_div_two_sub,sin_pi_div_two_sub]

theorem tangent_polar (x y u : ℝ) : tangent x (frame y u 0) = u * sin (y-x) := by
  rw [tangent_frame,zero_mul,add_zero]

theorem tangent_plus (x : ℝ) (a b : Point) :
    tangent x (a+b) = tangent x a + tangent x b := proj_plus _ _ _

theorem tangent_linear (x u v : ℝ) (a b : Point) :
    tangent x (u • a + v • b) = u*tangent x a + v*tangent x b :=
  proj_linear _ _ _ _ _

theorem tangent_smul (x u : ℝ) (a : Point) : tangent x (u • a) = u*tangent x a := by
  simpa using tangent_linear x u 0 a 0

theorem point_frame (x : ℝ) (a : Point) : frame x (proj x a) (tangent x a) = a := by
  unfold tangent proj frame
  rw [cos_add_pi_div_two,sin_add_pi_div_two]
  apply Prod.ext
  · simp only
    linarith only [congrArg (fun s => a.1*s) (sin_sq_add_cos_sq x)]
  · simp only
    linarith only [congrArg (fun s => a.2*s) (sin_sq_add_cos_sq x)]

theorem proj_rotate (x y : ℝ) (a : Point) :
    proj x a = proj y a * cos (x-y) + tangent y a * sin (x-y) := by
  exact (congrArg (proj x) (point_frame y a).symm).trans (frame_proj x y _ _)

theorem Polar.radial (ha : Polar x a) : 0 < proj x a ∧ tangent x a = 0 := by
  obtain ⟨u,hu,rfl⟩ := ha
  simp [proj_frame,tangent_polar,hu]

theorem Polar.ne_zero (ha : Polar x a) : a ≠ 0 := by
  intro he
  have hh := ha.radial.1
  simp [he,proj] at hh

theorem Polar.smul (ha : Polar x a) (ht : 0 < t) : Polar x (t • a) := by
  obtain ⟨u,hu,rfl⟩ := ha
  refine ⟨t*u,mul_pos ht hu,?_⟩
  ext <;> simp [frame,mul_assoc]

theorem Polar.positive (ha : Polar x a) (hl : y-π/2 < x) (hr : x < y+π/2) :
    0 < proj y a := by
  obtain ⟨u,hu,rfl⟩ := ha
  rw [proj_frame]
  exact mul_pos hu (cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)

theorem Polar.near (ha : Polar x a) (hl : y-3*π/2 < x) (hr : x < y+3*π/2)
    (hp : 0 < proj y a) : y-π/2 < x ∧ x < y+π/2 := by
  obtain ⟨u,hu,rfl⟩ := ha
  rw [proj_frame] at hp
  have pos := pos_of_mul_pos_right hp hu.le
  constructor
  · by_contra! h
    rw [← cos_neg (x-y)] at pos
    exact pos.not_ge (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
  · by_contra! h
    exact pos.not_ge (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))

theorem Polar.left (ha : Polar x a) (hl : y < x) (hr : x < y+π) :
    0 < tangent y a := by
  obtain ⟨u,hu,rfl⟩ := ha
  rw [tangent_polar]
  exact mul_pos hu (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem Polar.right (ha : Polar x a) (hl : y-π < x) (hr : x < y) :
    tangent y a < 0 := by
  obtain ⟨u,hu,rfl⟩ := ha
  rw [tangent_polar]
  exact mul_neg_of_pos_of_neg hu (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

theorem Polar.unique (ha : Polar x a) (hb : Polar y a)
    (hl : y-2*π < x) (hr : x < y+2*π) : x = y := by
  have avoid {u v : ℝ} (hu : Polar u a) (hv : Polar v a) (he : u < v) (hw : v < u+2*π) :
      False := by
    rcases le_or_gt (v-u) π with h | h
    · have h₁ := hv.near (y := u) (by linarith [pi_pos]) (by linarith [pi_pos]) hu.radial.1
      exact (hv.left he (by linarith [h₁.2,pi_pos])).ne' hu.radial.2
    obtain ⟨t,ht,eq⟩ := hv
    have hh := hu.radial.2
    rw [eq,tangent_polar,← sin_sub_two_pi] at hh
    exact (mul_neg_of_pos_of_neg ht
      (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))).ne hh
  exact le_antisymm (le_of_not_gt (fun h => avoid hb ha h hr))
    (le_of_not_gt (fun h => avoid ha hb h (by linarith)))

theorem coefficients (hp : p ∈ triangle 0 a b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ p = u • a + v • b := by
  rw [triangle,← convexJoin_singleton_segment,mem_convexJoin] at hp
  obtain ⟨_,rfl,_,⟨x,y,hx,hy,hxy,rfl⟩,r,t,hr,ht,hrt,rfl⟩ := hp
  refine ⟨t*x,t*y,mul_nonneg ht hx,mul_nonneg ht hy,?_,?_⟩
  · rw [← mul_add, hxy,mul_one]
    linarith
  · simp [smul_add,mul_smul]

theorem interpolate {u v : ℝ} (ha : Polar x a) (hb : Polar y b)
    (ho : x < y) (hw : y-x < π) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hn : u • a + v • b ≠ 0) :
    ∃ t ∈ Icc x y, Polar t (u • a + v • b) := by
  let m := (x+y)/2
  have hpm : 0 < proj m (u • a + v • b) := by
    have h1 := ha.positive (y := m) (by unfold m; linarith) (by unfold m; linarith)
    have h2 := hb.positive (y := m) (by unfold m; linarith) (by unfold m; linarith)
    rw [proj_linear]
    rcases hu.eq_or_lt with he | he
    · have h : 0 < v := hv.lt_of_ne fun e => hn (by simp [← he,← e])
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu h1.le) (mul_pos h h2)
    · exact add_pos_of_pos_of_nonneg (mul_pos he h1) (mul_nonneg hv h2.le)
  have hc : Continuous (fun t => -tangent t (u • a + v • b)) := by
    unfold tangent proj
    fun_prop
  have h₁ : -tangent x (u • a + v • b) ≤ 0 := by
    rw [tangent_linear,ha.radial.2,mul_zero,zero_add]
    exact neg_nonpos.mpr (mul_nonneg hv (hb.left ho (by linarith)).le)
  have h₂ : 0 ≤ -tangent y (u • a + v • b) := by
    rw [tangent_linear,hb.radial.2,mul_zero,add_zero]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hu (ha.right (by linarith) ho).le)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc ho.le hc.continuousOn
    (show 0 ∈ Icc (-tangent x (u • a + v • b)) (-tangent y (u • a + v • b)) from ⟨h₁,h₂⟩)
  have ht0 := neg_eq_zero.mp ht'
  refine ⟨t,ht,proj t (u • a + v • b),?_,?_⟩
  · rw [proj_rotate m t,ht0,zero_mul,add_zero] at hpm
    exact pos_of_mul_pos_left hpm (cos_pos_of_mem_Ioo
      ⟨by unfold m; linarith [ht.2],by unfold m; linarith [ht.1]⟩).le
  · rw [← ht0,point_frame]

/-- The two boundary angles of the gap are in the open semicircles
of their normals. A fan lies between them, strictly short of the far rib. -/
structure Sector (L R l r : ℝ) : Prop where
  gap : L < R
  short : R-L < π
  start : L-π/2 < l ∧ l < L+π/2
  stop : R-π/2 < r ∧ r < R+π/2
  order : l < r

theorem Sector.width (s : Sector L R l r) : r-l < 2*π := by
  linarith [s.start.1,s.stop.2,s.short]

theorem Sector.outside (s : Sector L R l r) (hp : Polar t p) (hl : l ≤ t) (hr : t ≤ r) :
    0 < proj L p ∨ 0 < proj R p := by
  rcases lt_or_ge t (L+π/2) with h | h
  · exact Or.inl (hp.positive (s.start.1.trans_le hl) h)
  · exact Or.inr (hp.positive (by linarith [s.short]) (hr.trans_lt s.stop.2))

theorem Sector.unique (s : Sector L R l r)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (h₁ : Polar x p) (h₂ : Polar y p) : x = y :=
  h₁.unique h₂ (by linarith [s.width,hx.1,hy.2]) (by linarith [s.width,hx.2,hy.1])

structure Wedge (x y : ℝ) (a b : Point) : Prop where
  left : Polar x a
  right : Polar y b
  less : x < y
  width : y-x < π

def rib (a : Point) : Set Point := {p | ∃ s ∈ Icc (0 : ℝ) 1, p = s • a}

theorem Wedge.polar (w : Wedge x y a b) (hp : p ∈ triangle 0 a b) (hn : p ≠ 0) :
    ∃ t ∈ Icc x y, Polar t p := by
  obtain ⟨u,v,hu,hv,_,rfl⟩ := coefficients hp
  exact interpolate w.left w.right w.less w.width hu hv hn

theorem Wedge.left_contact (w : Wedge x y a b) (hp : p ∈ triangle 0 a b)
    (hd : Polar x p) : p ∈ rib a := by
  obtain ⟨u,v,hu,hv,hw,rfl⟩ := coefficients hp
  have he := hd.radial.2
  rw [tangent_linear,w.left.radial.2,mul_zero,zero_add] at he
  have h0 := (mul_eq_zero.mp he).resolve_right
    (w.right.left w.less (by linarith [w.width])).ne'
  exact ⟨u,⟨hu,by linarith⟩,by rw [h0,zero_smul,add_zero]⟩

theorem Wedge.right_contact (w : Wedge x y a b) (hp : p ∈ triangle 0 a b)
    (hd : Polar y p) : p ∈ rib b := by
  obtain ⟨u,v,hu,hv,hw,rfl⟩ := coefficients hp
  have he := hd.radial.2
  rw [tangent_linear,w.right.radial.2,mul_zero,add_zero] at he
  have h0 := (mul_eq_zero.mp he).resolve_right
    (w.left.right (by linarith [w.width]) w.less).ne
  exact ⟨v,⟨hv,by linarith⟩,by rw [h0,zero_smul,zero_add]⟩

/-- Ordered triangles meet off the pivot only in equal endpoint
directions, and then only on the respective two rib segments. -/
theorem Wedge.contact {d : Point} (w : Wedge x y a b) (w' : Wedge u v c d)
    (ho : y ≤ u) (hw : v-x < 2*π)
    (hp : p ∈ triangle 0 a b) (hp' : p ∈ triangle 0 c d) (hn : p ≠ 0) :
    y = u ∧ p ∈ rib b ∧ p ∈ rib c := by
  obtain ⟨s,hs,h⟩ := w.polar hp hn
  obtain ⟨s',hs',h'⟩ := w'.polar hp' hn
  have e := h.unique h' (by linarith [hs.1,hs'.2]) (by linarith [hs.2,hs'.1,pi_pos])
  have ey : y = s := by linarith [hs.2,hs'.1]
  have eu : u = s' := by linarith [hs.2,hs'.1]
  exact ⟨by linarith,w.right_contact hp (ey.symm ▸ h),w'.left_contact hp' (eu.symm ▸ h')⟩

structure InSector (L R l r x y : ℝ) (a b : Point) : Prop where
  sector : Sector L R l r
  wedge : Wedge x y a b
  start : l ≤ x
  stop : y < r

theorem InSector.polar (f : InSector L R l r x y a b)
    (hp : p ∈ triangle 0 a b) (hn : p ≠ 0) :
    ∃ t ∈ Ico l r, Polar t p := by
  obtain ⟨t,ht,h⟩ := f.wedge.polar hp hn
  exact ⟨t,⟨f.start.trans ht.1, ht.2.trans_lt f.stop⟩,h⟩

theorem InSector.outside (f : InSector L R l r x y a b)
    (hp : p ∈ triangle 0 a b) (hn : p ≠ 0) : 0 < proj L p ∨ 0 < proj R p := by
  obtain ⟨t,ht,h⟩ := f.polar hp hn
  exact f.sector.outside h ht.1 ht.2.le

theorem InSector.far_rib (f : InSector L R l r x y a b)
    (hp : p ∈ triangle 0 a b) : ¬Polar r p := by
  intro h
  obtain ⟨t,ht,h'⟩ := f.polar hp h.ne_zero
  exact ht.2.ne (f.sector.unique ⟨ht.1,ht.2.le⟩ ⟨f.sector.order.le,le_rfl⟩ h' h)

theorem InSector.near_rib (f : InSector L R l r x y a b)
    (hp : p ∈ triangle 0 a b) (h : Polar l p) :
    l = x ∧ p ∈ rib a := by
  obtain ⟨t,ht,h'⟩ := f.wedge.polar hp h.ne_zero
  have e := f.sector.unique ⟨le_rfl,f.sector.order.le⟩
    ⟨f.start.trans ht.1, ht.2.trans f.stop.le⟩ h h'
  have he := le_antisymm f.start (ht.1.trans_eq e.symm)
  exact ⟨he,f.wedge.left_contact hp (he ▸ h)⟩


end Prismatoid.Sectors

end

/-! ## PrismatoidDevelopment -/

/-!
Angle and offset calculations for a prismatoid at an arbitrary positive
height. The support difference g is continuous. On a gap between events
it is the projection of a fixed difference of support vertices (a,b).
-/

noncomputable section

namespace Prismatoid.Development

open Real Set MeasureTheory

def H (h v : ℝ) : ℝ := √(h^2 + v^2)
def offset (h v : ℝ) : ℝ := H h v - v
def rate (h v : ℝ) : ℝ := v / H h v

variable {h : ℝ}

theorem H_sq (h v : ℝ) : H h v ^ 2 = h^2 + v^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg h) (sq_nonneg v))

theorem H_pos (hh : 0 < h) (v : ℝ) : 0 < H h v :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg v))

theorem H_bounds (hh : 0 < h) (v : ℝ) : -H h v < v ∧ v < H h v := by
  have hs : v ^ 2 < H h v ^ 2 := by linarith [H_sq h v, sq_pos_of_pos hh]
  have hp := H_pos hh v
  constructor <;> nlinarith

theorem offset_pos (hh : 0 < h) (v : ℝ) : 0 < offset h v :=
  sub_pos.mpr (H_bounds hh v).2

theorem rate_bounds (hh : 0 < h) (v : ℝ) : -1 < rate h v ∧ rate h v < 1 := by
  unfold rate
  rw [lt_div_iff₀ (H_pos hh v), div_lt_iff₀ (H_pos hh v), one_mul, neg_one_mul]
  exact H_bounds hh v

theorem H_deriv (hh : 0 < h) (v : ℝ) : HasDerivAt (H h) (rate h v) v := by
  have hp : 0 < h^2 + v^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg v)
  have hd := (((hasDerivAt_id' v).pow 2).const_add (h^2)).sqrt hp.ne'
  unfold rate H
  convert hd using 1
  simp only [Pi.pow_apply]
  ring

theorem rate_deriv (hh : 0 < h) (v : ℝ) :
    HasDerivAt (rate h) (h^2 / H h v ^ 3) v := by
  have hH := H_pos hh v
  have hd := (hasDerivAt_id' v).div (H_deriv hh v) hH.ne'
  unfold rate
  convert hd using 1
  unfold rate
  field_simp
  linarith [H_sq h v]

theorem rate_mono (hh : 0 < h) : StrictMono (rate h) :=
  strictMono_of_hasDerivAt_pos (rate_deriv hh)
    (fun v => div_pos (sq_pos_of_pos hh) (pow_pos (H_pos hh v) 3))

theorem rate_cont (hh : 0 < h) : Continuous (rate h) :=
  continuous_iff_continuousAt.mpr fun v => (rate_deriv hh v).continuousAt

theorem rate_odd (h v : ℝ) : rate h (-v) = -rate h v := by
  unfold rate H
  rw [neg_sq, neg_div]

theorem offset_anti (hh : 0 < h) : StrictAnti (offset h) :=
  strictAnti_of_hasDerivAt_neg (f' := fun v => rate h v - 1)
    (fun v => (H_deriv hh v).sub (hasDerivAt_id' v))
    (fun v => sub_neg.mpr (rate_bounds hh v).2)

/- Scalar contradiction in the ordered-arcs proof. Here d₁,d₂ are
the excesses at t and s in the two proposed maximizing directions. -/
theorem arc_obstruction (hh : 0 < h) {t s x y d₁ d₂ : ℝ}
    (ht : 0 < t) (hts : t < s)
    (h1 : d₁ = t * offset h x) (h2 : s * offset h y ≤ d₂)
    (hmax1 : d₂ + (s - t) * y ≤ d₁)
    (hmax2 : d₁ - (s - t) * x ≤ d₂) : False := by
  have hy : y ≤ x := by
    by_contra! hc
    linarith [mul_pos (sub_pos.mpr hts) (sub_pos.mpr hc)]
  have ho := mul_le_mul_of_nonneg_left ((offset_anti hh).antitone hy) ht.le
  have hp := mul_pos (sub_pos.mpr hts) (H_pos hh y)
  unfold offset at h1 h2 ho
  linarith

def gap (a b x : ℝ) : ℝ := a * cos x + b * sin x
def tang (a b x : ℝ) : ℝ := -a * sin x + b * cos x
def tilt (h a b x : ℝ) : ℝ := arctan (tang a b x / H h (gap a b x))
def bearing (h a b x : ℝ) : ℝ := x + tilt h a b x

theorem gap_deriv (a b x : ℝ) : HasDerivAt (gap a b) (tang a b x) x := by
  unfold gap tang
  convert ((hasDerivAt_cos x).const_mul a).add ((hasDerivAt_sin x).const_mul b) using 1
  ring

theorem tang_deriv (a b x : ℝ) : HasDerivAt (tang a b) (-gap a b x) x := by
  unfold gap tang
  convert ((hasDerivAt_sin x).const_mul (-a)).add ((hasDerivAt_cos x).const_mul b) using 1
  ring

private theorem tilt_algebra {g q H : ℝ} (hp : 0 < H) :
    1 / (1 + (q / H)^2) * ((-g * H - q * (g / H * q)) / H^2) = -(g / H) := by
  have hs : 0 < 1 + (q / H)^2 := by nlinarith [sq_nonneg (q / H)]
  have ht : 0 < H^2 + q^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg q)
  field_simp
  ring

theorem tilt_deriv (hh : 0 < h) (a b x : ℝ) :
    HasDerivAt (tilt h a b) (-rate h (gap a b x)) x := by
  have hp := H_pos hh (gap a b x)
  have hd := (H_deriv hh (gap a b x)).comp x (gap_deriv a b x)
  have hd' := ((tang_deriv a b x).div hd hp.ne').arctan
  unfold tilt rate
  convert hd' using 1
  · rfl
  · exact (tilt_algebra (g := gap a b x) (q := tang a b x) hp).symm

theorem bearing_deriv (hh : 0 < h) (a b x : ℝ) :
    HasDerivAt (bearing h a b) (1 - rate h (gap a b x)) x := by
  rw [sub_eq_add_neg]
  exact (hasDerivAt_id' x).add (tilt_deriv hh a b x)

theorem bearing_mono (hh : 0 < h) (a b : ℝ) : StrictMono (bearing h a b) :=
  strictMono_of_hasDerivAt_pos (bearing_deriv hh a b)
    (fun x => sub_pos.mpr (rate_bounds hh (gap a b x)).2)

theorem gap_cont (a b : ℝ) : Continuous (gap a b) :=
  continuous_iff_continuousAt.mpr fun x => (gap_deriv a b x).continuousAt

def turn (h : ℝ) (g : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, rate h (g t)

variable {g g' : ℝ → ℝ} {x y : ℝ}

theorem turn_reverse (h : ℝ) (g : ℝ → ℝ) (x y : ℝ) :
    turn h g y x = -turn h g x y := intervalIntegral.integral_symm x y

theorem turn_add (hh : 0 < h) (hg : Continuous g) (x y z : ℝ) :
    turn h g x y + turn h g y z = turn h g x z := by
  have hc : Continuous (fun t => rate h (g t)) := (rate_cont hh).comp hg
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable x y) (hc.intervalIntegrable y z)

theorem turn_contraction (hh : 0 < h) (hg : Continuous g) (hxy : x < y) :
    -(y - x) < turn h g x y ∧ turn h g x y < y - x := by
  have hc : Continuous (fun t => rate h (g t)) := (rate_cont hh).comp hg
  have lo : (∫ _t in x..y, (-1 : ℝ)) < turn h g x y :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hxy continuousOn_const hc.continuousOn (fun t _ => (rate_bounds hh (g t)).1.le)
      ⟨x, left_mem_Icc.mpr hxy.le, (rate_bounds hh (g x)).1⟩
  have hi : turn h g x y < (∫ _t in x..y, (1 : ℝ)) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hxy hc.continuousOn continuousOn_const (fun t _ => (rate_bounds hh (g t)).2.le)
      ⟨x, left_mem_Icc.mpr hxy.le, (rate_bounds hh (g x)).2⟩
  simpa [intervalIntegral.integral_const, smul_eq_mul] using And.intro lo hi

theorem turn_fixed_pair (hh : 0 < h) (a b x y : ℝ) :
    bearing h a b y - bearing h a b x = y - x - turn h (gap a b) x y := by
  have hc : Continuous (fun t => rate h (gap a b t)) :=
    (rate_cont hh).comp (gap_cont a b)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x) (b := y) (f := tilt h a b) (f' := fun t => -rate h (gap a b t))
    (fun t _ => tilt_deriv hh a b t) (hc.neg.intervalIntegrable x y)
  rw [intervalIntegral.integral_neg] at he
  unfold bearing turn
  linarith

theorem turn_compare (hh : 0 < h) (hg : Continuous g) (hg' : Continuous g')
    (hxy : x ≤ y) (hb : ∀ t ∈ Icc x y, g t ≤ g' t) :
    turn h g x y ≤ turn h g' x y := by
  have hc : Continuous (fun t => rate h (g t)) := (rate_cont hh).comp hg
  have hc' : Continuous (fun t => rate h (g' t)) := (rate_cont hh).comp hg'
  exact intervalIntegral.integral_mono_on hxy (hc.intervalIntegrable x y)
    (hc'.intervalIntegrable x y) (fun t ht => (rate_mono hh).monotone (hb t ht))

theorem turn_equality (hh : 0 < h) (hg : Continuous g) (hg' : Continuous g')
    (hxy : x < y) (hb : ∀ t ∈ Icc x y, g t ≤ g' t)
    (heq : turn h g x y = turn h g' x y) : ∀ t ∈ Icc x y, g t = g' t := by
  intro w hw
  by_contra hne
  have hc : Continuous (fun t => rate h (g t)) := (rate_cont hh).comp hg
  have hc' : Continuous (fun t => rate h (g' t)) := (rate_cont hh).comp hg'
  have hlt : turn h g x y < turn h g' x y :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hxy hc.continuousOn hc'.continuousOn
      (fun t ht => (rate_mono hh).monotone (hb t (Ioc_subset_Icc_self ht)))
      ⟨w, hw, rate_mono hh (lt_of_le_of_ne (hb w hw) hne)⟩
  exact hlt.ne heq

/- With x an exposing direction and y the actual root, the developed
rib angle agrees with a native one at an intermediate direction s.
The two equality statements control boundary contacts. -/
theorem fan_envelope (hh : 0 < h) (a b : ℝ) (hg : Continuous g)
    (active : g x = gap a b x) (hb : ∀ t ∈ uIcc x y, gap a b t ≤ g t) :
    ∃ s ∈ uIcc x y, bearing h a b s = bearing h a b x + (y - x - turn h g x y) ∧
      (s = x → y = x) ∧ (s = y → ∀ t ∈ uIcc x y, gap a b t = g t) := by
  have hc : Continuous (bearing h a b) := continuous_iff_continuousAt.mpr
    fun t => (bearing_deriv hh a b t).continuousAt
  have he := turn_fixed_pair hh a b x y
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · rw [uIcc_of_le hxy.le] at hb ⊢
    have h1 := (turn_contraction hh hg hxy).2
    have h2 := turn_compare hh (gap_cont a b) hg hxy.le hb
    obtain ⟨s, hs, eq⟩ := intermediate_value_Icc hxy.le hc.continuousOn
      (show bearing h a b x + (y - x - turn h g x y) ∈
        Icc (bearing h a b x) (bearing h a b y) from ⟨by linarith, by linarith⟩)
    refine ⟨s, hs, eq, ?_, ?_⟩
    · intro h
      rw [h] at eq
      linarith
    · intro hs'
      rw [hs'] at eq
      exact turn_equality hh (gap_cont a b) hg hxy hb (by linarith)
  · subst y
    exact ⟨x, by simp, by simp [turn], by simp, by simpa using active.symm⟩
  · rw [uIcc_of_ge hyx.le] at hb ⊢
    have h1 := (turn_contraction hh hg hyx).2
    have h2 := turn_compare hh (gap_cont a b) hg hyx.le hb
    have eg := turn_reverse h g y x
    have eb := turn_reverse h (gap a b) y x
    obtain ⟨s, hs, eq⟩ := intermediate_value_Icc hyx.le hc.continuousOn
      (show bearing h a b x + (y - x - turn h g x y) ∈
        Icc (bearing h a b y) (bearing h a b x) from ⟨by linarith, by linarith⟩)
    refine ⟨s, hs, eq, ?_, ?_⟩
    · intro h
      rw [h] at eq
      linarith
    · intro hs'
      rw [hs'] at eq
      exact turn_equality hh (gap_cont a b) hg hyx hb (by linarith)

/- Cartesian form of the fan envelope. The bottom pivot is the
origin and (a,b) is the horizontal difference of the two support points. -/
def ribLength (h a b : ℝ) := √(h^2+a^2+b^2)

def spoke (h a b θ : ℝ) :=
  (ribLength h a b * cos θ, ribLength h a b * sin θ)

def nativeTip (h a b θ : ℝ) :=
  (a + offset h (gap a b θ) * cos θ, b + offset h (gap a b θ) * sin θ)

theorem gap_tang_sq (a b x : ℝ) : gap a b x ^ 2 + tang a b x ^ 2 = a^2+b^2 := by
  unfold gap tang
  linarith only [congrArg (fun s => (a^2+b^2)*s) (sin_sq_add_cos_sq x)]

theorem rib_tilt (hh : 0 < h) (a b x : ℝ) :
    ribLength h a b * cos (tilt h a b x) = H h (gap a b x) ∧
    ribLength h a b * sin (tilt h a b x) = tang a b x := by
  let g := gap a b x
  let q := tang a b x
  have hH := H_pos hh g
  have hL : 0 ≤ ribLength h a b := Real.sqrt_nonneg _
  have hsq : ribLength h a b ^ 2 = h^2+a^2+b^2 :=
    Real.sq_sqrt (by positivity)
  have hs : 0 < 1 + (q/H h g)^2 := by positivity
  have he : ribLength h a b = H h g * √(1+(q/H h g)^2) := by
    have h2 : ribLength h a b ^ 2 = (H h g * √(1+(q/H h g)^2))^2 := by
      rw [mul_pow,Real.sq_sqrt hs.le,mul_add,mul_one,
        ← mul_pow,mul_div_cancel₀ _ hH.ne',hsq,H_sq]
      unfold g q
      linarith [gap_tang_sq a b x]
    have hpos := mul_pos hH (Real.sqrt_pos.mpr hs)
    nlinarith
  change ribLength h a b * cos (arctan (q / H h g)) = H h g ∧
    ribLength h a b * sin (arctan (q / H h g)) = q
  rw [he,cos_arctan,sin_arctan]
  have hp := Real.sqrt_pos.mpr hs
  constructor <;> field_simp

theorem rib_frame (hh : 0 < h) (a b x ψ : ℝ) :
    spoke h a b (ψ + tilt h a b x) =
    (H h (gap a b x)*cos ψ - tang a b x*sin ψ,
      H h (gap a b x)*sin ψ + tang a b x*cos ψ) := by
  obtain ⟨hc,hs⟩ := rib_tilt hh a b x
  unfold spoke
  rw [cos_add,sin_add,← hc,← hs]
  congr 1 <;> ring

theorem native_rib (hh : 0 < h) (a b x : ℝ) :
    spoke h a b (bearing h a b x) = nativeTip h a b x := by
  unfold bearing nativeTip offset
  rw [rib_frame hh]
  unfold tang gap
  apply Prod.ext
  · simp only
    linarith only [congrArg (fun s => a*s) (sin_sq_add_cos_sq x)]
  · simp only
    linarith only [congrArg (fun s => b*s) (sin_sq_add_cos_sq x)]

/-- Place a rib in the frame reached by developing from y to x.
Its endpoint is a native tip for the same support pair at some
intermediate angle. The equality statements govern contact at a ray. -/
theorem fan_tip (hh : 0 < h) (a b : ℝ) (hg : Continuous g)
    (active : g x = gap a b x) (hb : ∀ t ∈ uIcc x y, gap a b t ≤ g t) :
    ∃ s ∈ uIcc x y, spoke h a b (y + turn h g y x + tilt h a b x) = nativeTip h a b s ∧
      (s = x → y = x) ∧ (s = y → ∀ t ∈ uIcc x y, gap a b t = g t) := by
  obtain ⟨s,hs,he,hx,hy⟩ := fan_envelope hh a b hg active hb
  refine ⟨s,hs,?_,hx,hy⟩
  rw [← native_rib hh, he, turn_reverse h g x y]
  unfold bearing
  congr 1
  ring

theorem projection_in_frame (a b x y : ℝ) :
    gap a b y = gap a b x * cos (y-x) + tang a b x * sin (y-x) := by
  unfold gap tang
  rw [cos_sub, sin_sub]
  calc
    _ = (a * cos y + b * sin y) * (sin x ^ 2 + cos x ^ 2) := by
      rw [sin_sq_add_cos_sq, mul_one]
    _ = _ := by ring

/- The sign of a support difference in an event gap can be determined
from the two endpoint tests, with no evaluation of an integral. -/
theorem interpolate (a b : ℝ) {t : ℝ} (hxt : x ≤ t) (hty : t ≤ y)
    (hxy : x < y) (hwidth : y - x < π)
    (hleft : gap a b x < 0) (hright : gap a b y < 0) : gap a b t < 0 := by
  have hid : gap a b t * sin (y-x) =
      gap a b x * sin (y-t) + gap a b y * sin (t-x) := by
    unfold gap
    rw [sin_sub, sin_sub, sin_sub]
    ring
  rcases hty.eq_or_lt with e | e
  · exact e.symm ▸ hright
  have hl := sin_pos_of_pos_of_lt_pi (sub_pos.mpr e) (by linarith)
  have hr := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hxt) (by linarith)
  apply neg_of_mul_neg_left _ (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) hwidth).le
  rw [hid]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hleft hl)
    (mul_nonpos_of_nonpos_of_nonneg hright.le hr)

/- The first zero uses the incoming support pair, even at an event. -/
theorem positive_tangent (a b : ℝ) (hxy : x < y) (hwidth : y - x < π)
    (hneg : gap a b x < 0) (hz : gap a b y = 0) : 0 < tang a b y := by
  rw [projection_in_frame a b y x, hz, zero_mul, zero_add,
    ← neg_sub y x, sin_neg, mul_neg] at hneg
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) hwidth
  by_contra! hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hn hp.le]

theorem tangent_gap (a b : ℝ) (hz : gap a b x = 0) (hq : 0 < tang a b x)
    (hxy : x < y) (hwidth : y - x < π) : 0 < gap a b y := by
  rw [projection_in_frame a b x y, hz, zero_mul, zero_add]
  exact mul_pos hq (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) hwidth)

theorem turn_negative (hh : 0 < h) (hg : Continuous g) (hxy : x < y)
    (hn : ∀ t ∈ Icc x y, g t ≤ 0) (hs : g x < 0) :
    turn h g x y < 0 := by
  have hc : Continuous (fun t => rate h (g t)) := (rate_cont hh).comp hg
  have hz : rate h 0 = 0 := by simp [rate]
  have hlt : turn h g x y < (∫ _t in x..y, (0 : ℝ)) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hxy hc.continuousOn continuousOn_const
      (fun t ht => ((rate_mono hh).monotone (hn t (Ioc_subset_Icc_self ht))).trans hz.le)
      ⟨x, left_mem_Icc.mpr hxy.le, (rate_mono hh hs).trans_eq hz⟩
  simpa using hlt

private theorem symmetric_gap (a b y t : ℝ) :
    gap a b t + gap a b (y-t) = 2 * gap a b (y/2) * cos (t-y/2) := by
  unfold gap
  rw [show a * cos t + b * sin t + (a * cos (y - t) + b * sin (y - t)) =
      a * (cos t + cos (y - t)) + b * (sin t + sin (y - t)) by ring,
    cos_add_cos, sin_add_sin, show (t + (y-t))/2 = y/2 by ring,
    show (t - (y-t))/2 = t-y/2 by ring]
  ring

/- On a mixed adjacent pair, the record comparison gives the sign
of the net turn even when the gap changes sign inside the interval. -/
theorem adjacent_turn (hh : 0 < h) (a b : ℝ) (hy : 0 < y) (hπ : y < π)
    (hends : gap a b 0 + gap a b y ≤ 0) : turn h (gap a b) 0 y ≤ 0 := by
  have mid : gap a b (y/2) ≤ 0 := by
    have he := symmetric_gap a b y 0
    rw [sub_zero, zero_sub, cos_neg] at he
    have hp : 0 < cos (y/2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    by_contra! h
    linarith [mul_pos h hp]
  let F := fun t => rate h (gap a b t)
  have hc : Continuous F := (rate_cont hh).comp (gap_cont a b)
  have hr : Continuous (fun t => F (y-t)) := hc.comp (continuous_const.sub continuous_id)
  have hle : (∫ t in (0 : ℝ)..y, F (y-t)) ≤ ∫ t in (0 : ℝ)..y, -F t := by
    apply intervalIntegral.integral_mono_on hy.le (hr.intervalIntegrable 0 y)
      (hc.neg.intervalIntegrable 0 y)
    intro t ht
    have hcos : 0 ≤ cos (t-y/2) := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [ht.1]) (by linarith [ht.2])
    unfold F
    rw [Pi.neg_apply, ← rate_odd]
    apply (rate_mono hh).monotone
    linarith [symmetric_gap a b y t, mul_nonpos_of_nonpos_of_nonneg mid hcos]
  rw [intervalIntegral.integral_comp_sub_left F y, sub_self, sub_zero,
    intervalIntegral.integral_neg] at hle
  change (∫ t in (0 : ℝ)..y, F t) ≤ 0
  linarith

end Prismatoid.Development

end

/-! ## PrismatoidRays -/

/-!
The outward rays at the two ends of a bottom normal gap. Coordinates
are relative to the common pivot. L is the root in the travel frame.
The opposite-ray proof applies to all gaps shorter than π. It uses the
two exposed vertices of the original lid and the fan envelope.
-/

noncomputable section

namespace Prismatoid.Rays

open Real Set Petals Sectors

variable {x y l r L R t u v α s h : ℝ} {a b c p e z : Point}

/-- The open extension past a native tip e. -/
def Beyond (L : ℝ) (e p : Point) : Prop := ∃ t : ℝ, 0 < t ∧ p = e + frame L t 0

theorem Beyond.projections (h : Beyond L e p) :
    proj L e < proj L p ∧ tangent L p = tangent L e := by
  obtain ⟨t,ht,rfl⟩ := h
  simp [proj_plus,tangent_plus,proj_frame,tangent_polar,ht]

/-- At the initial ray a positive tangential coordinate already suffices.
Every point beyond the tip lies strictly before the attached rib. -/
theorem initial_angle (f : InSector L R l r x y a b)
    (he : Polar l e) (hq : 0 < tangent L e)
    (hp : p ∈ triangle 0 a b) : ¬Beyond L e p := by
  intro h
  have hL := f.sector.start
  have h₁ : L < l := by
    rcases lt_trichotomy l L with h' | h' | h'
    · linarith [he.right (by linarith [hL.1,pi_pos]) h']
    · rw [h'] at he
      linarith [he.radial.2]
    · exact h'
  have h₂ := (he.positive hL.1 hL.2).trans h.projections.1
  have hn : p ≠ 0 := by
    intro g
    simp [g,proj] at h₂
  obtain ⟨t,ht,hp'⟩ := f.polar hp hn
  have h₃ := hp'.near (y := L) (by linarith [ht.1,pi_pos])
    (by linarith [ht.2,f.sector.stop.2,f.sector.short]) h₂
  have h₄ : 0 ≤ tangent l p := by
    rcases ht.1.eq_or_lt with h' | h'
    · rw [h',hp'.radial.2]
    · exact (hp'.left h' (by linarith [h₃.2,pi_pos])).le
  obtain ⟨u,hu,rfl⟩ := h
  rw [tangent_plus,he.radial.2,zero_add,tangent_polar] at h₄
  exact h₄.not_gt (mul_neg_of_pos_of_neg hu (sin_neg_of_neg_of_neg_pi_lt
    (by linarith) (by linarith [hL.2,pi_pos])))

/-- At the far ray with nonpositive tangential coordinate the direction
is at or beyond the terminal rib, even for the tip itself. -/
theorem terminal_angle (f : InSector L R l r x y a b)
    (he : Polar r e) (hq : tangent R e ≤ 0)
    (hp : p ∈ triangle 0 a b) (hu : 0 ≤ u) : p ≠ e + frame R u 0 := by
  intro h
  have hR := f.sector.stop
  have h₁ : r ≤ R := by
    by_contra! h'
    exact hq.not_gt (he.left h' (by linarith [hR.2,pi_pos]))
  have h₂ : 0 < proj R p := by
    rw [h,proj_plus,proj_frame,sub_self,cos_zero,mul_one]
    exact add_pos_of_pos_of_nonneg (he.positive hR.1 hR.2) hu
  have hn : p ≠ 0 := by
    intro g
    simp [g,proj] at h₂
  obtain ⟨t,ht,hp'⟩ := f.polar hp hn
  have h₃ := hp'.near (y := R)
    (by linarith [ht.1,f.sector.start.1,f.sector.short]) (by linarith [ht.2,pi_pos]) h₂
  have h₄ := hp'.right (by linarith [h₃.1,pi_pos]) ht.2
  rw [h,tangent_plus,he.radial.2,zero_add,tangent_polar] at h₄
  exact h₄.not_ge (mul_nonneg hu (sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith [hR.1,pi_pos])))

/-- The upper vertex c maximizes at α and z maximizes at R.
This reciprocal support comparison gives the tangential order
up to one quarter-turn back, without summing edge lengths. -/
theorem support_order (hw : R-π/2 ≤ α) (ha : α < R)
    (hc : proj α z ≤ proj α c) (hz : proj R c ≤ proj R z) :
    tangent R c ≤ tangent R z := by
  rw [proj_rotate α R z,proj_rotate α R c] at hc
  have hcos := cos_nonneg_of_neg_pi_div_two_le_of_le
    (show -(π/2) ≤ α-R by linarith) (by linarith [pi_pos])
  have hsin := sin_neg_of_neg_of_neg_pi_lt
    (show α-R < 0 by linarith) (by linarith [pi_pos])
  exact le_of_mul_le_mul_right
    (by linarith only [hc,mul_le_mul_of_nonneg_right hz hcos] :
      tangent R c * -sin (α-R) ≤ tangent R z * -sin (α-R)) (neg_pos.mpr hsin)

/-- The developed endpoint a comes from a vertex c exposed at α.
If the upper edge at R is included, z is its outgoing endpoint.
For an excluded edge at R, one can always use α < R. -/
def Endpoint (L R : ℝ) (z a : Point) : Prop :=
  ∃ (c : Point) (α s u : ℝ),
    L ≤ s ∧ s ≤ α ∧ α ≤ R ∧ s < R ∧ 0 < u ∧ a = c + frame s u 0 ∧
    0 < proj s a ∧ proj α z ≤ proj α c ∧ proj R c ≤ proj R z ∧
    (α = R → tangent R c ≤ tangent R z)

theorem from_native (hh : 0 < h) (hs : L ≤ s) (ha : s ≤ α) (hb : α ≤ R) (hr : s < R)
    (he : a = Development.nativeTip h c.1 c.2 s)
    (hc : proj α z ≤ proj α c) (hz : proj R c ≤ proj R z)
    (ht : α = R → tangent R c ≤ tangent R z) : Endpoint L R z a := by
  let g := Development.gap c.1 c.2 s
  have h₁ : a = c + frame s (Development.offset h g) 0 := by
    rw [he]
    ext <;> simp [Development.nativeTip,frame,g]
  refine ⟨c,α,s,Development.offset h g,hs,ha,hb,hr,Development.offset_pos hh g,h₁,?_,hc,hz,ht⟩
  have h₂ : proj s c = g := by unfold proj g Development.gap; ring
  rw [h₁,proj_plus,proj_frame,sub_self,cos_zero,mul_one,h₂,Development.offset]
  linarith [Development.H_pos hh g]

/-- A developed endpoint pointing beyond R would have a strictly
smaller tangential coordinate than the bounding ray. -/
theorem Endpoint.strict (h : Endpoint L R z a) (hw : R-L < π)
    (ha : Polar x a) (hl : R < x) (hr : x < R+π/2) :
    tangent R a < tangent R z := by
  obtain ⟨c,α,s,u,hs,he,hb,hs',hu,eq,hp,hc,hz,ht⟩ := h
  have h₁ := ha.near (y := s) (by linarith [pi_pos]) (by linarith) hp
  have h₂ : tangent R c ≤ tangent R z := by
    rcases hb.eq_or_lt with h' | h'
    · exact ht h'
    · exact support_order (by linarith [h₁.2]) h' hc hz
  rw [eq,tangent_plus,tangent_polar]
  exact lt_of_lt_of_le (add_lt_of_neg_right _
    (mul_neg_of_pos_of_neg hu (sin_neg_of_neg_of_neg_pi_lt
      (by linarith) (by linarith)))) h₂

theorem Endpoint.below (h : Endpoint L R z a) (hw : R-L < π)
    (ha : Polar x a) (hl : R-π < x) (hr : x < R+π/2) (hq : 0 < tangent R z) :
    tangent R a < tangent R z := by
  rcases lt_trichotomy x R with h' | h' | h'
  · exact (ha.right hl h').trans hq
  · rw [← h',ha.radial.2]
    exact h' ▸ hq
  · exact h.strict hw ha h' hr

/-- Both developed endpoints have the envelope representation. The
terminal ray keeps the tangential coordinate of its original support z.
Any contact would put the contact's angle past R, hence both endpoints
past R-π. Both would then be strictly below the ray. -/
theorem terminal_positive (f : InSector L R l r x y a b)
    (he : Polar r e) (hz : tangent R e = tangent R z)
    (ha : Endpoint L R z a) (hb : Endpoint L R z b)
    (hq : 0 < tangent R e) (hp : p ∈ triangle 0 a b) (hu : 0 ≤ u) :
    p ≠ e + frame R u 0 := by
  intro h
  have hR := f.sector.stop
  have h₂ : 0 < proj R p := by
    rw [h,proj_plus,proj_frame,sub_self,cos_zero,mul_one]
    exact add_pos_of_pos_of_nonneg (he.positive hR.1 hR.2) hu
  have hn : p ≠ 0 := by
    intro g
    simp [g,proj] at h₂
  have ht : tangent R p = tangent R z := by
    rw [h,tangent_plus,tangent_polar,sub_self,sin_zero,mul_zero,add_zero,hz]
  rw [hz] at hq
  obtain ⟨t,ht',hp'⟩ := f.wedge.polar hp hn
  have h₃ := hp'.near (y := R)
    (by linarith [ht'.1,f.start,f.sector.start.1,f.sector.short])
    (by linarith [ht'.2,f.stop,hR.2,pi_pos]) h₂
  have h₄ : R < t := by
    rcases lt_trichotomy t R with g | g | g
    · linarith [hp'.right (by linarith [h₃.1,pi_pos]) g]
    · rw [g] at hp'
      linarith [hp'.radial.2]
    · exact g
  have h₅ := ha.below f.sector.short f.wedge.left
    (by linarith [ht'.2,f.wedge.width]) (by linarith [ht'.1,ht'.2,hR.2,f.stop]) hq
  have h₆ := hb.below f.sector.short f.wedge.right
    (by linarith [ht'.2,pi_pos]) (f.stop.trans hR.2) hq
  exact ht.not_lt (tri_lt (d := R+π/2) hp (by simpa [proj,tangent] using hq) h₅ h₆)

theorem terminal (f : InSector L R l r x y a b)
    (he : Polar r e) (hz : tangent R e = tangent R z)
    (ha : Endpoint L R z a) (hb : Endpoint L R z b)
    (hp : p ∈ triangle 0 a b) (hu : 0 ≤ u) :
    p ≠ e + frame R u 0 := by
  rcases le_or_gt (tangent R e) 0 with hq | hq
  · exact terminal_angle f he hq hp hu
  · exact terminal_positive f he hz ha hb hq hp hu

/-- Strict advance of the chain from the root in the tangent direction.
An unchanged endpoint is allowed at the start. -/
def Advances (L : ℝ) (e a : Point) : Prop :=
  a = e ∨ tangent L e < tangent L a

theorem initial_progress (h₁ : 0 < proj L e) (hq : tangent L e ≤ 0)
    (ha : Advances L e a) (hb : Advances L e b)
    (hp : p ∈ triangle 0 a b) : ¬Beyond L e p := by
  intro h
  obtain ⟨u,v,hu,hv,hw,rfl⟩ := coefficients hp
  obtain ⟨h₂,h₃⟩ := h.projections
  rw [tangent_linear] at h₃
  have h₄ (w : ℝ) (hw : 0 ≤ w) (c : Point) (hc : Advances L e c) :
      w*tangent L e ≤ w*tangent L c := by
    rcases hc with rfl | h'
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left h'.le hw
  have h₅ := mul_le_mul_of_nonpos_right hw hq
  rw [add_mul,one_mul] at h₅
  have h₆ (w : ℝ) (hw : 0 ≤ w) (c : Point) (hc : Advances L e c)
      (ht : w*tangent L c ≤ w*tangent L e) : w*proj L c = w*proj L e := by
    rcases hc with rfl | h'
    · rfl
    · rcases hw.eq_or_lt with g | g
      · simp [← g]
      · exact (ht.not_gt (mul_lt_mul_of_pos_left h' g)).elim
  have ha' := h₆ u hu a ha (by linarith only [h₃,h₅,h₄ v hv b hb])
  have hb' := h₆ v hv b hb (by linarith only [h₃,h₅,h₄ u hu a ha])
  rw [proj_linear,ha',hb',← add_mul] at h₂
  exact h₂.not_ge (mul_le_of_le_one_left h₁.le hw)

theorem initial (f : InSector L R l r x y a b) (he : Polar l e)
    (h₁ : (Advances L e a ∧ Advances L e b) ∨
      (proj L a ≤ proj L e ∧ proj L b ≤ proj L e))
    (hp : p ∈ triangle 0 a b) : ¬Beyond L e p := by
  have h' := he.positive f.sector.start.1 f.sector.start.2
  rcases h₁ with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rcases le_or_gt (tangent L e) 0 with hq | hq
    · exact initial_progress h' hq ha hb hp
    · exact initial_angle f he hq hp
  · intro h
    exact h.projections.1.not_ge
      (tri_le hp (by simpa [proj] using h'.le) ha hb)


end Prismatoid.Rays

end

/-! ## PrismatoidArcTest -/

/-!
A local test for the arcs swept out in a normal gap. The pivot is
zero. A continuous function of an upper support pair (x,a) and a
test point p detects when p is on the rib or its extending ray.
The test needs no global hypothesis about the order of the arcs.
-/

noncomputable section

namespace Prismatoid.ArcTest

open Set Real Petals Sectors Rays

variable {A B : Set Point} {x y L R t h q : ℝ} {a b p : Point}

def Supports (A : Set Point) (x : ℝ) (a : Point) : Prop :=
  a ∈ A ∧ ∀ b ∈ A, proj x b ≤ proj x a

def graph (A : Set Point) (L R : ℝ) : Set (ℝ × Point) :=
  {z | z.1 ∈ Icc L R ∧ Supports A z.1 z.2}

theorem compact_graph (hc : IsCompact A) (L R : ℝ) : IsCompact (graph A L R) := by
  let F (b : Point) : Set (ℝ × Point) := {p | proj p.1 b ≤ proj p.1 p.2}
  have hf (b) : IsClosed (F b) := by
    apply isClosed_le <;> unfold proj <;> fun_prop
  have heq : graph A L R = (Icc L R ×ˢ A) ∩ ⋂ b ∈ A, F b := by
    ext z
    simp [graph,Supports,F,and_assoc]
  rw [heq]
  exact (isCompact_Icc.prod hc).inter_right (isClosed_biInter fun b _ => hf b)

theorem support_exists (hc : IsCompact A) (hn : A.Nonempty) (x : ℝ) :
    ∃ a, Supports A x a := by
  have h : Continuous (proj x) := by unfold proj; fun_prop
  obtain ⟨a,ha,he⟩ := hc.exists_isMaxOn hn h.continuousOn
  exact ⟨a,ha,fun b hb => he hb⟩

theorem support_convex (hc : Convex ℝ A) (x : ℝ) :
    Convex ℝ {a | Supports A x a} := by
  intro a ha b hb u v hu hv huv
  refine ⟨hc ha.1 hb.1 hu hv huv,?_⟩
  intro c hc
  rw [proj_linear]
  have h₁ := mul_le_mul_of_nonneg_left (ha.2 c hc) hu
  have h₂ := mul_le_mul_of_nonneg_left (hb.2 c hc) hv
  linarith only [h₁,h₂,congrArg (fun t => t*proj x c) huv]

/-- A compact set with interval projection and convex vertical
sections is connected. Vertical sections may be entire edges. -/
theorem connected_graph (hc : IsCompact A) (hn : A.Nonempty) (hv : Convex ℝ A)
    (L R : ℝ) : IsPreconnected (graph A L R) := by
  apply isPreconnected_closed_iff.mpr
  intro U V hu hv' hcov hU hV
  let G := graph A L R
  have hG : IsCompact G := compact_graph hc L R
  have hproj : Icc L R ⊆ Prod.fst '' (G ∩ U) ∪ Prod.fst '' (G ∩ V) := by
    intro t ht
    obtain ⟨a,ha⟩ := support_exists hc hn t
    have hg : (t,a) ∈ G := ⟨ht,ha⟩
    rcases hcov hg with h | h
    · exact Or.inl ⟨(t,a),⟨hg,h⟩,rfl⟩
    · exact Or.inr ⟨(t,a),⟨hg,h⟩,rfl⟩
  have side (S : Set (ℝ × Point)) (he : (G ∩ S).Nonempty) :
      (Icc L R ∩ Prod.fst '' (G ∩ S)).Nonempty := by
    obtain ⟨z,hz⟩ := he
    exact ⟨z.1,hz.1.1,z,hz,rfl⟩
  obtain ⟨t,ht,⟨⟨x,a⟩,⟨ha,ha'⟩,e⟩,⟨⟨y,b⟩,⟨hb,hb'⟩,e'⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _
      ((hG.inter_right hu).image continuous_fst).isClosed
      ((hG.inter_right hv').image continuous_fst).isClosed hproj (side _ hU) (side _ hV)
  change x = t at e
  change y = t at e'
  subst x
  subst y
  let f : Point → ℝ × Point := fun p => (t,p)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  obtain ⟨z,hz,hu',hv''⟩ :=
    isPreconnected_closed_iff.mp (support_convex hv t).isPreconnected (f ⁻¹' U) (f ⁻¹' V)
      (hu.preimage hf) (hv'.preimage hf) (fun p hp => hcov (show (t,p) ∈ G from ⟨ht,hp⟩))
      ⟨a,ha.2,ha'⟩ ⟨b,hb.2,hb'⟩
  exact ⟨(t,z),⟨ht,hz⟩,hu',hv''⟩

def tip (h x : ℝ) (a : Point) := a + frame x (Development.offset h (proj x a)) 0

def onArc (h x : ℝ) (a p : Point) : Prop :=
  (∃ t ∈ Ioc (0 : ℝ) 1, p = t • tip h x a) ∨ Beyond x (tip h x a) p

def test (h : ℝ) (p : Point) (x : ℝ) (a : Point) :=
  x + arctan (tangent x a / max (Development.H h (proj x a)) (proj x p))

theorem test_continuous (hh : 0 < h) :
    Continuous (fun z : Point × ℝ × Point => test h z.1 z.2.1 z.2.2) := by
  unfold test
  have hpos (z : Point × ℝ × Point) :
      max (Development.H h (proj z.2.1 z.2.2)) (proj z.2.1 z.1) ≠ 0 :=
    (lt_of_lt_of_le (Development.H_pos hh _) (le_max_left _ _)).ne'
  refine continuous_snd.fst.add (continuous_arctan.comp (Continuous.div ?_ ?_ hpos))
  · unfold tangent proj
    fun_prop
  · unfold Development.H proj
    fun_prop

theorem initial_test (hh : 0 < h) (x : ℝ) (a : Point) :
    test h 0 x a = Development.bearing h a.1 a.2 x := by
  have hz : proj x 0 = 0 := by simp [proj]
  have h₁ : proj x a = Development.gap a.1 a.2 x := by unfold proj Development.gap; ring
  have h₂ : tangent x a = Development.tang a.1 a.2 x := by
    unfold tangent proj Development.tang
    rw [cos_add_pi_div_two,sin_add_pi_div_two]
    ring
  rw [test,hz,max_eq_left (Development.H_pos hh _).le,h₁,h₂]
  rfl

theorem tip_eq (h x : ℝ) (a : Point) :
    tip h x a = Development.nativeTip h a.1 a.2 x := by
  have he : proj x a = Development.gap a.1 a.2 x := by unfold proj Development.gap; ring
  rw [tip,he]
  ext <;> simp [Development.nativeTip,frame]

theorem initial_polar (hh : 0 < h) (x : ℝ) (a : Point) :
    Polar (test h 0 x a) (tip h x a) := by
  rw [initial_test hh,tip_eq,← Development.native_rib hh]
  refine ⟨Development.ribLength h a.1 a.2,?_,?_⟩
  · unfold Development.ribLength
    positivity
  · simp [Development.spoke,frame]

theorem tip_normal (h x : ℝ) (a : Point) :
    proj x (tip h x a) = Development.H h (proj x a) := by
  rw [tip,proj_plus,proj_frame,sub_self,cos_zero,mul_one,Development.offset]
  ring

theorem tip_tangent (h x : ℝ) (a : Point) : tangent x (tip h x a) = tangent x a := by
  rw [tip,tangent_plus,tangent_polar,sub_self,sin_zero,mul_zero,add_zero]

theorem test_range (h : ℝ) (p : Point) (x : ℝ) (a : Point) :
    x-π/2 < test h p x a ∧ test h p x a < x+π/2 := by
  unfold test
  constructor
  · rw [sub_eq_add_neg]
    exact add_lt_add_right (neg_pi_div_two_lt_arctan _) _
  · exact add_lt_add_right (arctan_lt_pi_div_two _) _

theorem point_equal (hx : proj x a = proj x b) (hy : tangent x a = tangent x b) :
    a = b := by
  calc
    a = frame x (proj x a) (tangent x a) := (point_frame x a).symm
    _ = b := by rw [hx,hy,point_frame]

theorem proj_smul (x t : ℝ) (a : Point) : proj x (t • a) = t*proj x a := by
  simpa using proj_linear x t 0 a 0

/-- At zero the angular test is the native rib angle. At a point in
the exterior equality to its polar angle certifies membership in the
rib or the ray, according to the point's normal coordinate. -/
theorem hit (hh : 0 < h) (hp : Polar (test h p x a) p) : onArc h x a p := by
  obtain ⟨hl,hr⟩ := test_range h p x a
  have hp' := hp.positive hl hr
  have he : tangent x p = proj x p * (tangent x a /
      max (Development.H h (proj x a)) (proj x p)) := by
    have ht : tan (test h p x a - x) =
        tangent x a / max (Development.H h (proj x a)) (proj x p) := by
      rw [test,add_sub_cancel_left,tan_arctan]
    rw [← ht,tan_eq_sin_div_cos]
    have hc : cos (test h p x a - x) ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩).ne'
    obtain ⟨v,_,hv⟩ := hp
    have hx : proj x p = v * cos (test h p x a - x) :=
      (congrArg (proj x) hv).trans (proj_frame x _ v)
    have hy : tangent x p = v * sin (test h p x a - x) :=
      (congrArg (tangent x) hv).trans (tangent_polar x _ v)
    rw [hx,hy]
    field_simp
  have hH := Development.H_pos hh (proj x a)
  rcases le_or_gt (proj x p) (Development.H h (proj x a)) with hle | hgt
  · rw [max_eq_left hle] at he
    refine Or.inl ⟨proj x p / Development.H h (proj x a),
      ⟨div_pos hp' hH, (div_le_one hH).mpr hle⟩,point_equal (x := x) ?_ ?_⟩
    · rw [proj_smul,tip_normal,div_mul_cancel₀ _ hH.ne']
    · rw [tangent_smul,tip_tangent,he]
      ring
  rw [max_eq_right hgt.le, mul_div_cancel₀ _ hp'.ne'] at he
  refine Or.inr ⟨proj x p-Development.H h (proj x a),
    sub_pos.mpr hgt,point_equal (x := x) ?_ ?_⟩
  · rw [proj_plus,tip_normal,proj_frame,sub_self,cos_zero,mul_one]
    ring
  · rw [tangent_plus,tip_tangent,tangent_polar,sub_self,sin_zero,mul_zero,add_zero,he]

theorem test_mono (h : ℝ) (p : Point)
    (ha : Supports A x a) (hb : Supports A x b) (ht : tangent x a ≤ tangent x b) :
    test h p x a ≤ test h p x b := by
  have he := le_antisymm (hb.2 _ ha.1) (ha.2 _ hb.1)
  unfold test
  rw [he]
  exact add_le_add_right (arctan_mono (div_le_div_of_nonneg_right ht
    ((Real.sqrt_nonneg _).trans (le_max_left _ _)))) _

/-- A radial segment that misses an arc keeps the same side of
the angular test that it started on. -/
theorem radial (hh : 0 < h) (hp : Polar y p)
    (hs : ∀ t ∈ Ioc (0 : ℝ) 1, ¬onArc h x a (t • p)) :
    (test h 0 x a < y → test h p x a < y) ∧
    (y < test h 0 x a → y < test h p x a) := by
  let f (t : ℝ) := test h (t • p) x a
  have hc : Continuous f :=
    (test_continuous hh).comp (show Continuous (fun t : ℝ => (t • p,x,a)) by fun_prop)
  have hne (t) (ht : t ∈ Ioc (0 : ℝ) 1) (he : f t = y) : False :=
    hs t ht (hit hh (show Polar (f t) (t • p) from he.symm ▸ hp.smul ht.1))
  have h₀ : f 0 = test h 0 x a := by simp [f]
  have h₁ : f 1 = test h p x a := by simp [f]
  rw [← h₀,← h₁]
  constructor
  · intro h'
    by_contra! h''
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show y ∈ Icc (f 0) (f 1) from ⟨h'.le,h''⟩)
    exact hne t ⟨ht.1.lt_of_ne (by rintro rfl; exact h'.ne he),ht.2⟩ he
  · intro h'
    by_contra! h''
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
      (show y ∈ Icc (f 1) (f 0) from ⟨h'',h'.le⟩)
    exact hne t ⟨ht.1.lt_of_ne (by rintro rfl; exact h'.ne' he),ht.2⟩ he


def Outgoing (A : Set Point) (x : ℝ) (a : Point) : Prop :=
  Supports A x a ∧ ∀ z, Supports A x z → tangent x z ≤ tangent x a

def Incoming (A : Set Point) (x : ℝ) (a : Point) : Prop :=
  Supports A x a ∧ ∀ z, Supports A x z → tangent x a ≤ tangent x z

/-- If a comparison cut is exactly at an upper edge, the normal
of that edge may occur only on the side that takes the edge.
The strict inequality at R rules out its incoming endpoint as
the chosen right endpoint in that case. -/
def Assigned (A : Set Point) (h L R : ℝ) (b p : Point) : Prop :=
  ∃ x ∈ Ioc L R, ∃ z, Supports A x z ∧ onArc h x z p ∧
    (x = R → tangent R z < tangent R b)

theorem Assigned.open_end (w : Assigned A h L R b p) (hb : Incoming A R b) :
    ∃ x ∈ Ioo L R, ∃ z, Supports A x z ∧ onArc h x z p := by
  obtain ⟨x,hx,z,hz,hz',ht⟩ := w
  refine ⟨x,⟨hx.1,hx.2.lt_of_ne ?_⟩,z,hz,hz'⟩
  intro e
  subst x
  exact (ht rfl).not_ge (hb.2 z hz)

theorem cross (hh : 0 < h) (hc : IsCompact A) (hv : Convex ℝ A)
    (ho : L < R) (ha : Outgoing A L a) (hb : Supports A R b) (hp : Polar y p)
    (hl : test h p L a < y) (hr : y < test h p R b) : Assigned A h L R b p := by
  let F : ℝ × Point → ℝ := fun z => test h p z.1 z.2
  have hf : Continuous F := (test_continuous hh).comp (continuous_const.prodMk continuous_id)
  have h₁ : (L,a) ∈ graph A L R := ⟨⟨le_rfl,ho.le⟩,ha.1⟩
  have h₂ : (R,b) ∈ graph A L R := ⟨⟨ho.le,le_rfl⟩,hb⟩
  obtain ⟨⟨x,z⟩,⟨hx,hz⟩,he⟩ :=
    (connected_graph hc ⟨b,hb.1⟩ hv L R).intermediate_value h₁ h₂ hf.continuousOn
      (show y ∈ Icc (F (L,a)) (F (R,b)) from ⟨hl.le,hr.le⟩)
  change test h p x z = y at he
  change x ∈ Icc L R at hx
  change Supports A x z at hz
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2⟩,z,hz,hit hh (he.symm ▸ hp),?_⟩
  · intro e
    subst x
    exact (test_mono h p hz ha.1 (ha.2 z hz)).not_gt (hl.trans_eq he.symm)
  · intro e
    subst x
    by_contra! h'
    exact (test_mono h p hb hz h').not_gt (he.trans_lt hr)

theorem locate (hh : 0 < h) (hc : IsCompact A) (hv : Convex ℝ A)
    (ho : L < R) (ha : Outgoing A L a) (hb : Supports A R b) (hp : Polar y p)
    (hl : test h 0 L a < y) (hr : y < test h 0 R b)
    (hs : ∀ t ∈ Ioc (0 : ℝ) 1, ¬onArc h L a (t • p))
    (ht : ∀ t ∈ Ioc (0 : ℝ) 1, ¬onArc h R b (t • p)) :
    Assigned A h L R b p :=
  cross hh hc hv ho ha hb hp ((radial hh hp hs).1 hl) ((radial hh hp ht).2 hr)

theorem radial_mem {c d : Point} (hp : p ∈ triangle 0 c d) (ht : t ∈ Ioc (0 : ℝ) 1) :
    t • p ∈ triangle 0 c d := by
  have h0 : (0 : Point) ∈ triangle 0 c d := subset_convexHull ℝ _ (by simp)
  have hm := convex_convexHull ℝ _ hp h0 ht.1.le (sub_nonneg.mpr ht.2)
    (show t+(1-t) = 1 by ring)
  simpa [triangle] using hm

/-- A single developed triangle. At a point other than the pivot
the contact must be on the attached rib, or its normal is in the
assigned gap. Only ray avoidance on the segment to the point is
needed, so the same lemma covers the upper part of a wide hinge. -/
theorem contained {u v : ℝ} {c d : Point}
    (hh : 0 < h) (hc : IsCompact A) (hv : Convex ℝ A)
    (ha : Outgoing A L a) (hb : Supports A R b)
    (f : InSector L R (test h 0 L a) (test h 0 R b) u v c d)
    (h₁ : Endpoint L R b c) (h₂ : Endpoint L R b d)
    (hp : p ∈ triangle 0 c d) (hne : p ≠ 0)
    (hi : ∀ t ∈ Ioc (0 : ℝ) 1, ¬Beyond L (tip h L a) (t • p)) :
    (u = test h 0 L a ∧ p ∈ rib c) ∨ Assigned A h L R b p := by
  obtain ⟨y,hy,hp'⟩ := f.polar hp hne
  rcases hy.1.eq_or_lt with e | e
  · left
    have he := f.near_rib hp (e.symm ▸ hp')
    exact ⟨he.1.symm,he.2⟩
  right
  apply locate hh hc hv f.sector.gap ha hb hp' e hy.2
  · intro t ht
    rintro (⟨s,hs,he⟩ | g)
    · have hr : Polar (test h 0 L a) (t • p) :=
        he.symm ▸ (initial_polar hh L a).smul hs.1
      exact e.ne (f.sector.unique ⟨le_rfl,f.sector.order.le⟩ ⟨hy.1,hy.2.le⟩ hr (hp'.smul ht.1))
    · exact hi t ht g
  · intro t ht
    have hpt := radial_mem hp ht
    rintro (⟨s,hs,he⟩ | ⟨s,hs,he⟩)
    · exact f.far_rib hpt (he.symm ▸ (initial_polar hh R b).smul hs.1)
    · exact terminal f (initial_polar hh R b) (tip_tangent h R b) h₁ h₂ hpt hs.le he

theorem fan_triangle {u v : ℝ} {c d : Point}
    (hh : 0 < h) (hc : IsCompact A) (hv : Convex ℝ A)
    (ha : Outgoing A L a) (hb : Supports A R b)
    (f : InSector L R (test h 0 L a) (test h 0 R b) u v c d)
    (h₁ : Endpoint L R b c) (h₂ : Endpoint L R b d)
    (hg : (Advances L (tip h L a) c ∧ Advances L (tip h L a) d) ∨
      (proj L c ≤ proj L (tip h L a) ∧ proj L d ≤ proj L (tip h L a)))
    (hp : p ∈ triangle 0 c d) (hne : p ≠ 0) :
    (u = test h 0 L a ∧ p ∈ rib c) ∨ Assigned A h L R b p :=
  contained hh hc hv ha hb f h₁ h₂ hp hne
    (fun _ ht => initial f (initial_polar hh L a) hg (radial_mem hp ht))


end Prismatoid.ArcTest

end

/-! ## PrismatoidArcSeparation -/

/-!
Disjointness of the arcs by two planar projection inequalities.
This avoids using any global partition of the exterior. It also
applies when a direction supports parallel edges on both caps.
-/

noncomputable section

namespace Prismatoid.ArcTest

open Real Set Petals Sectors Development

variable {A B : Set Point} {x y t s d e h : ℝ} {a b p a' b' : Point}

def normal (x : ℝ) := frame x 1 0

theorem normal_polar (x : ℝ) : Polar x (normal x) := ⟨1,zero_lt_one,rfl⟩

theorem normal_unique (he : normal x = normal y)
    (hl : y-2*π < x) (hr : x < y+2*π) : x = y :=
  (normal_polar x).unique (he.symm ▸ normal_polar y) hl hr

theorem normal_cos (he : cos (y-x) = 1) : normal x = normal y := by
  have h₁ : sin (y-x) = 0 := by
    have ht := sin_sq_add_cos_sq (y-x)
    rw [he] at ht
    nlinarith
  apply point_equal (x := x)
  · simp [normal,proj_frame,he]
  · simp [normal,tangent_polar,h₁]

def difference (x : ℝ) (b a : Point) := proj x a - proj x b

/-- Coordinates of a point on the native arc for a support pair. -/
structure Location (B A : Set Point) (h x : ℝ) (b a p : Point) (t d : ℝ) : Prop where
  base : Supports B x b
  lid : Supports A x a
  pos : 0 < t
  le : t ≤ 1
  place : p = (1-t) • b + t • a + frame x d 0
  amount : t * offset h (difference x b a) ≤ d
  exact : t < 1 → d = t * offset h (difference x b a)

def located (B A : Set Point) (h x : ℝ) (p : Point) : Prop :=
  ∃ b a t d, Location B A h x b a p t d

theorem Location.distance (hh : 0 < h) (w : Location B A h x b a p t d) : 0 < d :=
  lt_of_lt_of_le (mul_pos w.pos (Development.offset_pos hh _)) w.amount

theorem Location.projection (w : Location B A h x b a p t d) :
    proj x p = proj x b + t * difference x b a + d := by
  rw [w.place,proj_plus,proj_linear,proj_frame,sub_self,cos_zero,difference]
  ring

theorem Location.outside (hh : 0 < h) (w : Location B A h x b a p t d) :
    p ∉ B := by
  intro hp
  have hp' := w.base.2 p hp
  rw [w.projection] at hp'
  have hd := w.amount
  unfold offset at hd
  linarith only [hp',hd,mul_pos w.pos (H_pos hh (difference x b a))]

theorem Location.compare (w : Location B A h x b a p t d)
    (w' : Location B A h y b' a' p s e) :
    d - (s-t)*difference x b a ≤ e*cos (y-x) := by
  have hz := w.projection
  rw [w'.place,proj_plus,proj_linear,proj_frame] at hz
  unfold difference at hz ⊢
  linarith only [hz, mul_le_mul_of_nonneg_left (w.base.2 _ w'.base.1) (sub_nonneg.mpr w'.le),
    mul_le_mul_of_nonneg_left (w.lid.2 _ w'.lid.1) w'.pos.le]

theorem Location.compare_le (hh : 0 < h) (w : Location B A h x b a p t d)
    (w' : Location B A h y b' a' p s e) :
    d - (s-t)*difference x b a ≤ e :=
  (w.compare w').trans (mul_le_of_le_one_right (w'.distance hh).le (cos_le_one _))

theorem Location.no_earlier (hh : 0 < h) (w : Location B A h x b a p t d)
    (w' : Location B A h y b' a' p s e) : s ≤ t := by
  by_contra! ht
  exact arc_obstruction hh w.pos ht (w.exact (ht.trans_le w'.le)) w'.amount
    (by linarith only [w'.compare_le hh w]) (w.compare_le hh w')

/-- Equality of the normal is enough for separation of distinct
events. The height and the excess distance are unique as well. -/
theorem Location.unique (hh : 0 < h) (w : Location B A h x b a p t d)
    (w' : Location B A h y b' a' p s e) :
    t = s ∧ d = e ∧ normal x = normal y := by
  have ht := le_antisymm (w'.no_earlier hh w) (w.no_earlier hh w')
  subst s
  have hd := w.compare_le hh w'
  have he := w'.compare_le hh w
  simp only [sub_self,zero_mul,sub_zero] at hd he
  have eq := le_antisymm hd he
  subst e
  have hx := w.compare w'
  simp only [sub_self,zero_mul,sub_zero] at hx
  refine ⟨rfl,rfl,normal_cos (le_antisymm (cos_le_one _) ?_)⟩
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (w.distance hh)

theorem located.outside (hh : 0 < h) (w : located B A h x p) : p ∉ B := by
  obtain ⟨b,a,t,d,h'⟩ := w
  exact h'.outside hh

theorem located.unique (hh : 0 < h) (w : located B A h x p) (w' : located B A h y p) :
    normal x = normal y := by
  obtain ⟨_,_,_,_,h₁⟩ := w
  obtain ⟨_,_,_,_,h₂⟩ := w'
  exact (h₁.unique hh h₂).2.2

theorem onArc.located (hb : Supports B x 0) (ha : Supports A x a)
    (w : onArc h x a p) : located B A h x p := by
  have h₀ : difference x 0 a = proj x a := by simp [difference,proj]
  rcases w with ⟨t,ht,rfl⟩ | ⟨u,hu,rfl⟩
  · refine ⟨0,a,t,t * offset h (proj x a),hb,ha,ht.1,ht.2,?_,by rw [h₀],fun _ => by rw [h₀]⟩
    rw [smul_zero,zero_add,tip,smul_add]
    ext <;> simp [frame,mul_assoc]
  · refine ⟨0,a,1,offset h (proj x a)+u,hb,ha,zero_lt_one,le_rfl,?_,?_,fun e => (lt_irrefl 1 e).elim⟩
    · ext <;> simp [tip,frame] <;> ring
    · rw [h₀,one_mul]
      exact le_add_of_nonneg_right hu.le

theorem Assigned.tag {L R : ℝ}
    (hs : ∀ x ∈ Icc L R, Supports B x 0)
    (w : Assigned A h L R b p) : ∃ x ∈ Ioc L R, located B A h x p := by
  obtain ⟨x,hx,a,ha,w,_⟩ := w
  exact ⟨x,hx,w.located (hs x ⟨hx.1.le,hx.2⟩) ha⟩

theorem Assigned.tag_open {L R : ℝ}
    (hs : ∀ x ∈ Icc L R, Supports B x 0)
    (w : Assigned A h L R b p) (hb : Incoming A R b) :
    ∃ x ∈ Ioo L R, located B A h x p := by
  obtain ⟨x,hx,a,ha,w⟩ := w.open_end hb
  exact ⟨x,hx,w.located (hs x ⟨hx.1.le,hx.2.le⟩) ha⟩

end Prismatoid.ArcTest

end

/-! ## PrismatoidFanMotion -/

/-!
An explicit development for a fan. The support set A is the upper
footprint in coordinates relative to the bottom pivot. Turning by
the integral gives the same placed rib at two consecutive events.
No hypothesis on the developed angles or positions is needed.
-/

noncomputable section

namespace Prismatoid.FanMotion

open Set Real Petals Sectors ArcTest Development

variable {A : Set Point} {h L R x y z t : ℝ} {a b : Point}

def support (A : Set Point) (x : ℝ) := sSup (proj x '' A)
def angleAt (h : ℝ) (A : Set Point) (L x : ℝ) := L + turn h (support A) L x
def dir (h : ℝ) (A : Set Point) (L x : ℝ) (a : Point) :=
  angleAt h A L x + tilt h a.1 a.2 x
def place (h : ℝ) (A : Set Point) (L x : ℝ) (a : Point) :=
  spoke h a.1 a.2 (dir h A L x a)

theorem support_continuous (hA : IsCompact A) : Continuous (support A) := by
  apply hA.continuous_sSup (f := proj)
  change Continuous (fun z : ℝ × Point => proj z.1 z.2)
  unfold proj
  fun_prop

theorem support_eq (ha : Supports A x a) : support A x = proj x a := by
  have e : IsGreatest (proj x '' A) (proj x a) :=
    ⟨mem_image_of_mem _ ha.1,fun _ ⟨b,hb,eq⟩ => eq ▸ ha.2 _ hb⟩
  exact e.isLUB.csSup_eq ⟨_,e.1⟩

theorem support_ge (hA : IsCompact A) (ha : a ∈ A) (x : ℝ) : proj x a ≤ support A x := by
  obtain ⟨b,hb⟩ := support_exists hA ⟨a,ha⟩ x
  rw [support_eq hb]
  exact hb.2 a ha

theorem proj_gap (x : ℝ) (a : Point) : proj x a = gap a.1 a.2 x := by
  unfold gap proj
  ring

theorem tang_eq (x : ℝ) (a : Point) : tangent x a = tang a.1 a.2 x := by
  unfold tangent proj tang
  rw [cos_add_pi_div_two,sin_add_pi_div_two]
  ring

theorem projection_interpolation (x y z : ℝ) (a : Point) :
    proj z a * sin (y-x) = proj x a * sin (y-z) + proj y a * sin (z-x) := by
  unfold proj
  simp only [sin_sub]
  ring

theorem exposed_between (hx : Supports A x a) (hy : Supports A y a)
    (hl : x < y) (hw : y-x < π) (hz : z ∈ Icc x y) : Supports A z a := by
  refine ⟨hx.1,?_⟩
  intro b hb
  apply le_of_mul_le_mul_right _ (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) hw)
  rw [projection_interpolation x y z a,projection_interpolation x y z b]
  exact add_le_add (mul_le_mul_of_nonneg_right (hx.2 _ hb)
    (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hz.2) (by linarith [hz.1])))
    (mul_le_mul_of_nonneg_right (hy.2 _ hb)
    (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hz.1) (by linarith [hz.2])))

theorem start_angle (h : ℝ) (A : Set Point) (L : ℝ) : angleAt h A L L = L := by
  simp [angleAt,turn]

theorem angle_diff (hh : 0 < h) (hc : IsCompact A) (L x y : ℝ) :
    angleAt h A L y - angleAt h A L x = turn h (support A) x y := by
  unfold angleAt
  linarith only [turn_add hh (support_continuous hc) L x y]

theorem contraction (hh : 0 < h) (hc : IsCompact A) (L : ℝ) (ho : x < y) :
    -(y-x) < angleAt h A L y - angleAt h A L x ∧
      angleAt h A L y - angleAt h A L x < y-x := by
  rw [angle_diff hh hc]
  exact turn_contraction hh (support_continuous hc) ho

theorem angle_root_bounds (hh : 0 < h) (hc : IsCompact A) (ho : L < x) :
    2*L-x < angleAt h A L x ∧ angleAt h A L x < x := by
  obtain ⟨h₁,h₂⟩ := contraction hh hc L ho
  rw [start_angle] at h₁ h₂
  constructor <;> linarith

/-- The same upward rib described at the ends of an event gap. -/
theorem fixed_dir (hh : 0 < h) (hc : IsCompact A) (L : ℝ)
    (hx : Supports A x a) (hy : Supports A y a)
    (ho : x < y) (hw : y-x < π) :
    dir h A L x a = dir h A L y a := by
  have he (z) (hz : z ∈ Icc x y) : support A z = gap a.1 a.2 z :=
    (support_eq (exposed_between hx hy ho hw hz)).trans (proj_gap _ _)
  have h₁ := turn_compare hh (support_continuous hc) (gap_cont a.1 a.2)
    ho.le (fun z hz => (he _ hz).le)
  have h₂ := turn_compare hh (gap_cont a.1 a.2) (support_continuous hc)
    ho.le (fun z hz => (he _ hz).ge)
  have h₃ := turn_fixed_pair hh a.1 a.2 x y
  unfold bearing at h₃
  unfold dir
  linarith only [h₁,h₂,h₃,angle_diff hh hc L x y]

theorem fixed_place (hh : 0 < h) (hc : IsCompact A) (L : ℝ)
    (hx : Supports A x a) (hy : Supports A y a)
    (ho : x < y) (hw : y-x < π) :
    place h A L x a = place h A L y a := by
  unfold place
  rw [fixed_dir hh hc L hx hy ho hw]

theorem start_dir (hh : 0 < h) (A : Set Point) (L : ℝ) (a : Point) :
    dir h A L L a = test h 0 L a := by
  rw [dir,start_angle,initial_test hh]
  rfl

theorem start_place (hh : 0 < h) (A : Set Point) (L : ℝ) (a : Point) :
    place h A L L a = tip h L a := by
  rw [place,start_dir hh,initial_test hh,Development.native_rib hh,tip_eq]

theorem place_polar (hh : 0 < h) (A : Set Point) (L x : ℝ) (a : Point) :
    Polar (dir h A L x a) (place h A L x a) := by
  refine ⟨ribLength h a.1 a.2,?_,?_⟩
  · unfold ribLength
    positivity
  · simp [place,spoke,frame]

theorem place_frame (hh : 0 < h) (A : Set Point) (L x : ℝ) (a : Point) :
    place h A L x a = frame (angleAt h A L x) (H h (proj x a)) (tangent x a) := by
  rw [place,dir,rib_frame hh,proj_gap,tang_eq]
  rfl

theorem proj_edge (x t : ℝ) (a : Point) :
    proj x (a + frame x 0 t) = proj x a := by simp [proj_plus,frame_proj]

theorem tang_edge (x t : ℝ) (a : Point) :
    tangent x (a + frame x 0 t) = tangent x a+t := by simp [tangent_plus,tangent_frame]

/-- The entire upper edge at x is carried through the correct angle. -/
theorem edge (hh : 0 < h) (A : Set Point) (L : ℝ) (he : b = a + frame x 0 t) :
    place h A L x b = place h A L x a + frame (angleAt h A L x) 0 t := by
  rw [he,place_frame hh,place_frame hh,proj_edge,tang_edge]
  ext <;> simp [frame] <;> ring

theorem jump (hh : 0 < h) (A : Set Point) (L : ℝ) (he : b = a + frame x 0 t)
    (ht : 0 < t) :
    dir h A L x a < dir h A L x b ∧ dir h A L x b - dir h A L x a < π := by
  have h₁ : tilt h a.1 a.2 x < tilt h b.1 b.2 x := by
    unfold tilt
    simp only [← proj_gap x a,← proj_gap x b,← tang_eq x a,← tang_eq x b]
    rw [he,tang_edge,proj_edge]
    exact arctan_strictMono (div_lt_div_of_pos_right (by linarith) (H_pos hh _))
  unfold dir
  refine ⟨by linarith,?_⟩
  have h₂ : -(π/2) < tilt h a.1 a.2 x := neg_pi_div_two_lt_arctan _
  have h₃ : tilt h b.1 b.2 x < π/2 := arctan_lt_pi_div_two _
  linarith

theorem wedge (hh : 0 < h) (A : Set Point) (L : ℝ) (he : b = a + frame x 0 t)
    (ht : 0 < t) :
    Wedge (dir h A L x a) (dir h A L x b) (place h A L x a) (place h A L x b) :=
  ⟨place_polar hh _ _ _ _,place_polar hh _ _ _ _,(jump hh A L he ht).1,(jump hh A L he ht).2⟩

theorem below_native (hh : 0 < h) (hc : IsCompact A) (ha : L < x) (a : Point) :
    dir h A L x a < test h 0 x a := by
  rw [dir,initial_test hh,bearing]
  exact add_lt_add_left (angle_root_bounds hh hc ha).2 _

/-- Cartesian envelope, with the comparison parameter strictly
before the exposing angle unless the latter is the root itself. -/
theorem envelope (hh : 0 < h) (hc : IsCompact A) (ha : Supports A x a) (hl : L ≤ x) :
    ∃ t ∈ Icc L x, place h A L x a = tip h t a ∧ (t = x → L = x) := by
  have he := (support_eq ha).trans (proj_gap x a)
  obtain ⟨s,hs,heq,hf,_⟩ :=
    fan_tip hh a.1 a.2 (support_continuous hc) he
      (y := L) (fun t _ => by rw [← proj_gap t a]; exact support_ge hc ha.1 _)
  rw [uIcc_of_ge hl] at hs
  exact ⟨s,hs,heq.trans (tip_eq _ _ _).symm,hf⟩

theorem endpoint (hh : 0 < h) (hc : IsCompact A) (ha : Supports A x a)
    (hb : Supports A R b) (hl : L ≤ x) (hr : x ≤ R) (hw : L < R)
    (hend : x = R → tangent R a ≤ tangent R b) :
    Rays.Endpoint L R b (place h A L x a) := by
  obtain ⟨t,ht,he,hq⟩ := envelope hh hc ha hl
  have hs : t < R := by
    rcases hr.eq_or_lt with ho | ho
    · subst R
      exact ht.2.lt_of_ne fun g => hw.ne (hq g)
    · exact ht.2.trans_lt ho
  exact Rays.from_native hh ht.1 ht.2 hr hs (he.trans (tip_eq _ _ _))
    (ha.2 _ hb.1) (hb.2 _ ha.1) hend

theorem endpoint_of_outgoing (hh : 0 < h) (hc : IsCompact A) (ha : Supports A x a)
    (hb : Outgoing A R b) (hl : L ≤ x) (hr : x ≤ R) (hw : L < R) :
    Rays.Endpoint L R b (place h A L x a) :=
  endpoint hh hc ha hb.1 hl hr hw (fun g => hb.2 a (g ▸ ha))

/-- For a fan on the far side, an offset entirely in the opposite
semicircle cannot increase projection along the reference normal. -/
theorem far (hh : 0 < h) (hc : IsCompact A) (ha : Supports A x a)
    (hl : L ≤ x) {d : ℝ} (h₁ : d+π/2 ≤ L) (h₂ : x ≤ d+3*π/2) :
    proj d (place h A L x a) ≤ proj d a := by
  obtain ⟨s,hs,he,_⟩ := envelope hh hc ha hl
  rw [he,tip,proj_plus,proj_frame]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (Development.offset_pos hh _).le
    (cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1]) (by linarith [hs.2])))

/-- The map onto each triangle preserves the metric on the two ribs
and its upper side. The height of each upward rib is h. -/
def sq (p : Point) := p.1^2+p.2^2

theorem sq_frame (x u v : ℝ) : sq (frame x u v) = u^2 + v^2 := by
  unfold sq frame
  simp only
  linarith only [congrArg (fun t => (u^2+v^2)*t) (sin_sq_add_cos_sq x)]

theorem sq_place (hh : 0 < h) (A : Set Point) (L x : ℝ) (a : Point) :
    sq (place h A L x a) = sq a + h^2 := by
  rw [place_frame hh,sq_frame,Development.H_sq,proj_gap,tang_eq]
  unfold sq
  linarith only [gap_tang_sq a.1 a.2 x]

theorem sq_edge (hh : 0 < h) (A : Set Point) (L : ℝ) (he : b = a + frame x 0 t) :
    sq (place h A L x b - place h A L x a) = sq (b-a) := by
  rw [edge hh A L he,add_sub_cancel_left,he,add_sub_cancel_left,sq_frame,sq_frame]

theorem edge_altitude (hh : 0 < h) (A : Set Point) (L x : ℝ) (a : Point) :
    proj (angleAt h A L x) (place h A L x a) = H h (proj x a) := by
  rw [place_frame hh,Assembly.proj_own]

theorem first_turn (hh : 0 < h) (hc : IsCompact A)
    (hx : Supports A 0 a) (hy : Supports A y a)
    (ho : 0 < y) (hw : y < π) :
    tilt h a.1 a.2 0 = angleAt h A 0 y + tilt h a.1 a.2 y := by
  have he := fixed_dir hh hc 0 hx hy ho (by linarith)
  simpa [dir,start_angle] using he


end Prismatoid.FanMotion

end

/-! ## PrismatoidPolygon -/

/-!
Input data for one polygon in a cyclic angular chart. The normal
angles are in (0,2π], with a possible edge at the seam listed last.
The vertex immediately after the seam is the origin. The body and
both incident vertices at every direction are constructed from the
edge vectors. Their support properties follow from the cyclic sum.
-/

noncomputable section

namespace Prismatoid.Polygon

open Set Real Petals Sectors ArcTest FanMotion Assembly

variable {s : Finset ℝ} {ℓ γ : ℝ → ℝ} {x y r : ℝ} {a b : Point}

structure Cycle (s : Finset ℝ) (ℓ : ℝ → ℝ) : Prop where
  cap : Cap s ℓ id
  strict : ∀ i ∈ s, 0 < i ∧ 0 < ℓ i

def before (s : Finset ℝ) (ℓ : ℝ → ℝ) := chain s ℓ id id
def body (s : Finset ℝ) (ℓ : ℝ → ℝ) := convexHull ℝ (range (before s ℓ))

theorem compact (s : Finset ℝ) (ℓ : ℝ → ℝ) : IsCompact (body s ℓ) := by
  apply Set.Finite.isCompact_convexHull
  let g (t : Finset ℝ) := ∑ i ∈ t, frame i 0 (ℓ i)
  apply ((Finset.finite_toSet s.powerset).image g).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨s.filter (· < x),Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
  simp [g,Finset.sum_filter,before,chain]

theorem convex (s : Finset ℝ) (ℓ : ℝ → ℝ) : Convex ℝ (body s ℓ) :=
  convex_convexHull _ _

theorem before_mem (s : Finset ℝ) (ℓ : ℝ → ℝ) (x : ℝ) :
    before s ℓ x ∈ body s ℓ :=
  subset_convexHull ℝ _ (mem_range_self x)

theorem Cycle.start (c : Cycle s ℓ) : afterVertex s ℓ 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact ite_eq_right (not_le.mpr (c.strict i hi).1)

theorem Cycle.finish (c : Cycle s ℓ) : afterVertex s ℓ (2*π) = 0 := by
  have he : afterVertex s ℓ (2*π) = ∑ i ∈ s, frame i 0 (ℓ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_left (c.cap.angle _ hi).2
  rw [he]
  have h₁ : ∑ i ∈ s, ℓ i * sin i = 0 := c.cap.closedX
  have h₂ : ∑ i ∈ s, ℓ i * cos i = 0 := c.cap.closedY
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,frame,Finset.sum_neg_distrib,h₁,h₂]

theorem chain_step (γ : ℝ → ℝ) (hx : x ∈ s) :
    (∑ i ∈ s, if i ≤ x then frame (γ i) 0 (ℓ i) else 0) =
      chain s ℓ id γ x + frame (γ x) 0 (ℓ x) := by
  have e : frame (γ x) 0 (ℓ x) =
      ∑ i ∈ s, if i = x then frame (γ i) 0 (ℓ i) else 0 := by simp [hx]
  rw [e,chain,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i x with h | h | h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']

theorem step (hx : x ∈ s) :
    afterVertex s ℓ x = before s ℓ x + frame x 0 (ℓ x) := chain_step id hx

theorem no_step (hx : x ∉ s) : afterVertex s ℓ x = before s ℓ x := by
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≠ x := fun e => hx (e ▸ hi)
  simp [le_iff_lt_or_eq,h]

theorem after_eq_before (ho : x < y) (hg : ∀ i ∈ s, i < y → i ≤ x) :
    afterVertex s ℓ x = before s ℓ y := same_vertex le_rfl ho hg

theorem right_interval (s : Finset ℝ) (hx : x < 2*π) :
    ∃ y ∈ Ioc x (2*π), y-x < π ∧ ∀ i ∈ s, i < y → i ≤ x := by
  let t := insert (2*π) (s.filter (x < ·))
  have hn : t.Nonempty := Finset.insert_nonempty _ _
  let m := t.min' hn
  have h₁ : x < m := by
    have hm : m ∈ t := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact hm.symm ▸ hx
    · exact (Finset.mem_filter.mp hm).2
  have h₂ : m ≤ 2*π := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨min m (x+π/2),⟨lt_min h₁ (by linarith [pi_pos]),
    (min_le_left _ _).trans h₂⟩,by linarith [min_le_right m (x+π/2),pi_pos],?_⟩
  intro i hi hy
  by_contra! he
  exact hy.not_ge ((min_le_left _ _).trans (show m ≤ i from
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi,he⟩))))

theorem left_interval (s : Finset ℝ) (hx : 0 < x) :
    ∃ y ∈ Ico 0 x, x-y < π ∧ ∀ i ∈ s, i < x → i < y := by
  let t := insert (0 : ℝ) (s.filter (· < x))
  have hn : t.Nonempty := Finset.insert_nonempty _ _
  let m := t.max' hn
  have h₁ : m < x := by
    have hm : m ∈ t := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact hm.symm ▸ hx
    · exact (Finset.mem_filter.mp hm).2
  have h₂ : 0 ≤ m := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  let y := max ((m+x)/2) (x-π/2)
  have h₃ : (m+x)/2 ≤ y := le_max_left _ _
  have h₄ : x-π/2 ≤ y := le_max_right _ _
  refine ⟨y,⟨by linarith,max_lt (by linarith) (by linarith [pi_pos])⟩,by linarith [pi_pos],?_⟩
  intro i hi hi'
  have hm : i ≤ m :=
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi,hi'⟩))
  linarith

/-- A prefix ending just before the edge with normal x maximizes
projection in direction x. For a long interval the closed edge sum
replaces the interval by the complementary one. -/
theorem Cycle.maximal (c : Cycle s ℓ) (hx : x ∈ Icc 0 (2*π)) (y : ℝ) :
    proj x (before s ℓ y) ≤ proj x (before s ℓ x) := by
  let f (i : ℝ) := ℓ i * sin (x-i)
  let F (z i : ℝ) := if i < z then f i else 0
  have hsum : ∑ i ∈ s, f i = 0 := c.cap.closedProjection x
  have hneg (i) (hi : i ∈ s) (ha : x ≤ i) (hb : i ≤ x+π) : f i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (c.strict _ hi).2.le
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  have hpos (i) (hi : i ∈ s) (ha : x-π ≤ i) (hb : i ≤ x) : 0 ≤ f i :=
    mul_nonneg (c.strict _ hi).2.le
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  simp only [before,proj_chain,id]
  have h₀ (r : ℝ) (hr : r ∉ Icc (0 : ℝ) (2*π)) : (∑ i ∈ s, F r i) = 0 := by
    rcases lt_or_ge r 0 with h | h
    · exact Finset.sum_eq_zero fun i hi => ite_eq_right
        (not_lt.mpr (h.trans (c.strict i hi).1).le)
    · have h' : 2*π < r := not_le.mp fun z => hr ⟨h,z⟩
      refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hsum
      exact ite_eq_left (lt_of_le_of_lt (show i ≤ 2*π from (c.cap.angle i hi).2) h')
  change ∑ i ∈ s, F y i ≤ ∑ i ∈ s, F x i
  suffices ∀ r ∈ Icc (0 : ℝ) (2*π), ∑ i ∈ s, F r i ≤ ∑ i ∈ s, F x i by
    by_cases hy : y ∈ Icc (0 : ℝ) (2*π)
    · exact this y hy
    have hzero : ∑ i ∈ s, F 0 i = 0 :=
      Finset.sum_eq_zero fun _ hi => ite_eq_right (not_lt.mpr (c.strict _ hi).1.le)
    rw [h₀ y hy,← hzero]
    exact this 0 ⟨le_rfl,by linarith [pi_pos]⟩
  intro r hr
  have hr₁ := hr.1
  have hr₂ := hr.2
  by_cases h : x+π < r
  · suffices ∑ i ∈ s, F r i ≤ (∑ i ∈ s, F x i) + ∑ i ∈ s, f i by simpa [hsum] using this
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hx' : i < x
    · have hp := hpos i hi (by linarith [(c.strict i hi).1]) hx'.le
      simp [F,hx',show i < r by linarith [pi_pos],hp]
    rw [show F x i = 0 by exact ite_eq_right hx',zero_add]
    unfold F
    split
    · exact le_rfl
    · next hi' =>
      have hi'' : i ≤ 2*π := (c.cap.angle i hi).2
      unfold f
      rw [← sin_add_two_pi]
      exact mul_nonneg (c.strict _ hi).2.le
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith))
  by_cases h' : r < x-π
  · suffices (∑ i ∈ s, F r i) + ∑ i ∈ s, f i ≤ ∑ i ∈ s, F x i by simpa [hsum] using this
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hi'' : i ≤ 2*π := (c.cap.angle i hi).2
    have hx' : π ≤ x := by linarith
    by_cases hy : i < r
    · have h₁ : f i ≤ 0 := by
        unfold f
        rw [← sin_sub_two_pi]
        exact mul_nonpos_of_nonneg_of_nonpos (c.strict _ hi).2.le
          (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2,(c.strict _ hi).1])
            (by linarith))
      simp [F,hy,show i < x by linarith [pi_pos],h₁]
    rw [show F r i = 0 by exact ite_eq_right hy,zero_add]
    unfold F
    split
    · exact le_rfl
    · next hnx => exact hneg i hi (le_of_not_gt hnx) (by linarith)
  apply Finset.sum_le_sum
  intro i hi
  unfold F
  split
  · next hy =>
    split
    · exact le_rfl
    · next hnx => exact hneg i hi (le_of_not_gt hnx) (by linarith)
  · next hy =>
    split
    · next hx' => exact hpos i hi (by linarith) hx'.le
    · exact le_rfl


theorem Cycle.exposed (c : Cycle s ℓ) (hx : x ∈ Icc 0 (2*π)) :
    Supports (body s ℓ) x (before s ℓ x) := by
  refine ⟨before_mem _ _ _,fun p hp => hull_le hp ?_⟩
  rintro _ ⟨y,rfl⟩
  exact c.maximal hx y

theorem Cycle.outgoing (c : Cycle s ℓ) (hx : x ∈ Ico 0 (2*π)) :
    Outgoing (body s ℓ) x (afterVertex s ℓ x) := by
  obtain ⟨y,hy,hw,hg⟩ := right_interval s hx.2
  have he : afterVertex s ℓ x = before s ℓ y := after_eq_before hy.1 hg
  have h₁ := c.exposed (show y ∈ Icc 0 (2*π) from ⟨hx.1.trans hy.1.le,hy.2⟩)
  have h₂ := c.exposed (show x ∈ Icc 0 (2*π) from ⟨hx.1,hx.2.le⟩)
  have hproj : proj x (afterVertex s ℓ x) = proj x (before s ℓ x) := by
    by_cases h : x ∈ s
    · rw [step h,proj_edge]
    · rw [no_step h]
  have h₃ : Supports (body s ℓ) x (afterVertex s ℓ x) :=
    ⟨he.symm ▸ h₁.1,fun p hp => (h₂.2 p hp).trans_eq hproj.symm⟩
  refine ⟨h₃,?_⟩
  intro p hp
  have hpx := le_antisymm (h₃.2 p hp.1) (hp.2 _ h₃.1)
  have hpy := h₁.2 p hp.1
  rw [← he,proj_rotate y x p,proj_rotate y x (afterVertex s ℓ x),hpx] at hpy
  exact le_of_mul_le_mul_right (le_of_add_le_add_left hpy)
    (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hy.1) hw)

theorem Cycle.incoming (c : Cycle s ℓ) (hx : x ∈ Ioc 0 (2*π)) :
    Incoming (body s ℓ) x (before s ℓ x) := by
  obtain ⟨y,hy,hw,hg⟩ := left_interval s hx.1
  have he : before s ℓ y = before s ℓ x := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : i < x ↔ i < y := ⟨hg i hi, fun h => h.trans hy.2⟩
    simp [h]
  have h₁ := c.exposed (show y ∈ Icc 0 (2*π) from ⟨hy.1,hy.2.le.trans hx.2⟩)
  have h₂ := c.exposed (show x ∈ Icc 0 (2*π) from ⟨hx.1.le,hx.2⟩)
  refine ⟨h₂,?_⟩
  intro p hp
  have hpx := le_antisymm (h₂.2 p hp.1) (hp.2 _ h₂.1)
  have hpy := h₁.2 p hp.1
  rw [he,proj_rotate y x p,proj_rotate y x (before s ℓ x),hpx] at hpy
  exact le_of_mul_le_mul_right
    (by linarith only [hpy] : tangent x (before s ℓ x) * -sin (y-x) ≤ tangent x p * -sin (y-x))
    (neg_pos.mpr (sin_neg_of_neg_of_neg_pi_lt (by linarith [hy.2]) (by linarith)))

theorem Cycle.incoming_seam (c : Cycle s ℓ) :
    Incoming (body s ℓ) 0 (before s ℓ (2*π)) := by
  have h := c.incoming (show 2*π ∈ Ioc 0 (2*π) from ⟨by linarith [pi_pos],le_rfl⟩)
  simpa [Incoming,Supports,tangent,proj,cos_add_pi_div_two,sin_add_pi_div_two] using h

theorem Cycle.outgoing_seam (c : Cycle s ℓ) :
    Outgoing (body s ℓ) (2*π) (afterVertex s ℓ (2*π)) := by
  rw [c.finish]
  have h := c.outgoing (show 0 ∈ Ico 0 (2*π) from ⟨le_rfl,by linarith [pi_pos]⟩)
  rw [c.start] at h
  simpa [Outgoing,Supports,tangent,proj,cos_add_pi_div_two,sin_add_pi_div_two] using h

theorem exposed_segment {A : Set Point} {p : Point} (hc : Convex ℝ A)
    (ha : Incoming A x a) (hb : Outgoing A x b) :
    Supports A x p ↔ p ∈ segment ℝ a b := by
  constructor
  · intro hp
    have hn := le_antisymm (ha.1.2 _ hb.1.1) (hb.1.2 _ ha.1.1)
    have hn' := le_antisymm (ha.1.2 _ hp.1) (hp.2 _ ha.1.1)
    have h₁ := ha.2 _ hp
    have h₂ := hb.2 _ hp
    rcases (h₁.trans h₂).eq_or_lt with he | he
    · have heq := point_equal hn' (le_antisymm (h₂.trans_eq he.symm) h₁)
      rw [heq]
      exact left_mem_segment ℝ a b
    let t := (tangent x p - tangent x a)/(tangent x b - tangent x a)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr he.le)
    have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr he)).mpr (by linarith)
    refine ⟨1-t,t,sub_nonneg.mpr ht',ht,by ring,point_equal (x := x) ?_ ?_⟩
    · rw [proj_linear,hn,hn']
      ring
    · rw [tangent_linear]
      linarith only [show t*(tangent x b-tangent x a) = tangent x p-tangent x a from
        div_mul_cancel₀ _ (sub_pos.mpr he).ne']
  · exact fun h => (support_convex hc x).segment_subset ha.1 hb.1 h

theorem Cycle.face (c : Cycle s ℓ) (hx : x ∈ Ioc 0 (2*π)) {p : Point} :
    Supports (body s ℓ) x p ↔ p ∈ segment ℝ (before s ℓ x) (afterVertex s ℓ x) := by
  apply exposed_segment (convex _ _) (c.incoming hx)
  rcases hx.2.eq_or_lt with he | he
  · exact he.symm ▸ c.outgoing_seam
  · exact c.outgoing ⟨hx.1.le,he⟩

theorem Cycle.unique (c : Cycle s ℓ) (hx : x ∈ Ioc 0 (2*π)) (hn : x ∉ s)
    (ha : Supports (body s ℓ) x a) :
    a = before s ℓ x := by
  rw [c.face hx,no_step hn,segment_same] at ha
  exact ha


end Prismatoid.Polygon

end

/-! ## PrismatoidCoordinates -/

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

end

/-! ## PrismatoidFanChain -/

/-!
One fan in a travel frame. Input consists of a cyclic upper polygon,
a bottom pivot and the two cut directions. The ray geometry uses
positions relative to the pivot. Prefix sums use the original origin
of the upper cycle. The main interval lemma identifies these
developments and controls all equality cases between triangles.
-/

noncomputable section

namespace Prismatoid.FanChain

open Real Set Petals Sectors ArcTest FanMotion Polygon Coordinates Assembly

variable {x y L R h : ℝ}

def gapSet (s : Finset ℝ) (x y : ℝ) := s.filter (fun i => x < i ∧ i < y)

theorem interval_induction (s : Finset ℝ) (P : ℝ → ℝ → Prop)
    (empty : ∀ x y, L ≤ x → x < y → y ≤ R → (∀ i ∈ s, i < y → i ≤ x) → P x y)
    (split : ∀ x z y, L ≤ x → x < z → z < y → y ≤ R → z ∈ s → P x z → P z y → P x y)
    (h₁ : L ≤ x) (ho : x < y) (h₂ : y ≤ R) : P x y := by
  suffices ∀ n : ℕ, ∀ x y, L ≤ x → x < y → y ≤ R → (gapSet s x y).card ≤ n → P x y from
    this _ _ _ h₁ ho h₂ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hl hxy hr hcard
    by_cases he : (gapSet s x y).Nonempty
    · obtain ⟨z,hz⟩ := he
      obtain ⟨hs,hxz,hzy⟩ := Finset.mem_filter.mp hz
      have hleft : gapSet s x z ⊂ gapSet s x y := by
        constructor
        · intro i hi
          obtain ⟨hi',hx,hy⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨hi',hx,hy.trans hzy⟩
        · intro h
          exact (lt_irrefl z) (Finset.mem_filter.mp (h hz)).2.2
      have hright : gapSet s z y ⊂ gapSet s x y := by
        constructor
        · intro i hi
          obtain ⟨hi',hx,hy⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨hi',hxz.trans hx,hy⟩
        · intro h
          exact (lt_irrefl z) (Finset.mem_filter.mp (h hz)).2.1
      exact split x z y hl hxz hzy hr hs
        (ih _ ((Finset.card_lt_card hleft).trans_le hcard) _ _ hl hxz (hzy.le.trans hr) le_rfl)
        (ih _ ((Finset.card_lt_card hright).trans_le hcard) _ _ (hl.trans hxz.le) hzy hr le_rfl)
    · refine empty x y hl hxy hr ?_
      intro i hi hi'
      exact le_of_not_gt fun h => he ⟨i,Finset.mem_filter.mpr ⟨hi,h,hi'⟩⟩

structure Fan where
  s : Finset ℝ
  ℓ : ℝ → ℝ
  cap : Cycle s ℓ
  b : Point
  L : ℝ
  R : ℝ
  takeLast : Bool
  start : 0 ≤ L
  stop : R ≤ 2*π
  order : L < R
  width : R-L < π

namespace Fan

variable (f : Fan)

def upper := relative (body f.s f.ℓ) f.b
def a (x : ℝ) := before f.s f.ℓ x - f.b
def z (x : ℝ) := afterVertex f.s f.ℓ x - f.b
def γ (h x : ℝ) := if x ≤ f.L then x else angleAt h f.upper f.L x
def inc (h x : ℝ) := dir h f.upper f.L x (f.a x)
def out (h x : ℝ) := dir h f.upper f.L x (f.z x)
def first (h x : ℝ) := place h f.upper f.L x (f.a x)
def last (h x : ℝ) := place h f.upper f.L x (f.z x)
def edgeStart (h x : ℝ) := chain f.s f.ℓ id (f.γ h) x
def edgeEnd (h x : ℝ) :=
  ∑ i ∈ f.s, if i ≤ x then frame (f.γ h i) 0 (f.ℓ i) else 0
def initial := f.z f.L
def final := if f.takeLast then f.z f.R else f.a f.R
def takes (x : ℝ) : Prop :=
  x ∈ f.s ∧ f.L < x ∧ (x < f.R ∨ (x = f.R ∧ f.takeLast = true))

theorem compact : IsCompact f.upper := rel_compact (Polygon.compact _ _) _

theorem convex : Convex ℝ f.upper := rel_convex (Polygon.convex _ _) _

theorem incoming (hx : f.L < x) (hr : x ≤ f.R) : Incoming f.upper x (f.a x) :=
  rel_incoming _ (f.cap.incoming ⟨f.start.trans_lt hx,hr.trans f.stop⟩)

theorem outgoing (hl : f.L ≤ x) (hx : x ≤ f.R) : Outgoing f.upper x (f.z x) := by
  rcases (hx.trans f.stop).eq_or_lt with he | he
  · subst x
    exact rel_outgoing _ f.cap.outgoing_seam
  · exact rel_outgoing _ (f.cap.outgoing ⟨f.start.trans hl,he⟩)

theorem initial_support : Outgoing f.upper f.L f.initial :=
  f.outgoing le_rfl f.order.le

theorem final_support : Supports f.upper f.R f.final := by
  unfold final
  split
  · exact (f.outgoing f.order.le le_rfl).1
  · exact (f.incoming f.order le_rfl).1

theorem original_step (hx : x ∈ f.s) : f.z x = f.a x + frame x 0 (f.ℓ x) := by
  rw [z,a,step hx]
  abel

theorem relative_step (hh : 0 < h) (hx : x ∈ f.s) :
    f.last h x = f.first h x + frame (angleAt h f.upper f.L x) 0 (f.ℓ x) :=
  edge hh f.upper f.L (f.original_step hx)

theorem sum_step (hl : f.L < x) (hx : x ∈ f.s) :
    f.edgeEnd h x = f.edgeStart h x + frame (angleAt h f.upper f.L x) 0 (f.ℓ x) := by
  rw [edgeEnd,chain_step _ hx,edgeStart]
  congr 2
  simp [γ,hl.not_ge]

theorem upper_wedge (hh : 0 < h) (hx : x ∈ f.s) :
    Wedge (f.inc h x) (f.out h x) (f.first h x) (f.last h x) :=
  wedge hh f.upper f.L (f.original_step hx) (f.cap.strict _ hx).2

structure Between (h x y : ℝ) : Prop where
  order : f.out h x ≤ f.inc h y
  equality : f.out h x = f.inc h y →
    f.z x = f.a y ∧ f.last h x = f.first h y ∧ ∀ i ∈ f.s, i < y → i ≤ x
  sum : f.first h y - f.last h x = f.edgeStart h y - f.edgeEnd h x

theorem intervals (hh : 0 < h) (hl : f.L ≤ x) (ho : x < y) (hr : y ≤ f.R) :
    f.Between h x y := by
  refine interval_induction f.s (f.Between h) ?_ ?_ hl ho hr
  · intro x y h₁ hxy h₂ hg
    have he : f.z x = f.a y := by rw [a,z,after_eq_before hxy hg]
    have he' : f.edgeEnd h x = f.edgeStart h y := by
      apply Finset.sum_congr rfl
      intro i hi
      have ha : i ≤ x ↔ i < y := ⟨fun h => h.trans_lt hxy,hg i hi⟩
      simp [ha]
    have h₃ := (f.outgoing h₁ (hxy.le.trans h₂)).1
    rw [he] at h₃
    have h₄ := (f.incoming (h₁.trans_lt hxy) h₂).1
    have h₅ := fixed_dir hh f.compact f.L h₃ h₄ hxy (by linarith [f.width])
    have h₆ : f.last h x = f.first h y := by rw [last,first,he,place,place,h₅]
    have h₇ : f.out h x = f.inc h y := by rw [out,inc,he,h₅]
    exact ⟨h₇.le,fun _ => ⟨he,h₆,hg⟩,by rw [h₆,he',sub_self,sub_self]⟩
  · intro x w y h₁ hxw _ _ hw ih₁ ih₂
    have h₃ := ih₁.order.trans_lt ((f.upper_wedge hh hw).less.trans_le ih₂.order)
    refine ⟨h₃.le,fun e => (h₃.ne e).elim,?_⟩
    have he := ih₁.sum
    have he' := ih₂.sum
    rw [f.relative_step hh hw,f.sum_step (h₁.trans_lt hxw) hw] at he'
    rw [sub_eq_iff_eq_add.mp he',sub_eq_iff_eq_add.mp he]
    abel

variable {p : Point}

theorem within (hx : f.takes x) : x ≤ f.R := hx.2.2.elim LT.lt.le (fun h => h.1.le)

theorem prior_arc (hy : f.takes y) (hx : x ∈ f.s) (hl : f.L < x) (ho : x ≤ y) :
    f.takes x := by
  rcases ho.eq_or_lt with he | he
  · exact he.symm ▸ hy
  · exact ⟨hx,hl,Or.inl (he.trans_le (f.within hy))⟩

theorem first_dir (hh : 0 < h) :
    f.out h f.L = test h 0 f.L f.initial := start_dir hh _ _ _

theorem first_place (hh : 0 < h) :
    f.last h f.L = tip h f.L f.initial := start_place hh _ _ _

theorem initial_sum (h : ℝ) : f.edgeEnd h f.L = afterVertex f.s f.ℓ f.L := by
  apply Finset.sum_congr rfl
  intro i _
  split
  · next h' => simp [γ,h']
  · rfl

def u (h : ℝ) := Development.offset h (proj f.L f.initial)
def edgePoint (h x : ℝ) := fanStart f.s f.ℓ id (f.γ h) f.L (f.u h) x
def triangleAt (h x : ℝ) := fanTriangle f.s f.ℓ id (f.γ h) f.L (f.u h) x f.b

theorem sum_first (hh : 0 < h) (hl : f.L < x) (hr : x ≤ f.R) :
    f.edgePoint h x - f.b = f.first h x := by
  have he := (f.intervals hh le_rfl hl hr).sum
  rw [f.initial_sum,f.first_place hh,tip] at he
  change f.edgeStart h x + frame f.L (f.u h) 0 - f.b = f.first h x
  rw [sub_eq_iff_eq_add.mp he,u,initial,z]
  abel

theorem sum_last (hh : 0 < h) (hx : f.takes x) :
    f.edgePoint h x + frame (f.γ h x) 0 (f.ℓ x) - f.b = f.last h x := by
  rw [f.relative_step hh hx.1,← f.sum_first hh hx.2.1 (f.within hx)]
  rw [γ,ite_eq_right (not_le.mpr hx.2.1)]
  abel

theorem triangle_iff (hh : 0 < h) (hx : f.takes x) :
    p ∈ f.triangleAt h x ↔ p-f.b ∈ triangle 0 (f.first h x) (f.last h x) := by
  change p ∈ triangle (f.edgePoint h x)
    (f.edgePoint h x + frame (f.γ h x) 0 (f.ℓ x)) f.b ↔ _
  rw [tri_pivot,f.sum_first hh hx.2.1 (f.within hx),f.sum_last hh hx]

theorem start_above_pivot (hh : 0 < h) (hx : f.takes x) :
    proj (f.γ h x) f.b < proj (f.γ h x) (f.edgePoint h x) := by
  apply sub_pos.mp
  rw [← proj_sub,f.sum_first hh hx.2.1 (f.within hx),γ,ite_eq_right (not_le.mpr hx.2.1),
    first,edge_altitude hh]
  exact Development.H_pos hh _

theorem below_final (hh : 0 < h) (hx : f.takes x) :
    f.out h x < test h 0 f.R f.final := by
  by_cases he : f.takeLast = true
  · rw [final,ite_eq_left he]
    have hb : f.out h f.R < test h 0 f.R (f.z f.R) :=
      below_native hh f.compact f.order _
    rcases (f.within hx).eq_or_lt with e | e
    · exact e.symm ▸ hb
    have hv : f.inc h f.R ≤ f.out h f.R := by
      by_cases hy : f.R ∈ f.s
      · exact (f.upper_wedge hh hy).less.le
      · simp [inc,out,a,z,no_step hy]
    exact ((f.intervals hh hx.2.1.le e le_rfl).order.trans hv).trans_lt hb
  · rw [final,ite_eq_right he]
    have e := hx.2.2.resolve_right (fun h => he h.2)
    exact (f.intervals hh hx.2.1.le e le_rfl).order.trans_lt
      (below_native hh f.compact f.order _)

theorem in_sector (hh : 0 < h) (hx : f.takes x) :
    InSector f.L f.R (test h 0 f.L f.initial) (test h 0 f.R f.final)
      (f.inc h x) (f.out h x) (f.first h x) (f.last h x) := by
  have hw := f.upper_wedge hh hx.1
  have hl := (f.first_dir hh).symm.le.trans
    (f.intervals hh le_rfl hx.2.1 (f.within hx)).order
  have hr := f.below_final hh hx
  exact ⟨⟨f.order,f.width,test_range _ _ _ _,test_range _ _ _ _,
    (hl.trans_lt hw.less).trans hr⟩,hw,hl,hr⟩

theorem initial_contact (hh : 0 < h) (hx : f.takes x)
    (hp : f.inc h x = test h 0 f.L f.initial ∧ p-f.b ∈ rib (f.first h x)) :
    p-f.b ∈ rib (tip h f.L f.initial) ∧ ∀ i ∈ f.s, i < x → i ≤ f.L := by
  obtain ⟨_,he,hg⟩ := (f.intervals hh le_rfl hx.2.1 (f.within hx)).equality
    ((f.first_dir hh).trans hp.1.symm)
  exact ⟨by rw [← f.first_place hh,he]; exact hp.2,hg⟩

/-- A contact of two distinct fan triangles away from the pivot
lies on their common rib. They are consecutive in the upper list. -/
theorem self_contact (hh : 0 < h) (hx : f.takes x) (hy : f.takes y) (ho : x < y)
    (hp : p ∈ f.triangleAt h x) (hp' : p ∈ f.triangleAt h y) (hn : p ≠ f.b) :
    p ∈ segment ℝ f.b (f.edgePoint h y) ∧
    f.edgePoint h x + frame (f.γ h x) 0 (f.ℓ x) = f.edgePoint h y ∧
    f.z x = f.a y ∧ ∀ i ∈ f.s, i < y → i ≤ x := by
  have hx' := f.in_sector hh hx
  have hy' := f.in_sector hh hy
  have hi := f.intervals hh hx.2.1.le ho (f.within hy)
  have w := hx'.wedge.contact hy'.wedge hi.order
    (by linarith [hx'.start,hy'.stop,hx'.sector.width])
    ((f.triangle_iff hh hx).mp hp) ((f.triangle_iff hh hy).mp hp') (sub_ne_zero.mpr hn)
  obtain ⟨he,hf,hg⟩ := hi.equality w.1
  rw [← f.sum_first hh hy.2.1 (f.within hy),← f.sum_last hh hx] at hf
  refine ⟨rib_eq.mp ?_,sub_left_inj.mp hf,he,hg⟩
  rw [f.sum_first hh hy.2.1 (f.within hy)]
  exact w.2.2

end Fan

end Prismatoid.FanChain

end

/-! ## PrismatoidFanPatch -/

/-!
From the original edge list to separation of a whole fan from other
petals. A chosen interval and its endpoint convention determine which
normals can occur. Short fans and the long positive-turn fan are
handled by the same result.
-/

noncomputable section

namespace Prismatoid.FanChain.Fan

open Set Real Petals Sectors ArcTest FanMotion Rays Coordinates

variable (f : Fan) {h x y : ℝ} {p : Point} {B : Set Point}

def interval (x : ℝ) : Prop := f.L < x ∧ (x < f.R ∨ (x = f.R ∧ f.takeLast = true))

def fits (h : ℝ) : Prop :=
  (∀ x, f.takes x → f.L-π/2 < angleAt h f.upper f.L x ∧
    angleAt h f.upper f.L x < f.L+π/2) ∨
  (∀ x, f.takes x → f.L < angleAt h f.upper f.L x ∧
    angleAt h f.upper f.L x < f.L+π)

/-- The span of the actual upper edges is sufficient here, even
if the comparison direction is farther away. -/
theorem short (hh : 0 < h) (hw : ∀ x, f.takes x → x-f.L ≤ π/2) : f.fits h := by
  left
  intro x hx
  obtain ⟨ha,hb⟩ := angle_root_bounds hh f.compact hx.2.1
  constructor <;> linarith [hw x hx]

theorem ordinary (hh : 0 < h) (hw : f.R-f.L ≤ π/2) : f.fits h :=
  f.short hh (fun _ hx => by linarith [f.within hx])

theorem special (hh : 0 < h)
    (hp : f.L ≤ angleAt h f.upper f.L x) (hq : angleAt h f.upper f.L x < f.L+π/2)
    (hmin : ∀ t, f.takes t → x ≤ t) (hw : ∀ t, f.takes t → t-x ≤ π/2) : f.fits h := by
  have h₁ (t) (ht : f.takes t) : f.L-π/2 < angleAt h f.upper f.L t ∧
      angleAt h f.upper f.L t < f.L+π := by
    rcases (hmin t ht).eq_or_lt with e | e
    · rw [← e]
      constructor <;> linarith [pi_pos]
    · obtain ⟨ha,hb⟩ := contraction hh f.compact f.L e
      constructor <;> linarith [hw t ht]
  by_cases he : ∀ t, f.takes t → angleAt h f.upper f.L t < f.L+π/2
  · exact Or.inl fun t ht => ⟨(h₁ t ht).1,he t ht⟩
  push Not at he
  obtain ⟨y,hy,hs⟩ := he
  right
  intro t ht
  refine ⟨?_,(h₁ t ht).2⟩
  rcases lt_trichotomy t y with e | e | e
  · linarith [hw y hy,hmin t ht,(contraction hh f.compact f.L e).2]
  · subst t
    linarith [pi_pos]
  · linarith [hw t ht,hmin y hy,(contraction hh f.compact f.L e).1]

theorem endpoints (hh : 0 < h) (hx : f.takes x) :
    Endpoint f.L f.R f.final (f.first h x) ∧ Endpoint f.L f.R f.final (f.last h x) := by
  have h₁ := f.incoming hx.2.1 (f.within hx)
  have h₂ := f.outgoing hx.2.1.le (f.within hx)
  have he (a : Point) (ha : Supports f.upper x a) (e : x = f.R) :
      tangent f.R a ≤ tangent f.R f.final := by
    have ht := hx.2.2.resolve_left (not_lt.mpr e.ge)
    rw [final,ite_eq_left ht.2]
    exact (f.outgoing f.order.le le_rfl).2 a (e ▸ ha)
  exact ⟨endpoint hh f.compact h₁.1 f.final_support hx.2.1.le (f.within hx) f.order (he _ h₁.1),
    endpoint hh f.compact h₂.1 f.final_support hx.2.1.le (f.within hx) f.order (he _ h₂.1)⟩

/-- Pass a property along a chain whose consecutive ribs agree. -/
theorem propagate (hh : 0 < h) (W : Point → Prop) (hi : W (tip h f.L f.initial))
    (hs : ∀ t, f.takes t → W (f.first h t) → W (f.last h t))
    (hx : f.takes x) : W (f.first h x) ∧ W (f.last h x) := by
  have pass : W (f.last h f.L) → W (f.first h x) := by
    refine interval_induction (L := f.L) (R := x) f.s
      (fun u v => W (f.last h u) → W (f.first h v)) ?_ ?_ le_rfl hx.2.1 le_rfl
    · intro u v hu ho hv hg
      have he : f.z u = f.a v := by rw [a,z,Polygon.after_eq_before ho hg]
      have hl := (f.outgoing hu (ho.le.trans (hv.trans (f.within hx)))).1
      rw [he] at hl
      have hr := (f.incoming (hu.trans_lt ho) (hv.trans (f.within hx))).1
      have eq := fixed_place hh f.compact f.L hl hr ho (by linarith [f.width,f.within hx])
      rw [last,he,eq]
      exact id
    · intro u t v hu hut htv hv ht left right ha
      exact right (hs t (f.prior_arc hx ht (hu.trans_lt hut) (htv.le.trans hv)) (left ha))
  have h₁ := pass (by rwa [f.first_place hh])
  exact ⟨h₁,hs x hx h₁⟩

theorem progress (hh : 0 < h) (hf : f.fits h) (hx : f.takes x) :
    (Advances f.L (tip h f.L f.initial) (f.first h x) ∧
      Advances f.L (tip h f.L f.initial) (f.last h x)) ∨
    (proj f.L (f.first h x) ≤ proj f.L (tip h f.L f.initial) ∧
      proj f.L (f.last h x) ≤ proj f.L (tip h f.L f.initial)) := by
  rcases hf with hr | hr
  · left
    refine f.propagate hh (Advances f.L (tip h f.L f.initial)) (Or.inl rfl) ?_ hx
    intro t ht h'
    right
    obtain ⟨h₀,h₁⟩ := hr t ht
    have hm : tangent f.L (tip h f.L f.initial) ≤ tangent f.L (f.first h t) :=
      h'.elim (fun e => (congrArg (tangent f.L) e).symm.le) LT.lt.le
    apply lt_of_le_of_lt hm
    rw [f.relative_step hh ht.1,tangent_plus,tangent_frame,zero_mul,zero_add]
    exact lt_add_of_pos_right _ (mul_pos (f.cap.strict t ht.1).2
      (cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩))
  · right
    refine f.propagate hh (fun z => proj f.L z ≤ proj f.L (tip h f.L f.initial)) le_rfl ?_ hx
    intro t ht h'
    obtain ⟨h₀,h₁⟩ := hr t ht
    rw [f.relative_step hh ht.1,proj_plus,frame_proj,zero_mul,zero_add]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (f.cap.strict t ht.1).2.le
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))).trans h'

/-- Classification by the supporting normal. The endpoint R can occur
only for the fan that takes an upper edge there. -/
theorem assigned (hs : Supports B f.L f.b) (ht : Supports B f.R f.b)
    (hw : Assigned f.upper h f.L f.R f.final (p-f.b)) :
    ∃ t, f.interval t ∧ located B (Polygon.body f.s f.ℓ) h t p := by
  have hbase := support_interval hs ht f.order f.width
  by_cases he : f.takeLast = true
  · obtain ⟨t,ho,hp⟩ := hw.tag hbase
    exact ⟨t,⟨ho.1,ho.2.lt_or_eq.imp_right (fun e => ⟨e,he⟩)⟩,orig_located hp⟩
  · have hi : Incoming f.upper f.R f.final := by
      rw [final,ite_eq_right he]
      exact f.incoming f.order le_rfl
    obtain ⟨t,ho,hp⟩ := hw.tag_open hbase hi
    exact ⟨t,⟨ho.1,Or.inl ho.2⟩,orig_located hp⟩

def attached (h : ℝ) := f.b + tip h f.L f.initial

theorem attached_place (hh : 0 < h) (hx : f.takes x)
    (hg : ∀ i ∈ f.s, i < x → i ≤ f.L) : f.edgePoint h x = f.attached h := by
  have he : f.z f.L = f.a x := by rw [a,z,Polygon.after_eq_before hx.2.1 hg]
  have hm := f.initial_support.1
  change Supports f.upper f.L (f.z f.L) at hm
  rw [he] at hm
  have hl := fixed_place hh f.compact f.L hm (f.incoming hx.2.1 (f.within hx)).1 hx.2.1
    (by linarith [f.within hx,f.width])
  rw [start_place hh] at hl
  rw [attached,initial,he,hl,add_comm]
  exact sub_eq_iff_eq_add.mp (f.sum_first hh hx.2.1 (f.within hx))

theorem attached_location (hs : Supports B f.L f.b)
    (hp : p ∈ segment ℝ f.b (f.attached h)) (hn : p ≠ f.b) :
    located B (Polygon.body f.s f.ℓ) h f.L p := by
  rw [← rib_eq,attached,add_sub_cancel_left] at hp
  obtain ⟨t,ht,he⟩ := hp
  have ht' : 0 < t := ht.1.lt_of_ne (by
    intro e
    rw [← e,zero_smul] at he
    exact hn (sub_eq_zero.mp he))
  have w : onArc h f.L f.initial (p-f.b) := Or.inl ⟨t,⟨ht',ht.2⟩,he⟩
  exact orig_located (w.located (rel_at_pivot hs) f.initial_support.1)

theorem classify_radial (hh : 0 < h) (hx : f.takes x)
    (hs : Supports B f.L f.b) (ht : Supports B f.R f.b)
    (hp : p ∈ f.triangleAt h x) (hn : p ≠ f.b)
    (hr : ∀ t ∈ Ioc (0 : ℝ) 1, ¬Beyond f.L (tip h f.L f.initial) (t • (p-f.b))) :
    (p ∈ segment ℝ f.b (f.attached h) ∧ f.edgePoint h x = f.attached h ∧
      (∀ i ∈ f.s, i < x → i ≤ f.L) ∧ located B (Polygon.body f.s f.ℓ) h f.L p) ∨
    (∃ t, f.interval t ∧ located B (Polygon.body f.s f.ℓ) h t p) := by
  obtain ⟨h₁,h₂⟩ := f.endpoints hh hx
  have hw := contained hh f.compact f.convex f.initial_support f.final_support
    (f.in_sector hh hx) h₁ h₂ ((f.triangle_iff hh hx).mp hp) (sub_ne_zero.mpr hn) hr
  rcases hw with hw | hw
  · obtain ⟨he,hg⟩ := f.initial_contact hh hx hw
    have hp' : p ∈ segment ℝ f.b (f.attached h) := by
      rw [← rib_eq,attached,add_sub_cancel_left]
      exact he
    exact Or.inl ⟨hp',f.attached_place hh hx hg,hg,f.attached_location hs hp' hn⟩
  · exact Or.inr (f.assigned hs ht hw)

theorem classify (hh : 0 < h) (hx : f.takes x)
    (hs : Supports B f.L f.b) (ht : Supports B f.R f.b) (hf : f.fits h)
    (hp : p ∈ f.triangleAt h x) (hn : p ≠ f.b) :
    (p ∈ segment ℝ f.b (f.attached h) ∧ f.edgePoint h x = f.attached h ∧
      (∀ i ∈ f.s, i < x → i ≤ f.L) ∧ located B (Polygon.body f.s f.ℓ) h f.L p) ∨
    (∃ t, f.interval t ∧ located B (Polygon.body f.s f.ℓ) h t p) := by
  apply f.classify_radial hh hx hs ht hp hn
  intro t ht'
  exact Rays.initial (f.in_sector hh hx) (initial_polar hh _ _) (f.progress hh hf hx)
    (radial_mem ((f.triangle_iff hh hx).mp hp) ht')

theorem off_base (hh : 0 < h) (hx : f.takes x)
    (hs : Supports B f.L f.b) (ht : Supports B f.R f.b) (hf : f.fits h)
    (hp : p ∈ f.triangleAt h x) (hb : p ∈ B) : p = f.b := by
  by_contra hn
  rcases f.classify hh hx hs ht hf hp hn with ⟨_,_,_,h⟩ | ⟨_,_,h⟩
  · exact h.outside hh hb
  · exact h.outside hh hb


end Prismatoid.FanChain.Fan

end

/-! ## PrismatoidReflection -/

/-!
The lid as an actual reflected polygon. A straight support line at
its physical hinge cuts out exactly the reflected edge, including
when the edge appears at the seam or in the reverse frame.
-/

noncomputable section

namespace Prismatoid.Reflection

open Set Real Petals Sectors ArcTest FanMotion Polygon

variable {s : Finset ℝ} {ℓ : ℝ → ℝ} {σ v u w x d r η : ℝ} {a b p : Point}

theorem reflected (d σ v : ℝ) (a : Point) :
    proj d (reflect σ v a) = v*cos d - proj (σ-d) a := by
  simpa [sub_eq_add_neg] using reflected_proj (-d) σ v a

theorem reflected_sq (σ v : ℝ) (a b : Point) :
    FanMotion.sq (reflect σ v a - reflect σ v b) = FanMotion.sq (a-b) := by
  unfold FanMotion.sq reflect
  simp only [Prod.fst_sub,Prod.snd_sub]
  linarith only [congrArg (fun t => ((a.1-b.1)^2+(a.2-b.2)^2)*t) (sin_sq_add_cos_sq σ)]

theorem reflects_tangent (σ v x u : ℝ) (a : Point) :
    reflect σ v (a + frame x 0 u) = reflect σ v a + frame (σ-x) 0 u := by
  ext <;> simp [reflect,frame,sin_sub,cos_sub] <;> ring

theorem reflects_normal (σ v x u : ℝ) (a : Point) :
    reflect σ v (a + frame x u 0) = reflect σ v a + frame (σ-x) (-u) 0 := by
  ext <;> simp [reflect,frame,sin_sub,cos_sub] <;> ring

theorem affine (σ v : ℝ) (a b : Point) (he : u+w = 1) :
    reflect σ v (u • a + w • b) = u • reflect σ v a + w • reflect σ v b := by
  rw [show w = 1-u by linarith]
  ext <;> simp [reflect] <;> ring

theorem reflects_segment (σ v : ℝ) (a b : Point) :
    reflect σ v '' segment ℝ a b = segment ℝ (reflect σ v a) (reflect σ v b) := by
  ext p
  constructor
  · rintro ⟨_,⟨u,w,hu,hw,he,rfl⟩,rfl⟩
    exact ⟨u,w,hu,hw,he,(affine _ _ _ _ he).symm⟩
  · rintro ⟨u,w,hu,hw,he,rfl⟩
    exact ⟨_,⟨u,w,hu,hw,he,rfl⟩,affine _ _ _ _ he⟩

theorem lid_image (s : Finset ℝ) (ℓ : ℝ → ℝ) (σ v : ℝ) :
    lid s ℓ id σ v = reflect σ v '' body s ℓ := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,before_mem s ℓ x,rfl⟩
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u w hu hw he
      exact ⟨_,convex s ℓ ha hb hu hw he,affine _ _ _ _ he⟩
  · apply image_subset_iff.mpr
    apply convexHull_min
    · rintro _ ⟨x,rfl⟩
      exact subset_convexHull ℝ _ (mem_range_self x)
    · intro a ha b hb u w hu hw he
      change reflect σ v (u • a + w • b) ∈ lid s ℓ id σ v
      rw [affine _ _ _ _ he]
      exact convex_convexHull ℝ _ ha hb hu hw he

theorem supports_zero (c : Cycle s ℓ) (h : ∀ i ∈ s, x ≤ i ∧ i ≤ 2*π+x) :
    Supports (body s ℓ) x 0 := by
  refine ⟨?_,?_⟩
  · have h₀ := (c.outgoing (show 0 ∈ Ico 0 (2*π) from ⟨le_rfl,by linarith [pi_pos]⟩)).1.1
    rwa [c.start] at h₀
  · intro p hp
    have he : reflect x 0 p ∈ lid s ℓ id x 0 := by
      rw [lid_image]
      exact mem_image_of_mem _ hp
    have h₁ := lid_forward c.cap h he
    have h₂ := reflected 0 x 0 p
    rw [sub_zero,zero_mul,zero_sub] at h₂
    simpa [proj] using (neg_nonneg.mp (h₂ ▸ (show 0 ≤ proj 0 (reflect x 0 p) by simpa [proj] using h₁)))

theorem bound (c : Cycle s ℓ) (h : ∀ i ∈ s, r ≤ i ∧ i ≤ 2*π+r)
    (hp : p ∈ lid s ℓ id (d+r) v) : v*cos d ≤ proj d p := by
  rw [lid_image] at hp
  obtain ⟨a,ha,rfl⟩ := hp
  rw [reflected,add_sub_cancel_left]
  have hh := (supports_zero c h).2 a ha
  have hz : proj r 0 = 0 := by simp [proj]
  linarith

def hinge (s : Finset ℝ) (ℓ : ℝ → ℝ) (σ v η : ℝ) :=
  segment ℝ (reflect σ v (before s ℓ η)) (reflect σ v (Assembly.afterVertex s ℓ η))

/-- The supporting line meets the closed lid precisely at the
image of its exposed edge. -/
theorem on_edge (c : Cycle s ℓ) (hη : η ∈ Ioc 0 (2*π))
    (hs : Supports (body s ℓ) η 0) (hp : p ∈ lid s ℓ id σ v) :
    proj (σ-η) p = v*cos (σ-η) ↔ p ∈ hinge s ℓ σ v η := by
  rw [hinge,← reflects_segment]
  constructor
  · intro he
    rw [lid_image] at hp
    obtain ⟨a,ha,rfl⟩ := hp
    rw [reflected,sub_sub_cancel] at he
    refine ⟨a,(c.face hη).mp ⟨ha,?_⟩,rfl⟩
    intro b hb
    have hb' := hs.2 b hb
    rw [show proj η 0 = 0 by simp [proj]] at hb'
    linarith
  · rintro ⟨a,ha,rfl⟩
    have he := (c.face hη).mpr ha
    have hz := le_antisymm (hs.2 a he.1) (he.2 _ hs.1)
    rw [reflected,sub_sub_cancel,hz]
    simp [proj]

theorem on_edge_reverse (c : Cycle s ℓ) (hη : η ∈ Ioc (-(2*π)) 0)
    (hs : Supports (body s ℓ) η 0) (hp : p ∈ lid s ℓ id σ v) :
    proj (σ-η) p = v*cos (σ-η) ↔ p ∈ hinge s ℓ σ v (2*π+η) := by
  have hη' : 2*π+η ∈ Ioc 0 (2*π) := ⟨by linarith [hη.1],by linarith [hη.2]⟩
  have hs' : Supports (body s ℓ) (2*π+η) 0 := by
    simpa [Supports,proj,add_comm (2*π) η,sin_add_two_pi,cos_add_two_pi] using hs
  rw [← on_edge c hη' hs' hp,show σ-(2*π+η) = σ-η-2*π by ring]
  simp [proj]

end Prismatoid.Reflection

end

/-! ## PrismatoidTurnedFan -/

/-!
A common tilted comparison for the fan carrying the hinge and the
other nearby fans in prescribed-base.tex. In the coordinates of the
travel frame the root tip is (v,0). The lid is reflected by d+r and
the supporting line is normal to n_d. The proof allows θ-d < 0 at the
initial fan, whose native prefix is empty. The actual projection is
along n_{-φ}, where φ = λ-d may have either sign.
-/

noncomputable section

namespace Prismatoid.TurnedFan

open Petals Real

variable {s : Finset ℝ} {ℓ γ : ℝ → ℝ} {θ d r j i φ u v x : ℝ} {b : Point}

structure Frame (s : Finset ℝ) (γ : ℝ → ℝ) (θ d r j : ℝ) : Prop where
  start : 0 ≤ θ
  ref : d < π/2
  near : θ-d < π/2
  edge : j ∈ s ∧ θ < j
  cone : ∀ i ∈ s, d ≤ i ∧ r ≤ i ∧ i ≤ 2*π+r
  before : ∀ i ∈ s, i ≤ θ → γ i = i
  arc : ∀ i ∈ s, θ < i → i ≤ j →
      θ-γ i < π/2 ∧ γ i-d ≤ π ∧ d+r ≤ i+γ i
  spread : ∀ i ∈ s, θ < i → i ≤ j →
    ∀ k ∈ s, θ < k → k ≤ j → γ i - γ k ≤ π/2

def prior (s : Finset ℝ) (ℓ : ℝ → ℝ) (θ d : ℝ) :=
  ∑ i ∈ s, if i ≤ θ then ℓ i * sin (i-d) else 0

def factor (θ d φ : ℝ) := cos (θ+φ) / cos (θ-d)

theorem Frame.cos_pos (f : Frame s γ θ d r j) : 0 < cos (θ-d) :=
  cos_pos_of_mem_Ioo ⟨by linarith [f.start,f.ref],f.near⟩

theorem root_term (f : Frame s γ θ d r j) (hl : 0 ≤ d+φ)
    (hm : θ+φ ≤ π/2) : factor θ d φ * cos d ≤ cos φ := by
  have h0 := sin_nonneg_of_nonneg_of_le_pi f.start
    (show θ ≤ π by linarith [f.ref,f.near])
  have hs := sin_nonneg_of_nonneg_of_le_pi hl
    (show d+φ ≤ π by linarith [f.ref,f.start])
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ f.cos_pos]
  rw [cos_add,cos_sub]
  rw [add_comm d φ,sin_add] at hs
  linarith only [mul_nonneg h0 hs]

theorem native_term (f : Frame s γ θ d r j) (hl : 0 ≤ d+φ)
    (hm : θ+φ ≤ π/2) (hd : d ≤ i) (hi : i ≤ θ) :
    factor θ d φ * sin (i-d) + sin (d+φ) ≤ sin (φ+i) := by
  have hy : 0 ≤ θ-i := sub_nonneg.mpr hi
  have hc := cos_le_cos_of_nonneg_of_le_pi hy (show θ-d ≤ π by linarith [f.near,pi_pos])
    (show θ-i ≤ θ-d by linarith)
  have hs := sin_nonneg_of_nonneg_of_le_pi hl (show d+φ ≤ π by linarith [pi_pos])
  rw [← le_sub_iff_add_le, factor,div_mul_eq_mul_div,div_le_iff₀ f.cos_pos]
  have hbase : sin (φ+i)*cos (θ-d) - cos (θ+φ)*sin (i-d) =
      sin (d+φ)*cos (θ-i) := by
    rw [sin_add,cos_sub,cos_add,sin_sub,sin_add,cos_sub]
    ring
  linarith only [hbase, mul_le_mul_of_nonneg_left hc hs]

/-- The conditions a given tilt must satisfy through the queried edge. -/
structure Tilt (s : Finset ℝ) (γ : ℝ → ℝ) (θ d r j φ x : ℝ) : Prop where
  lo : 0 ≤ d+φ
  hi : θ+φ < π/2
  reach : d+r+φ ≤ x
  start : θ < x
  stop : x ≤ j
  positive : ∀ i ∈ s, θ < i → i ≤ j → 0 ≤ φ+γ i ∧ φ+γ i ≤ π
  compare : ∀ i ∈ s, θ < i → i < d+r+φ → φ+γ i ≤ π/2

theorem projection_at_support (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (t : Tilt s γ θ d r j φ x) (z : ℝ) :
    nativeProjection s ℓ id (d+r+φ) z ≤ nativeProjection s ℓ id (d+r+φ) (d+r+φ) := by
  have hi (i) (hi : i ∈ s) (ha : i < d+r+φ) : d+r+φ-i ≤ π/2 := by
    by_cases h : i ≤ θ
    · linarith [(f.cone i hi).1, (f.cone i hi).2.1, t.hi]
    · have hu := (f.arc i hi (not_le.mp h) ((ha.trans_le t.reach).le.trans t.stop)).2.2
      linarith [t.compare i hi (not_le.mp h) ha]
  have hp := cap_comparison (ψ := fun i => -i) (φ := d+r+φ) c
    (ρ := d+r+φ) (x := d+r+φ)
    (fun i h => by simp only [id]; linarith [(f.cone i h).2.2,t.lo])
    le_rfl
    (fun i h h' => by
      change i < d+r+φ at h'
      exact ⟨by linarith,by linarith [pi_pos,hi i h h']⟩)
    (fun i h h' => by
      simp only [id,← sub_eq_add_neg]
      exact ⟨le_rfl,hi i h h'⟩) z
  simpa only [stripProjection,nativeProjection,sub_eq_add_neg,id] using hp

theorem term_comparison (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (t : Tilt s γ θ d r j φ x) (hi : i ∈ s) :
    factor θ d φ * (if i ≤ θ then ℓ i * sin (i-d) else 0) +
      (if i < d+r+φ then ℓ i * sin (d+r+φ-i) else 0) ≤
      if i < x then ℓ i * sin (φ+γ i) else 0 := by
  have hL := c.length i hi
  by_cases hu : i ≤ θ
  · have hh := f.cone i hi
    have hc := native_term f t.lo t.hi.le hh.1 hu
    rw [ite_eq_left hu,ite_eq_left (hu.trans_lt t.start), f.before i hi hu]
    have he := mul_le_mul_of_nonneg_left hc hL
    by_cases ha : i < d+r+φ
    · rw [ite_eq_left ha]
      have hs := sin_le_sin_of_le_of_le_pi_div_two
        (show -(π/2) ≤ d+r+φ-i by linarith [pi_pos])
        (show d+φ ≤ π/2 by linarith [hh.1,t.hi]) (by linarith [hh.2.1])
      linarith only [he,mul_le_mul_of_nonneg_left hs hL]
    · rw [ite_eq_right ha]
      have hs := sin_nonneg_of_nonneg_of_le_pi t.lo (by linarith [hh.1,t.hi,pi_pos])
      linarith only [he,mul_nonneg hL hs]
  rw [ite_eq_right hu,mul_zero,zero_add]
  by_cases ha : i < x
  · rw [ite_eq_left ha]
    have hij := ha.le.trans t.stop
    have hp := t.positive i hi (not_le.mp hu) hij
    by_cases hn : i < d+r+φ
    · rw [ite_eq_left hn]
      exact mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [pi_pos]) (t.compare i hi (not_le.mp hu) hn)
        (by linarith [(f.arc i hi (not_le.mp hu) hij).2.2])) hL
    · rw [ite_eq_right hn]
      exact mul_nonneg hL (sin_nonneg_of_nonneg_of_le_pi hp.1 hp.2)
  · rw [ite_eq_right ha,ite_eq_right (show ¬ i < d+r+φ from fun h => ha (h.trans_le t.reach))]

/-- Express the support hypothesis using the actual first endpoint. -/
theorem initial_projection (s : Finset ℝ) (ℓ : ℝ → ℝ) (θ d u : ℝ) :
    proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) =
    u*cos (θ-d) - prior s ℓ θ d := by
  rw [proj_plus,frame_proj,show d-θ = -(θ-d) by ring,cos_neg,zero_mul,add_zero]
  suffices proj d (Assembly.afterVertex s ℓ θ) = -prior s ℓ θ d by linarith
  induction s using Finset.induction_on with
  | empty => simp [proj,Assembly.afterVertex,prior]
  | @insert i s hi ih =>
    unfold Assembly.afterVertex prior at *
    rw [Finset.sum_insert hi,Finset.sum_insert hi,proj_plus,ih]
    by_cases h : i ≤ θ
    · rw [ite_eq_left h,ite_eq_left h,frame_proj,← neg_sub i d,sin_neg]
      ring
    · simp [h,proj]

theorem projection_bound (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (t : Tilt s γ θ d r j φ x) (hv : 0 ≤ v)
    (hm : proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) ≤ v * cos d) :
    LidBound s ℓ id γ θ (d+r) u v φ x := by
  have hc : 0 < factor θ d φ :=
    div_pos (cos_pos_of_mem_Ioo ⟨by linarith [t.lo,f.ref,f.start],t.hi⟩) f.cos_pos
  have ht : factor θ d φ * prior s ℓ θ d +
      nativeProjection s ℓ id (d+r+φ) (d+r+φ) ≤ stripProjection s ℓ id γ φ x := by
    unfold prior nativeProjection stripProjection
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ hi => term_comparison c f t hi
  have he : factor θ d φ * cos (θ-d) = cos (θ+φ) :=
    div_mul_cancel₀ _ f.cos_pos.ne'
  rw [initial_projection] at hm
  intro z
  linarith only [projection_at_support c f t z, ht, mul_le_mul_of_nonneg_left hm hc.le,
    mul_le_mul_of_nonneg_left (root_term f t.lo t.hi.le) hv,
    congrArg (fun y => u*y) he]

/-- No case split on the sign of the hinge rotation. Choose the least
developed angle up to the queried edge if it is below d. -/
theorem choose_tilt (f : Frame s γ θ d r j) :
    ∃ φ, Tilt s γ θ d r j φ j ∧
      (φ = -d ∨ ∃ k ∈ s, θ < k ∧ k ≤ j ∧ γ k = -φ ∧ Tilt s γ θ d r j φ k) := by
  let active := s.filter fun i => θ < i ∧ i ≤ j
  have mem (i) (hi : i ∈ s) (ha : θ < i) (he : i ≤ j) : i ∈ active :=
    Finset.mem_filter.mpr ⟨hi,ha,he⟩
  obtain ⟨hj,hθj⟩ := f.edge
  obtain ⟨k,hk,hm⟩ := Finset.exists_min_image active γ ⟨j,mem j hj hθj le_rfl⟩
  obtain ⟨hks,hkθ,hkj⟩ := Finset.mem_filter.mp hk
  rcases le_or_gt d (γ k) with hl | hl
  · refine ⟨-d,⟨by linarith,by linarith [f.near],by linarith [(f.cone j hj).2.1],
      hθj,le_rfl,?_,?_⟩,Or.inl rfl⟩
    · intro i hi hai hij
      exact ⟨by linarith [hm i (mem i hi hai hij)],
        by linarith [(f.arc i hi hai hij).2.1]⟩
    · intro i hi _ hr
      exfalso
      linarith [(f.cone i hi).2.1]
  · have hkturn := f.arc k hks hkθ hkj
    have ht (x) (ha : k ≤ x) (hb : x ≤ j) : Tilt s γ θ d r j (-γ k) x := by
      refine ⟨by linarith,by linarith [hkturn.1],by linarith [hkturn.2.2],
        hkθ.trans_le ha,hb,?_,?_⟩
      · intro i hi hai hij
        exact ⟨by linarith [hm i (mem i hi hai hij)],
          by linarith [f.spread i hi hai hij k hks hkθ hkj,pi_pos]⟩
      · intro i hi hai hlt
        have hij : i ≤ j := by linarith [hkturn.2.2]
        linarith [f.spread i hi hai hij k hks hkθ hkj]
    exact ⟨-γ k,ht j hkj le_rfl,Or.inr
      ⟨k,hks,hkθ,hkj,by simp,ht k le_rfl hkj⟩⟩

theorem hinge_line (c : Cap s ℓ id) (f : Frame s γ θ d r j) {z : Point}
    (hz : z ∈ lid s ℓ id (d+r) v) : v * cos d ≤ proj d z := by
  have hx : ∀ x, nativeProjection s ℓ id (d+r+(-d)) x ≤ 0 := by
    intro x
    have hp : nativeProjection s ℓ id (d+r+(-d)) x ≤
        stripProjection s ℓ id id 0 (d+r+(-d)) := by
      refine cap_comparison c ?_ le_rfl ?_ ?_ _
      · intro i hi
        simp only [id]
        linarith [(f.cone i hi).2.2]
      · intro i hi h
        exfalso
        simp only [id] at h
        linarith [(f.cone i hi).2.1]
      · intro i hi h
        exfalso
        simp only [id] at h
        linarith [(f.cone i hi).2.1]
    have he : stripProjection s ℓ id id 0 (d+r+(-d)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact ite_eq_right (show ¬ id i < d+r+(-d) by simp only [id]; linarith [(f.cone i hi).2.1])
    exact hp.trans_eq he
  simpa using lid_ge hx hz

/-- Nonoverlap of a closed fan triangle and the full reflected lid.
The common pivot lies strictly on the triangle side of the line. -/
theorem separates (c : Cap s ℓ id) (f : Frame s γ θ d r j) (hv : 0 ≤ v)
    (hm : proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) ≤ v * cos d)
    (hb : proj d b < v * cos d)
    (hrib : ∀ i ∈ s, θ < i → i ≤ j →
       proj (γ i) b < proj (γ i) (fanStart s ℓ id γ θ u i)) :
    ∃ φ, 0 < cos φ ∧ ∀ z ∈ lid s ℓ id (d+r) v,
      proj (-φ) b < proj (-φ) z ∧ ∀ y ∈ fanTriangle s ℓ id γ θ u j b,
        proj (-φ) y ≤ proj (-φ) z := by
  obtain ⟨φ,t,ht⟩ := choose_tilt f
  refine ⟨φ,cos_pos_of_mem_Ioo ⟨by linarith [t.lo,f.ref],by linarith [f.start,t.hi]⟩,?_⟩
  intro z hz
  have hj := start_below (projection_bound c f t hv hm) hz
  have hp : proj (-φ) b < proj (-φ) z := by
    rcases ht with he | ⟨i,hi,hθi,hij,hg,t'⟩
    · rw [he,neg_neg]
      exact hb.trans_le (hinge_line c f hz)
    · have hr := hrib i hi hθi hij
      rw [hg] at hr
      exact hr.trans_le (start_below (projection_bound c f t' hv hm) hz)
  refine ⟨hp,?_⟩
  intro y hy
  refine tri_le hy hj ?_ hp.le
  have hγ := t.positive j f.edge.1 f.edge.2 le_rfl
  rw [proj_plus,frame_tilt,zero_mul,zero_sub,add_comm (γ j) φ,id_eq]
  linarith only [hj,mul_nonneg (c.length j f.edge.1)
    (sin_nonneg_of_nonneg_of_le_pi hγ.1 hγ.2)]


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {f : Angles.Fan V}

/-- In the first alternative, every edge is within π/2 of the fan root.
In the second, every edge is within π/2 of the first upper event,
which may be more than π/2 from the root. -/
structure Path (s : Finset ℝ) (γ : ℝ → ℝ) (θ d r j : ℝ) (f : Angles.Fan V) : Prop where
  root : f.x 0 = θ
  start : 0 ≤ θ
  ref : d < π/2
  near : θ-d < π/2
  edge : j ∈ s ∧ θ < j
  cone : ∀ i ∈ s, d ≤ i ∧ r ≤ i ∧ i ≤ 2*π+r
  before : ∀ i ∈ s, i ≤ θ → γ i = i
  developed : ∀ i ∈ s, θ < i → i ≤ j →
    ∃ k : ℕ, 0 < k ∧ k ≤ f.n ∧ f.x k = i ∧ f.ψ k = γ i
  span : (d+r ≤ 2*θ ∧ j ≤ θ+π/2) ∨
    (θ = 0 ∧ 0 ≤ d ∧ f.x 1 = r ∧ f.ψ 1 = d ∧ j ≤ r+π/2)

theorem Path.angles (p : Path s γ θ d r j f)
    (hi : i ∈ s) (ha : θ < i) (hb : i ≤ j) :
    θ-γ i < π/2 ∧ γ i-d ≤ π ∧ d+r ≤ i+γ i := by
  obtain ⟨k,h0,hk,hx,he⟩ := p.developed i hi ha hb
  rcases p.span with ⟨hs,hn⟩ | ⟨ht,hd,hr,hψ,hj⟩
  · obtain ⟨h₁,h₂⟩ := f.contraction h0 hk
    rw [f.root,p.root,hx,he] at h₁ h₂
    exact ⟨by linarith,by linarith [p.near],by linarith⟩
  · rcases Nat.eq_or_lt_of_le (show 1 ≤ k from h0) with h | h
    · rw [h,he] at hψ
      rw [h,hx] at hr
      exact ⟨by linarith [pi_pos],by linarith [pi_pos],by linarith⟩
    obtain ⟨h₁,h₂⟩ := f.contraction h hk
    rw [hψ,hr,hx,he] at h₁ h₂
    exact ⟨by linarith,by linarith [pi_pos],by linarith⟩

theorem Path.width (p : Path s γ θ d r j f) (hi : i ∈ s) (ha : θ < i) :
    j-i ≤ π/2 := by
  rcases p.span with h | h
  · linarith [h.2]
  · linarith [h.2.2.2.2,(p.cone i hi).2.1]

theorem Path.frame (p : Path s γ θ d r j f) : Frame s γ θ d r j := by
  refine ⟨p.start,p.ref,p.near,p.edge,p.cone,p.before,fun _ => p.angles,?_⟩
  intro i hi ha hb z hz hc hd
  obtain ⟨k,_,hk,hx,he⟩ := p.developed i hi ha hb
  obtain ⟨m,_,hm,hy,hg⟩ := p.developed z hz hc hd
  rcases lt_trichotomy k m with h | h | h
  · linarith [(f.contraction h hm).1,p.width hi ha]
  · rw [h] at he
    linarith [pi_pos]
  · linarith [(f.contraction h hk).2,p.width hz hc]

theorem path_separator {h : ℝ} {g : ℝ → ℝ} (hh : 0 < h)
    (c : Cap s ℓ id) (p : Path s γ θ d r j f)
    (hm : proj d (Assembly.afterVertex s ℓ θ + frame θ (U h (-g θ)) 0)
      ≤ U h (-g 0) * cos d)
    (hb : proj d b < U h (-g 0) * cos d)
    (hrib : ∀ k ∈ s, θ < k → k ≤ j → ∃ q : ℝ,
      fanStart s ℓ id γ θ (U h (-g θ)) k = b + frame (γ k) (√(h^2+g k^2)) q) :
    ∃ φ, 0 < cos φ ∧ ∀ z ∈ lid s ℓ id (d+r) (U h (-g 0)),
      proj (-φ) b < proj (-φ) z ∧ ∀ y ∈ fanTriangle s ℓ id γ θ (U h (-g θ)) j b,
        proj (-φ) y ≤ proj (-φ) z := by
  apply separates c p.frame (offset_pos hh _).le hm hb
  intro k hk hl hr
  obtain ⟨q,hq⟩ := hrib k hk hl hr
  rw [hq,proj_plus,Assembly.proj_own]
  exact lt_add_of_pos_right _ (Real.sqrt_pos.mpr (by positivity))


end Prismatoid.TurnedFan

end

/-! ## PrismatoidContacts -/

/-!
Boundary contacts with the actual lid hinge. The developed cap is the
convex hull of its reflected vertices. Equality with a tilted support
value will force membership in the exposed face of the lid at its
physical hinge normal, even when the tilted direction is an edge normal.
-/

noncomputable section

namespace Prismatoid.Contacts

open Petals TurnedFan Real

variable {s : Finset ℝ} {ℓ γ : ℝ → ℝ} {θ d r j i φ u v x η ρ : ℝ} {b z : Point}

theorem force_term {f g : ℝ → ℝ} (h : ∀ i ∈ s, f i ≤ g i)
    (he : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i) (hi : i ∈ s) : f i = g i := by
  refine (h i hi).eq_or_lt.resolve_right ?_
  intro hh
  exact (Finset.sum_lt_sum h ⟨i,hi,hh⟩).not_ge he

theorem exposed_hull {A : Set Point} {t T D : ℝ} (hz : z ∈ convexHull ℝ A)
    (h : ∀ y ∈ A, T ≤ proj t y ∧ (proj t y ≤ T → proj d y = D))
    (he : proj t z ≤ T) : proj d z = D := by
  suffices convexHull ℝ A ⊆ {y | T ≤ proj t y ∧ (proj t y ≤ T → proj d y = D)} from
    (this hz).2 he
  apply convexHull_min (fun _ hy => h _ hy)
  intro p hp q hq a b ha hb hab
  change T ≤ proj t p ∧ (proj t p ≤ T → proj d p = D) at hp
  change T ≤ proj t q ∧ (proj t q ≤ T → proj d q = D) at hq
  change T ≤ proj t (a • p + b • q) ∧
    (proj t (a • p + b • q) ≤ T → proj d (a • p + b • q) = D)
  rw [proj_linear,proj_linear]
  have heq : a*T+b*T = T := by rw [← add_mul,hab,one_mul]
  have h₁ := mul_le_mul_of_nonneg_left hp.1 ha
  have h₂ := mul_le_mul_of_nonneg_left hq.1 hb
  refine ⟨by linarith only [h₁,h₂,heq],?_⟩
  intro he'
  have hap : a*proj d p = a*D := by
    rcases ha.eq_or_lt with h | h
    · simp [← h]
    rw [hp.2 (le_of_mul_le_mul_left (by linarith only [he',heq,h₂]) h)]
  have hbq : b*proj d q = b*D := by
    rcases hb.eq_or_lt with h | h
    · simp [← h]
    rw [hq.2 (le_of_mul_le_mul_left (by linarith only [he',heq,h₁]) h)]
  rw [hap,hbq,← add_mul,hab,one_mul]

/-- When every contributing edge is parallel to the hinge, an exposed
vertex projects to the hinge line. The second branch uses the closed
polygon in reverse order to include the angular wraparound. -/
theorem exposed_vertex (c : Cap s ℓ id) (hl : ∀ a ∈ s, 0 < ℓ a)
    (ha : ∀ a ∈ s, ρ-a ≤ π ∧ a ≤ 2*π+ρ)
    (hp : ∀ a ∈ s, a ≤ ρ → sin (η-a) = 0)
    (hw : ∀ a ∈ s, a = 2*π+ρ → sin (η-a) = 0)
    (hx : nativeProjection s ℓ id ρ ρ ≤ nativeProjection s ℓ id ρ x) :
    nativeProjection s ℓ id η x = 0 := by
  simp only [nativeProjection,id] at hx ⊢
  by_cases hm : x ≤ π+ρ
  · have hterm (a) (he : a ∈ s) :
        (if a < x then ℓ a * sin (ρ-a) else 0) ≤
        (if a < ρ then ℓ a * sin (ρ-a) else 0) := by
      by_cases h : a < ρ
      · rw [ite_eq_left h]
        split
        · exact le_rfl
        · exact mul_nonneg (c.length a he)
            (sin_nonneg_of_nonneg_of_le_pi (by linarith) (ha a he).1)
      rw [ite_eq_right h]
      split
      · next h' =>
        rw [← neg_sub a ρ,sin_neg]
        exact mul_nonpos_of_nonneg_of_nonpos (c.length a he)
          (neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
      · exact le_rfl
    apply Finset.sum_eq_zero
    intro a he
    split
    · next h =>
      rcases le_or_gt a ρ with he' | he'
      · rw [hp a he he',mul_zero]
      have hf := force_term hterm hx he
      rw [ite_eq_left h,ite_eq_right (not_lt.mpr he'.le),← neg_sub a ρ,sin_neg,mul_neg] at hf
      have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr he') (by linarith)
      linarith only [hf,mul_pos (hl a he) hs]
    · exact rfl
  · have hfull := c.closedProjection ρ
    simp only [id] at hfull
    have hterm (a) (he : a ∈ s) :
        (if a < x then ℓ a * sin (ρ-a) else 0) ≤ ℓ a * sin (ρ-a) := by
      split
      · exact le_rfl
      · next h =>
        rw [← sin_add_two_pi (ρ-a)]
        exact mul_nonneg (c.length a he)
          (sin_nonneg_of_nonneg_of_le_pi (by linarith [(ha a he).2]) (by linarith))
    have hpref : (∑ a ∈ s, ℓ a * sin (ρ-a)) ≤
        ∑ a ∈ s, if a < x then ℓ a * sin (ρ-a) else 0 := by
      rw [hfull]
      refine le_trans ?_ hx
      apply Finset.sum_nonneg
      intro a he
      split
      · next h =>
        exact mul_nonneg (c.length a he)
          (sin_nonneg_of_nonneg_of_le_pi (by linarith) (ha a he).1)
      · exact le_rfl
    have hη := c.closedProjection η
    simp only [id] at hη
    refine Eq.trans ?_ hη
    apply Finset.sum_congr rfl
    intro a he
    split
    · exact rfl
    · next h =>
      rcases (ha a he).2.eq_or_lt with he' | he'
      · rw [hw a he he',mul_zero]
      have hf := force_term hterm hpref he
      rw [ite_eq_right h,← sin_add_two_pi (ρ-a)] at hf
      have hs := sin_pos_of_pos_of_lt_pi (show 0 < ρ-a+2*π by linarith) (by linarith)
      linarith only [hf,mul_pos (hl a he) hs]

theorem reflected_vertex (ℓ : ℝ → ℝ) (s : Finset ℝ) (d r η v x : ℝ) :
    proj (d+r-η) (reflect (d+r) v (chain s ℓ id id x)) =
      v*cos (d+r-η) - nativeProjection s ℓ id η x := by
  have he := reflected_proj (-(d+r-η)) (d+r) v (chain s ℓ id id x)
  rw [neg_neg,cos_neg,show d+r+ -(d+r-η) = η by ring,proj_chain] at he
  exact he

theorem on_hinge (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (t : Tilt s γ θ d r j φ j) (hl : ∀ a ∈ s, 0 < ℓ a)
    (hp : ∀ a ∈ s, a ≤ d+r+φ → sin (η-a) = 0)
    (hw : ∀ a ∈ s, a = 2*π+r → sin (η-a) = 0)
    (hz : z ∈ lid s ℓ id (d+r) v)
    (he : proj (-φ) z ≤ v * cos φ - nativeProjection s ℓ id (d+r+φ) (d+r+φ)) :
    proj (d+r-η) z = v * cos (d+r-η) := by
  refine exposed_hull hz ?_ he
  rintro _ ⟨x,rfl⟩
  rw [reflected_proj,proj_chain,reflected_vertex]
  change v*cos φ-nativeProjection s ℓ id (d+r+φ) (d+r+φ) ≤
      v*cos φ-nativeProjection s ℓ id (d+r+φ) x ∧
    (v*cos φ-nativeProjection s ℓ id (d+r+φ) x ≤
      v*cos φ-nativeProjection s ℓ id (d+r+φ) (d+r+φ) →
      v*cos (d+r-η)-nativeProjection s ℓ id η x = v*cos (d+r-η))
  refine ⟨sub_le_sub_left (projection_at_support c f t x) _,?_⟩
  intro hx
  have hv : nativeProjection s ℓ id η x = 0 := by
    refine exposed_vertex (ρ := d+r+φ) c hl ?_ hp ?_ (by linarith only [hx])
    · intro a ha
      obtain ⟨_,hlo,hhi⟩ := f.cone a ha
      exact ⟨by linarith [f.start,f.ref,t.hi],by linarith [t.lo]⟩
    · intro a ha h
      exact hw a ha (by linarith [(f.cone a ha).2.2,t.lo])
  rw [hv,sub_zero]

/-- Contact forces the initial tip to be tight on the reference line
and forces equality on every charged edge. -/
theorem saturated (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (t : Tilt s γ θ d r j φ j) (hv : 0 ≤ v)
    (hm : proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) ≤ v * cos d)
    (hz : z ∈ lid s ℓ id (d+r) v)
    (hcontact : proj (-φ) z ≤ proj (-φ) (fanStart s ℓ id γ θ u j)) :
    proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) = v * cos d ∧
    proj (-φ) z ≤ v * cos φ - nativeProjection s ℓ id (d+r+φ) (d+r+φ) ∧
    (∀ i ∈ s, θ < i → i < j →
      (if i < d+r+φ then ℓ i * sin (d+r+φ-i) else 0) = ℓ i * sin (φ+γ i)) := by
  have hc : 0 < factor θ d φ :=
    div_pos (cos_pos_of_mem_Ioo ⟨by linarith [t.lo,f.ref,f.start],t.hi⟩) f.cos_pos
  have ht : factor θ d φ * prior s ℓ θ d +
      nativeProjection s ℓ id (d+r+φ) (d+r+φ) ≤ stripProjection s ℓ id γ φ j := by
    unfold prior nativeProjection stripProjection
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ hi => term_comparison c f t hi
  have he : factor θ d φ * cos (θ-d) = cos (θ+φ) :=
    div_mul_cancel₀ _ f.cos_pos.ne'
  have hu := mul_le_mul_of_nonneg_left (root_term f t.lo t.hi.le) hv
  have hcost := congrArg (fun y => u*y) he
  have hz' := lid_ge (projection_at_support c f t) hz
  unfold fanStart at hcontact
  rw [proj_plus,loss_chain,frame_tilt,zero_mul,sub_zero] at hcontact
  rw [initial_projection] at hm ⊢
  have hb := mul_le_mul_of_nonneg_left hm hc.le
  refine ⟨le_antisymm hm ?_,by linarith only [hcontact, ht, hb, hu,hcost],?_⟩
  · apply le_of_mul_le_mul_left _ hc
    linarith only [hcontact, ht, hu, hcost, hz']
  · intro i hi hs hi'
    have hrev : stripProjection s ℓ id γ φ j ≤ factor θ d φ * prior s ℓ θ d +
        nativeProjection s ℓ id (d+r+φ) (d+r+φ) := by
      linarith only [hcontact, hb, hu, hcost, hz']
    unfold prior nativeProjection stripProjection at hrev
    rw [Finset.mul_sum,← Finset.sum_add_distrib] at hrev
    have hforce := force_term (fun _ h => term_comparison c f t h) hrev hi
    simpa only [ite_eq_right (not_le.mpr hs),ite_eq_left hi',mul_zero,zero_add] using hforce


/-- The hinge is the only edge allowed at the support directions of
the initial vertex. Every nonhinge developed edge turns strictly away
in the sum of the original and developed angles. -/
structure Hinge (s : Finset ℝ) (γ : ℝ → ℝ) (d r j η : ℝ) : Prop where
  low : ∀ a ∈ s, a = r → sin (η-a) = 0
  high : ∀ a ∈ s, a = 2*π+r → sin (η-a) = 0
  strict : ∀ a ∈ s, a ≤ j → a+γ a = d+r → sin (η-a) = 0

theorem force_parallel (f : Frame s γ θ d r j) (h : Hinge s γ d r j η)
    (hθ : θ = 0)
    (hl : ∀ a ∈ s, 0 < a ∧ 0 < ℓ a)
    (ht : φ = -d ∨ ∃ k ∈ s, θ < k ∧ k ≤ j ∧ γ k = -φ ∧ Tilt s γ θ d r j φ k)
    (he : ∀ a ∈ s, θ < a → a < j →
      (if a < d+r+φ then ℓ a * sin (d+r+φ-a) else 0) = ℓ a * sin (φ+γ a)) :
    ∀ a ∈ s, a ≤ d+r+φ → sin (η-a) = 0 := by
  intro a ha hh
  rcases ht with hh' | ⟨k,hk,hk',hkj,hγ,tk⟩
  · exact h.low a ha (by linarith [(f.cone a ha).2.1])
  have hpos : θ < a := hθ.symm ▸ (hl a ha).1
  have hak := hh.trans tk.reach
  have haj := hak.trans hkj
  rcases (f.arc a ha hpos haj).2.2.eq_or_lt with e | e
  · exact h.strict a ha haj e.symm
  have hak' : a < k := hak.lt_of_ne fun h => by rw [h] at e; linarith [tk.reach]
  have hQ : φ+γ a ≤ π/2 := by
    linarith [f.spread a ha hpos haj k hk hk' hkj]
  have hs := sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π/2) ≤ d+r+φ-a by linarith [pi_pos]) hQ (by linarith)
  have hforce := he a ha hpos (hak'.trans_le hkj)
  have hstrict := mul_lt_mul_of_pos_left hs (hl a ha).2
  rcases hh.eq_or_lt with e' | e'
  · rw [ite_eq_right (not_lt.mpr e'.ge)] at hforce
    rw [show d+r+φ-a = 0 by linarith, sin_zero, mul_zero] at hstrict
    exact False.elim (hstrict.ne hforce)
  · rw [ite_eq_left e'] at hforce
    exact False.elim (hstrict.ne hforce)

/-- A point shared by the two closed sets is on the lid hinge, and
the fan itself must have started at the selected root. The result
covers the case when the tilted separator has a different normal
from the physical hinge. -/
theorem fan_contact (c : Cap s ℓ id) (f : Frame s γ θ d r j)
    (h : Hinge s γ d r j η) (hl : ∀ a ∈ s, 0 < a ∧ 0 < ℓ a)
    (hv : 0 ≤ v)
    (hm : proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) ≤ v * cos d)
    (htight : proj d (Assembly.afterVertex s ℓ θ + frame θ u 0) = v * cos d → θ = 0)
    (hb : proj d b < v * cos d)
    (hrib : ∀ a ∈ s, θ < a → a ≤ j →
       proj (γ a) b < proj (γ a) (fanStart s ℓ id γ θ u a))
    (hz : z ∈ lid s ℓ id (d+r) v) (hy : z ∈ fanTriangle s ℓ id γ θ u j b) :
    θ = 0 ∧ proj (d+r-η) z = v * cos (d+r-η) := by
  obtain ⟨φ,t,ht⟩ := choose_tilt f
  have hp : proj (-φ) b < proj (-φ) z := by
    rcases ht with he | ⟨a,ha,hθa,haj,hg,t'⟩
    · rw [he,neg_neg]
      exact hb.trans_le (hinge_line c f hz)
    · have hr := hrib a ha hθa haj
      rw [hg] at hr
      exact hr.trans_le (start_below (projection_bound c f t' hv hm) hz)
  have he : proj (-φ) z ≤ proj (-φ) (fanStart s ℓ id γ θ u j) := by
    by_contra! hf
    apply lt_irrefl (proj (-φ) z)
    refine tri_lt hy hf ?_ hp
    have hγ := t.positive j f.edge.1 f.edge.2 le_rfl
    rw [proj_plus,frame_tilt,zero_mul,zero_sub,add_comm (γ j) φ,id_eq]
    linarith only [hf,mul_nonneg (c.length j f.edge.1)
      (sin_nonneg_of_nonneg_of_le_pi hγ.1 hγ.2)]
  obtain ⟨h₁,h₂,h₃⟩ := saturated c f t hv hm hz he
  have hu := htight h₁
  have ha := force_parallel f h hu hl ht h₃
  exact ⟨hu,on_hinge c f t (fun a hh => (hl a hh).2) ha h.high hz h₂⟩


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {F : Angles.Fan V}

/-- The sum of original and developed angles increases strictly
after the hinge. When a native edge is first, contraction from
the root gives the same strict bound. -/
theorem only_first {k : ℕ} (h : 0 < k) (ha : k ≤ F.n)
    (hr : F.x 0 = θ)
    (hstep : d+r ≤ 2*θ ∨ (d+r = F.x 1+F.ψ 1 ∧ F.x 1 = η))
    (he : F.x k+F.ψ k = d+r) : F.x k = η := by
  rcases hstep with hs | hs
  · have ht := (F.contraction h ha).1
    rw [F.root,hr] at ht
    linarith
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k from h) with h₁ | h₁
  · rw [← h₁,hs.2]
  · linarith [(F.contraction h₁ ha).1,hs.1]

theorem positive_hinge (p : TurnedFan.Path s γ θ d r j F) : Hinge s γ d r j r := by
  refine ⟨fun _ _ h => by rw [h,sub_self,sin_zero],?_,?_⟩
  · intro a _ ha
    rw [ha,show r-(2*π+r) = -(2*π) by ring,sin_neg,sin_two_pi,neg_zero]
  · intro a ha haj he
    suffices a = r by rw [this,sub_self,sin_zero]
    rcases le_or_gt a θ with hn | hn
    · rw [p.before a ha hn] at he
      linarith [(p.cone a ha).1,(p.cone a ha).2.1]
    obtain ⟨k,h0,hk,hx,hψ⟩ := p.developed a ha hn haj
    rw [← hx]
    apply only_first (d := d) (r := r) h0 hk p.root _ (by rw [hx,hψ,he])
    rcases p.span with h | h
    · exact Or.inl h.1
    · exact Or.inr ⟨by rw [h.2.2.1,h.2.2.2.1,add_comm],h.2.2.1⟩

/-- Forward and reverse walks when the reference direction is the
native root normal. This includes the exceptional large negative turn. -/
theorem original_frame (c : Cap s ℓ id) (p : Assembly.Prefix s γ θ r j F) :
    Frame s γ θ 0 r j := by
  refine ⟨p.near.1,by linarith [pi_pos],by simpa using p.near.2,
    ⟨p.edge.1,p.edge.2.1⟩,fun i hi => ⟨(c.angle i hi).1,p.cone i hi⟩,p.before,?_,?_⟩
  · intro a ha hn hj
    obtain ⟨h₀,h₁,h₂⟩ := p.angle_bounds ha hn hj
    exact ⟨by linarith [p.edge.2.2],by linarith [p.edge.2.2,p.near.2],by linarith⟩
  · intro a ha hn hj y hy hm hyj
    exact (p.spread ha hn hj hy hm hyj).le

theorem original_hinge (c : Cap s ℓ id) (p : Assembly.Prefix s γ θ r j F)
    (hl : ∀ a ∈ s, 0 < a)
    (hcap : ∀ a ∈ s, η ≤ a ∧ a ≤ 2*π+η)
    (hs : (0 < r ∧ r ≤ η) ∨ (η ≤ r ∧ r ≤ 0))
    (hfirst : 2*θ < r → F.x 1 = η) : Hinge s γ 0 r j η := by
  refine ⟨?_,?_,?_⟩
  · intro a ha h
    have he : a = η := by
      rcases hs with hs | hs
      · linarith [(hcap a ha).1,hs.2]
      · linarith [hl a ha,hs.2]
    rw [he,sub_self,sin_zero]
  · intro a ha h
    have he : a = 2*π+η := by
      rcases hs with hs | hs
      · have hc : a ≤ 2*π := (c.angle a ha).2
        linarith [hs.1]
      · linarith [(hcap a ha).2,hs.1]
    rw [he,show η-(2*π+η) = -(2*π) by ring,sin_neg,sin_two_pi,neg_zero]
  · intro a ha haj he
    suffices a = η by rw [this,sub_self,sin_zero]
    rcases le_or_gt a θ with hn | hn
    · rw [p.before a ha hn] at he
      linarith [(p.cone a ha).1,hl a ha]
    obtain ⟨k,h0,hk,hx,hψ⟩ := p.developed a ha hn haj
    rw [← hx]
    apply only_first (d := 0) (r := r) h0 hk p.root _ (by rw [hx,hψ,he])
    rcases le_or_gt r (2*θ) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by simpa using p.hinge.resolve_left (not_le.mpr h),hfirst h⟩

theorem root_projection {h a A : ℝ} (hh : 0 < h) (ha : a ≤ A)
    (c : Cap s ℓ id) (p : Assembly.Prefix s γ θ r j F) :
    proj 0 (Assembly.afterVertex s ℓ θ + frame θ (U h a) 0) ≤ U h A * cos 0 ∧
    (proj 0 (Assembly.afterVertex s ℓ θ + frame θ (U h a) 0) = U h A * cos 0 → θ = 0) := by
  have hπ : θ ≤ π := by linarith [p.near.2,pi_pos]
  have hn := Assembly.native_x c hπ
  have ho := (mul_le_of_le_one_right (offset_pos hh a).le (cos_le_one θ)).trans (offset_mono hh ha)
  rw [proj_plus,frame_proj,zero_sub,cos_neg,zero_mul,add_zero,cos_zero,mul_one]
  have he : proj 0 (Assembly.afterVertex s ℓ θ) = (Assembly.afterVertex s ℓ θ).1 := by
    simp [proj]
  rw [he]
  refine ⟨by linarith only [hn,ho],?_⟩
  intro eq
  rcases p.near.1.eq_or_lt with h | h
  · exact h.symm
  · have hlt := mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ h)
      (offset_pos hh a)
    rw [cos_zero] at hlt
    linarith only [eq,hn,hlt,offset_mono hh ha]


end Prismatoid.Contacts

end

/-! ## PrismatoidFanLid -/

/-!
The developed fan triangles of the arc test, compared to the
reflected polygon. The angular bounds, the root projection for a
nonpositive turn and the pivot-altitude tests are derived here.
-/

noncomputable section

namespace Prismatoid.FanChain.Fan

open Set Real Petals Sectors ArcTest FanMotion Coordinates
open TurnedFan Contacts

variable {f : Fan} {h x y r d η v : ℝ} {p : Point}

/-- In the travel frame d is the reference normal, η is the original
hinge normal and d+r is the reflection parameter. The first alternative
for span covers ordinary fans away from the hinge. The second covers
the initial fan, including either sign of the turn. -/
structure Near (f : Fan) (h d r η : ℝ) : Prop where
  reference : d < π/2
  near : f.L-d < π/2
  cone : ∀ i ∈ f.s, d ≤ i ∧ η ≤ i ∧ i ≤ 2*π+η
  side : (0 < r ∧ r ≤ η) ∨ (η ≤ r ∧ r ≤ 0)
  span :
    (d+r ≤ 2*f.L ∧ ∀ i, f.takes i → i-f.L ≤ π/2) ∨
    (f.L = 0 ∧ f.takes η ∧ d+r = η+angleAt h f.upper f.L η ∧
      ((∀ i, f.takes i → i ≤ π/2) ∨
       (0 ≤ d ∧ d = angleAt h f.upper f.L η ∧ ∀ i, f.takes i → i-η ≤ π/2)))

theorem Near.bounds (n : Near f h d r η) (hi : x ∈ f.s) :
    d ≤ x ∧ r ≤ x ∧ x ≤ 2*π+r := by
  obtain ⟨hu,hv,hw⟩ := n.cone x hi
  have h₁ : x ≤ 2*π := (f.cap.cap.angle _ hi).2
  have h₂ := (f.cap.strict _ hi).1
  rcases n.side with hs | hs
  · exact ⟨hu,hs.2.trans hv,by linarith [hs.1]⟩
  · exact ⟨hu,by linarith [hs.2],by linarith [hs.1]⟩

theorem Near.low (n : Near f h d r η) (hi : x ∈ f.s)
    (he : x = r) : sin (η-x) = 0 := by
  have e : η = x := by
    rcases n.side with hs | hs
    · linarith [(n.cone _ hi).2.1,hs.2]
    · linarith [(f.cap.strict _ hi).1,hs.2]
  rw [e,sub_self,sin_zero]

theorem Near.high (n : Near f h d r η) (hi : x ∈ f.s)
    (he : x = 2*π+r) : sin (η-x) = 0 := by
  have e : x = 2*π+η := by
    rcases n.side with hs | hs
    · have h₁ : x ≤ 2*π := (f.cap.cap.angle _ hi).2
      linarith [hs.1]
    · linarith [(n.cone _ hi).2.2,hs.1]
  rw [e,show η-(2*π+η) = -(2*π) by ring,sin_neg,sin_two_pi,neg_zero]

theorem Near.fits (hh : 0 < h) (n : Near f h d r η) : f.fits h := by
  rcases n.span with hs | ⟨hl,_,_,hs | ⟨hd,he,hw⟩⟩
  · exact f.short hh hs.2
  · exact f.short hh (fun i hi => by linarith [hs _ hi])
  · exact f.special hh (x := η) (by linarith) (by linarith [n.reference])
      (fun i hi => (n.cone i hi.1).2.1) hw

theorem Near.width (n : Near f h d r η) (hx : f.takes x) (hy : f.takes y) : x-y ≤ π/2 := by
  rcases n.span with hs | ⟨hl,_,_,hs | ⟨_,_,hw⟩⟩
  · linarith [hs.2 _ hx,hy.2.1]
  · linarith [hs _ hx,hy.2.1]
  · linarith [hw _ hx,(n.cone _ hy.1).2.1]

theorem Near.arc (hh : 0 < h) (n : Near f h d r η) (hx : f.takes x) :
    f.L-f.γ h x < π/2 ∧ f.γ h x-d ≤ π ∧ d+r ≤ x+f.γ h x ∧
    (d+r = x+f.γ h x → x = η) := by
  rw [γ,ite_eq_right (not_le.mpr hx.2.1)]
  obtain ⟨h₁,h₂⟩ := angle_root_bounds hh f.compact hx.2.1
  rcases n.span with hs | ⟨hl,_,he,hw⟩
  · have hb := hs.2 _ hx
    exact ⟨by linarith,by linarith [n.near],by linarith [hs.1],by intro; linarith [hs.1]⟩
  have h₃ : d+r ≤ x+angleAt h f.upper f.L x ∧ (d+r = x+angleAt h f.upper f.L x → x = η) := by
    rcases (n.cone _ hx.1).2.1.eq_or_lt with e | e
    · rw [e] at he
      exact ⟨he.le,fun _ => e.symm⟩
    · have ht := (contraction hh f.compact f.L e).1
      exact ⟨by linarith, by intro; linarith⟩
  refine ⟨?_,?_,h₃⟩
  · rcases hw with hw | ⟨hd,hd',hw⟩
    · linarith [hw _ hx]
    rcases (n.cone _ hx.1).2.1.eq_or_lt with e | e
    · rw [e] at hd'
      linarith [pi_pos]
    · linarith [hw _ hx,(contraction hh f.compact f.L e).1]
  · rcases hw with hw | ⟨hd,hd',hw⟩
    · linarith [hw _ hx,n.near]
    rcases (n.cone _ hx.1).2.1.eq_or_lt with e | e
    · rw [e] at hd'
      linarith [pi_pos]
    · linarith [hw _ hx,(contraction hh f.compact f.L e).2,pi_pos]

theorem Near.frame (hh : 0 < h) (n : Near f h d r η) (hx : f.takes x) :
    Frame f.s (f.γ h) f.L d r x := by
  refine ⟨f.start,n.reference,n.near,⟨hx.1,hx.2.1⟩,
    fun _ hi => n.bounds hi,fun i _ hi => by simp [γ,hi],?_,?_⟩
  · intro i hi hli hix
    obtain ⟨h₁,h₂,h₃,_⟩ := n.arc hh (f.prior_arc hx hi hli hix)
    exact ⟨h₁,h₂,h₃⟩
  · intro i hi hli hix k hk hlk hkx
    have ht := f.prior_arc hx hi hli hix
    have hu := f.prior_arc hx hk hlk hkx
    rw [γ,γ,ite_eq_right (not_le.mpr hli),ite_eq_right (not_le.mpr hlk)]
    rcases lt_trichotomy i k with h | h | h
    · linarith [n.width hu ht,(contraction hh f.compact f.L h).1]
    · rw [h,sub_self]; linarith [pi_pos]
    · exact (contraction hh f.compact f.L h).2.le.trans (n.width ht hu)

theorem Near.hinge (hh : 0 < h) (n : Near f h d r η) (hx : f.takes x) :
    Hinge f.s (f.γ h) d r x η := by
  refine ⟨fun _ hi => n.low hi,fun _ hi => n.high hi,?_⟩
  intro i hi hix he
  rcases le_or_gt i f.L with h | h
  · rw [γ,ite_eq_left h] at he
    obtain ⟨hd,hr,_⟩ := n.bounds hi
    exact n.low hi (by linarith)
  · have h' := (n.arc hh (f.prior_arc hx hi h hix)).2.2.2 he.symm
    rw [h',sub_self,sin_zero]

/-- The two scalar bounds required from the base and its native face. -/
structure Below (f : Fan) (h d v : ℝ) : Prop where
  offset : 0 < v
  pivot : proj d f.b < v*cos d
  tip : proj d (f.attached h) ≤ v*cos d
  tight : proj d (f.attached h) = v*cos d → f.L = 0

theorem attached_eq (f : Fan) (h : ℝ) :
    f.attached h = Assembly.afterVertex f.s f.ℓ f.L + frame f.L (f.u h) 0 := by
  unfold attached tip u
  rw [← add_assoc]
  simp [initial,z]

theorem Below.native (hh : 0 < h) (hl : f.L < π/2)
    {G : ℝ} (hg : G ≤ proj f.L f.initial) (hb : proj 0 f.b ≤ -G) :
    Below f h 0 (Development.offset h G) := by
  have h₁ := Development.offset_pos hh G
  have h₂ : f.u h ≤ Development.offset h G := (Development.offset_anti hh).antitone hg
  have h₃ : 0 < f.u h := Development.offset_pos hh _
  have h₄ : proj 0 (Assembly.afterVertex f.s f.ℓ f.L) ≤ 0 := by
    simpa [proj] using Assembly.native_x f.cap.cap (show f.L ≤ π by linarith [pi_pos])
  have h₅ := (mul_le_of_le_one_right h₃.le (cos_le_one f.L)).trans h₂
  constructor
  · exact h₁
  · rw [cos_zero,mul_one,Development.offset]
    linarith only [hb,Development.H_pos hh G]
  · rw [attached_eq,proj_plus,proj_frame,sub_zero,cos_zero,mul_one]
    linarith
  · rw [attached_eq,proj_plus,proj_frame,sub_zero,cos_zero,mul_one]
    intro e
    rcases f.start.eq_or_lt with h | h
    · exact h.symm
    · have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl (show f.L ≤ π by linarith [pi_pos]) h
      rw [cos_zero] at hc
      linarith only [h₂,h₄,e,mul_lt_mul_of_pos_left hc h₃]

theorem Near.separates (hh : 0 < h) (n : Near f h d r η) (hb : Below f h d v)
    (hx : f.takes x) :
    Clears (f.triangleAt h x) (lid f.s f.ℓ id (d+r) v) := by
  have ho := hb.tip
  rw [attached_eq] at ho
  obtain ⟨φ,hc,hs⟩ := TurnedFan.separates f.cap.cap (n.frame hh hx)
    hb.offset.le ho hb.pivot (fun _ hi hl hr => f.start_above_pivot hh (f.prior_arc hx hi hl hr))
  exact ⟨φ,hc,fun y hy z hz => (hs z hz).2 y hy⟩

theorem Near.line (hh : 0 < h) (n : Near f h d r η) (hb : Below f h d v)
    (hx : f.takes x) {a : ℝ} (hi : Hinge f.s (f.γ h) d r x a)
    (hp : p ∈ f.triangleAt h x) (hz : p ∈ lid f.s f.ℓ id (d+r) v) :
    f.L = 0 ∧ proj (d+r-a) p = v*cos (d+r-a) := by
  have ho := hb.tip
  have he := hb.tight
  rw [attached_eq] at ho he
  exact fan_contact f.cap.cap (n.frame hh hx) hi f.cap.strict hb.offset.le ho he hb.pivot
    (fun _ ha hl hr => f.start_above_pivot hh (f.prior_arc hx ha hl hr)) hz hp

def lifted (η : ℝ) := if 0 < η then η else 2*π+η

/-- Equality in the comparison confines the contact to the actual
hinge segment of the reflected lid. -/
theorem Near.contact (hh : 0 < h) (n : Near f h d r η) (hb : Below f h d v)
    (hx : f.takes x) (hp : p ∈ f.triangleAt h x) (hz : p ∈ lid f.s f.ℓ id (d+r) v) :
    f.L = 0 ∧ p ∈ Reflection.hinge f.s f.ℓ (d+r) v (lifted η) := by
  obtain ⟨he,hp'⟩ := n.line hh hb hx (n.hinge hh hx) hp hz
  have hs := Reflection.supports_zero f.cap (fun i hi => (n.cone i hi).2)
  have hw : x ≤ 2*π := (f.cap.cap.angle _ hx.1).2
  obtain ⟨_,h₁,h₂⟩ := n.cone _ hx.1
  refine ⟨he,?_⟩
  unfold lifted
  split
  · next h' => exact (Reflection.on_edge f.cap ⟨h',h₁.trans hw⟩ hs hz).mp hp'
  · next h' => exact (Reflection.on_edge_reverse f.cap
      ⟨by linarith [(f.cap.strict _ hx.1).1],le_of_not_gt h'⟩ hs hz).mp hp'

/-- In the reverse frame for a strictly negative turn, even a wide
hinge can touch this fan only at its starting tip. The extremal
support is a single point, detected by two independent projections. -/
theorem Near.reverse_point (hh : 0 < h) (n : Near f h 0 r η) (hb : Below f h 0 v)
    (hx : f.takes x) (hr : η < r) (hr' : r < 0)
    (hp : p ∈ f.triangleAt h x) (hz : p ∈ lid f.s f.ℓ id (0+r) v) :
    f.L = 0 ∧ p = (v,0) := by
  have hi (a : ℝ) : Hinge f.s (f.γ h) 0 r x a := by
    constructor
    · intro i hi h'
      linarith [(f.cap.strict i hi).1]
    · intro i hi h'
      linarith [(n.cone i hi).2.2]
    · intro i hi _ h'
      rw [γ] at h'
      split at h'
      · linarith [(f.cap.strict i hi).1]
      · next h'' =>
        linarith [f.start,(angle_root_bounds hh f.compact (not_le.mp h'')).1]
  obtain ⟨he,h₁⟩ := n.line hh hb hx (hi r) hp hz
  have h₂ := (n.line hh hb hx (hi (r-π/2)) hp hz).2
  rw [show 0+r-r = 0 by ring] at h₁
  rw [show 0+r-(r-π/2) = π/2 by ring] at h₂
  exact ⟨he,Prod.ext (by simpa [proj] using h₁) (by simpa [proj] using h₂)⟩


/-- A triangle on the opposite semicircle clears the whole lid
strictly, by the envelope of each endpoint. -/
theorem far_separation (hh : 0 < h) (hx : f.takes x)
    (hd : ∀ i ∈ f.s, d ≤ i ∧ i ≤ 2*π+d)
    (hr : ∀ i ∈ f.s, r ≤ i ∧ i ≤ 2*π+r)
    (hl : d+π/2 ≤ f.L) (hu : x ≤ d+3*π/2) (hc : 0 < cos d) (hv : 0 < v)
    (hb : proj d f.b < v*cos d) :
    StrictlyClears (f.triangleAt h x) (lid f.s f.ℓ id (d+r) v) := by
  have hs := Reflection.supports_zero f.cap hd
  have he (a : Point) (ha : Supports f.upper x a) :
      proj d f.b + proj d (place h f.upper f.L x a) < v*cos d := by
    have hm := (orig_support ha).1
    have hn := hs.2 _ hm
    rw [proj_plus,show proj d 0 = 0 by simp [proj]] at hn
    linarith only [hn,far hh f.compact ha hx.2.1.le hl hu,mul_pos hv hc]
  refine ⟨-d,by rwa [cos_neg],?_⟩
  intro a ha z hz
  rw [neg_neg]
  apply lt_of_lt_of_le _ (Reflection.bound f.cap hr hz)
  change a ∈ triangle (f.edgePoint h x)
    (f.edgePoint h x + frame (f.γ h x) 0 (f.ℓ x)) f.b at ha
  apply tri_lt ha _ _ hb
  · have hm := he _ (f.incoming hx.2.1 (f.within hx)).1
    change proj d f.b + proj d (f.first h x) < v*cos d at hm
    rw [← f.sum_first hh hx.2.1 (f.within hx),proj_sub] at hm
    linarith
  · have hm := he _ (f.outgoing hx.2.1.le (f.within hx)).1
    change proj d f.b + proj d (f.last h x) < v*cos d at hm
    rw [← f.sum_last hh hx,proj_sub] at hm
    linarith

theorem attached_origin (f : Fan) (h : ℝ) (hl : f.L = 0) :
    f.attached h = (f.u h,0) := by
  rw [attached_eq,hl,f.cap.start]
  simp [frame]

theorem first_actual_turn (f : Fan) (hh : 0 < h) (hl : f.L = 0) (hx : f.takes x)
    (hg : ∀ i ∈ f.s, x ≤ i) :
    Development.tilt h f.initial.1 f.initial.2 0 =
      angleAt h f.upper f.L x + Development.tilt h f.initial.1 f.initial.2 x := by
  have h₁ := f.initial_support.1
  rw [hl] at h₁
  have he : f.initial = f.a x := by
    have hh' (i : ℝ) (hi : i ∈ f.s) (h' : i < x) : i ≤ f.L := False.elim ((hg i hi).not_gt h')
    rw [initial,z,a,Polygon.after_eq_before hx.2.1 hh']
  have hn := (f.incoming hx.2.1 (f.within hx)).1
  rw [← he] at hn
  rw [hl]
  exact first_turn hh f.compact h₁ hn (by linarith [hx.2.1]) (by linarith [f.width,f.within hx])


end Prismatoid.FanChain.Fan

end

/-! ## PrismatoidNative -/

/-!
The entire native face (a trapezoid if both supports are edges).
All points are either on the base edge or have a unique normal.
No genericity assumptions on the two exposed sets are needed.
-/

noncomputable section

namespace Prismatoid.Native

open Set Real Petals Sectors ArcTest FanMotion Coordinates Development

variable {B A : Set Point} {x y h t d v : ℝ} {a b p : Point}

/-- Our sign convention here is upper support minus lower. -/
def score (B A : Set Point) (x : ℝ) := support A x - support B x

def top (B A : Set Point) (h x : ℝ) (a : Point) :=
  a + frame x (offset h (score B A x)) 0

def face (B A : Set Point) (h x : ℝ) :=
  convexJoin ℝ {b | Supports B x b} (top B A h x '' {a | Supports A x a})

theorem score_eq (hb : Supports B x b) (ha : Supports A x a) :
    score B A x = difference x b a := by
  rw [score,support_eq hb,support_eq ha,difference]

theorem mem_face :
    p ∈ face B A h x ↔ ∃ b a, Supports B x b ∧ Supports A x a ∧
        p ∈ segment ℝ b (top B A h x a) := by
  rw [face,mem_convexJoin]
  constructor
  · rintro ⟨b,hb,_,⟨a,ha,rfl⟩,hp⟩
    exact ⟨b,a,hb,ha,hp⟩
  · rintro ⟨b,a,hb,ha,hp⟩
    exact ⟨b,hb,_,⟨a,ha,rfl⟩,hp⟩

theorem convex_top (ha : Convex ℝ A) (B : Set Point) (h x : ℝ) :
    Convex ℝ (top B A h x '' {a | Supports A x a}) := by
  rintro _ ⟨a,ha',rfl⟩ _ ⟨b,hb,rfl⟩ u w hu hw he
  refine ⟨_,support_convex ha x ha' hb hu hw he,?_⟩
  rw [show w = 1-u by linarith]
  ext <;> simp [top] <;> ring

theorem face_eq (hb : Convex ℝ B) (ha : Convex ℝ A)
    (bl : Supports B x b) (au : Supports A x a) (h : ℝ) :
    face B A h x =
      convexHull ℝ ({b | Supports B x b} ∪ (top B A h x '' {a | Supports A x a})) := by
  exact ((support_convex hb x).convexHull_union (convex_top ha B h x)
    ⟨b,bl⟩ ⟨_,a,au,rfl⟩).symm

theorem classify (hp : p ∈ face B A h x) :
    Supports B x p ∨ located B A h x p := by
  obtain ⟨b,a,hb,ha,u,w,hu,hw,he,rfl⟩ := mem_face.mp hp
  rcases hw.eq_or_lt with e | e
  · rw [← e,show u = 1 by linarith,one_smul,zero_smul,add_zero]
    exact Or.inl hb
  · refine Or.inr ⟨b,a,w,w*offset h (difference x b a),hb,ha,e,
      by linarith,?_,le_rfl,fun _ => rfl⟩
    rw [top,score_eq hb ha,show u = 1-w by linarith,smul_add,← add_assoc]
    ext <;> simp [frame,mul_assoc]

theorem base_contact (hh : 0 < h) (hp : p ∈ face B A h x) (hb : p ∈ B) :
    Supports B x p := by
  rcases classify hp with h | h
  · exact h
  exact (h.outside hh hb).elim

theorem separate (hh : 0 < h) (hp : p ∈ face B A h x) (hp' : p ∈ face B A h y)
    (hn : normal x ≠ normal y) : Supports B x p ∧ Supports B y p := by
  have hb : p ∈ B := by
    rcases classify hp with h₁ | h₁
    · exact h₁.1
    rcases classify hp' with h₂ | h₂
    · exact h₂.1
    exact (hn (h₁.unique hh h₂)).elim
  exact ⟨base_contact hh hp hb,base_contact hh hp' hb⟩

theorem top_eq (hb : Supports B x b) (ha : Supports A x a) (h : ℝ) :
    top B A h x a = b + tip h x (a-b) := by
  rw [top,score_eq hb ha,difference,tip,proj_sub]
  abel

theorem flat_height (hb : Supports B x b) (ha : Supports A x a) (h : ℝ) :
    proj x (top B A h x a) = proj x b + H h (score B A x) := by
  rw [top,proj_plus,proj_frame,sub_self,cos_zero,mul_one,offset,score_eq hb ha,difference]
  ring

theorem rib_length (hb : Supports B x b) (ha : Supports A x a) (h : ℝ) :
    FanMotion.sq (top B A h x a-b) = h^2 + FanMotion.sq (a-b) := by
  rw [top,score_eq hb ha,difference,add_sub_right_comm,← proj_sub]
  generalize a-b = z
  let u := offset h (proj x z)
  have he := H_sq h (proj x z)
  change FanMotion.sq (z + frame x u 0) = h^2 + FanMotion.sq z
  have hu : u^2+2*u*proj x z = h^2 := by unfold u offset; linarith only [he]
  unfold FanMotion.sq
  simp only [Prod.fst_add,Prod.snd_add,frame]
  unfold proj at hu
  linarith only [hu,congrArg (fun t => u^2*t) (sin_sq_add_cos_sq x)]

theorem attached {f : FanChain.Fan} (hb : Supports B f.L f.b) (h : ℝ) :
    top B (Polygon.body f.s f.ℓ) h f.L (Assembly.afterVertex f.s f.ℓ f.L) =
       f.attached h := by
  rw [top_eq hb (f.cap.outgoing ⟨f.start,f.order.trans_le f.stop⟩).1]
  rfl

theorem attached_in {f : FanChain.Fan} (hb : Supports B f.L f.b)
    (hp : p ∈ segment ℝ f.b (f.attached h)) :
    p ∈ face B (Polygon.body f.s f.ℓ) h f.L := by
  exact mem_face.mpr ⟨_,_,hb,(f.cap.outgoing ⟨f.start,f.order.trans_le f.stop⟩).1,
    (attached hb h).symm ▸ hp⟩

end Prismatoid.Native

end

/-! ## PrismatoidPrescribed -/

/-!
The prescribed-base supplement. Use g = s_A - s_B. The chosen root
minimizes g only over marked edges of B. In the new branch G = g 0 > 0.
The pivot of the pair of adjacent triangles is the origin.
-/

noncomputable section

namespace Prismatoid.Prescribed

open Real Development

variable {G q η δ β h L R x y z c a b : ℝ}

theorem direction_pair {q' len : ℝ} (he : q+q' = -len) (hl : 0 < len) :
    q ≤ 0 ∨ q' ≤ 0 := by
  by_cases hp : q ≤ 0
  · exact Or.inl hp
  · exact Or.inr (by linarith)

/-- A preceding mark lies in the same upper vertex cone. -/
theorem direction_single (hd : 0 < δ) (he : 0 < η) (hw : δ+η < π)
    (hm : G ≤ gap G q (-δ)) :
    G + gap G q η ≤ 0 ∨ q ≤ 0 := by
  by_cases hs : q ≤ 0
  · exact Or.inr hs
  left
  have hd' := sin_pos_of_pos_of_lt_pi hd (show δ < π by linarith)
  have he' := sin_pos_of_pos_of_lt_pi he (show η < π by linarith)
  have hw' := sin_pos_of_pos_of_lt_pi (add_pos hd he) hw
  unfold gap at hm ⊢
  rw [cos_neg,sin_neg] at hm
  have hG : G < 0 := by
    by_contra! h
    linarith only [hm,mul_le_mul_of_nonneg_left (cos_le_one δ) h,
      mul_pos (not_le.mp hs) hd']
  have htr : 0 ≤ sin (δ+η) + sin δ - sin η := by
    have heq := sin_sub (δ+η) δ
    rw [show (δ+η)-δ = η by ring] at heq
    linarith only [heq, mul_le_mul_of_nonneg_left (cos_le_one δ) hw'.le,
      mul_le_mul_of_nonneg_right (neg_one_le_cos (δ+η)) hd'.le]
  suffices (G + (G*cos η + q*sin η))*sin δ ≤ 0 from
    nonpos_of_mul_nonpos_left this hd'
  have ht := mul_nonpos_of_nonpos_of_nonneg hG.le htr
  rw [sin_add] at ht
  linarith only [ht, mul_le_mul_of_nonneg_right hm he'.le]

theorem positive_branch (he : 0 < η) (hw : η < π) (hq : q ≤ 0)
    (hp : 0 < G + gap G q η) :
    0 < G ∧ gap G q η < G := by
  have ht := mul_nonpos_of_nonpos_of_nonneg hq (sin_pos_of_pos_of_lt_pi he hw).le
  have h1 := cos_lt_cos_of_nonneg_of_le_pi le_rfl hw.le he
  rw [cos_zero] at h1
  unfold gap at hp ⊢
  have hG : 0 < G := by
    by_contra! hg
    linarith only [ht,hp,mul_nonpos_of_nonpos_of_nonneg hg
      (show 0 ≤ 1 + cos η by linarith [neg_one_le_cos η])]
  exact ⟨hG, by linarith only [ht,mul_lt_mul_of_pos_left h1 hG]⟩

theorem lower_interpolate (L x R a b c : ℝ) (hl : L < x) (hr : x < R)
    (hw : R-L < π) (hc : 0 ≤ c)
    (hL : c ≤ gap a b L) (hR : c ≤ gap a b R) :
    c ≤ gap a b x ∧ (c < gap a b R → c < gap a b x) := by
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) (show x-L < π by linarith)
  have ht := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hr) (show R-x < π by linarith)
  have hw' := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hl.trans hr)) hw
  have hsum : sin (R-L) ≤ sin (R-x)+sin (x-L) := by
    rw [show R-L = (R-x)+(x-L) by ring,sin_add]
    linarith only [mul_le_mul_of_nonneg_left (cos_le_one (x-L)) ht.le,
      mul_le_mul_of_nonneg_left (cos_le_one (R-x)) hs.le]
  have heq : gap a b x * sin (R-L) =
      gap a b L * sin (R-x) + gap a b R * sin (x-L) := by
    unfold gap
    rw [sin_sub,sin_sub,sin_sub]
    ring
  have hfirst := mul_le_mul_of_nonneg_right hL ht.le
  have hsum' := mul_le_mul_of_nonneg_left hsum hc
  constructor
  · apply le_of_mul_le_mul_right _ hw'
    linarith only [heq, hfirst, hsum', mul_le_mul_of_nonneg_right hR hs.le]
  · intro hd
    apply lt_of_mul_lt_mul_right _ hw'.le
    linarith only [heq, hfirst, hsum', mul_lt_mul_of_pos_right hd hs]

/-- Across an upper normal gap compare the same difference vector
a − b' with all bottom supporting lines. -/
theorem all_bottom {B A : Finset ℝ} {g : ℝ → ℝ}
    (hG : 0 ≤ G) (hm : ∀ v, Marks.marked B A v → G ≤ g v)
    (hL : L ∈ A) (hR : R ∈ A) (hw : R-L < π)
    (hg : ∀ z ∈ A, L < z → R ≤ z) (hx : x ∈ B) (hl : L < x) (hr : x < R)
    (hv : ∀ v ∈ B, L ≤ v → v ≤ R → g v ≤ gap a b v)
    (hactive : gap a b x = g x) : G ≤ g x := by
  by_cases h : Marks.marked B A x
  · exact hm x h
  obtain ⟨l,r,ml,mr,hl',hlx,hxr,hr',hwd,_⟩ :=
    Marks.enclose hL hR hw hg hx hl hr h
  have ul := (hm l ml).trans (hv l ml.1 hl' (hlx.trans hr).le)
  have ur := (hm r mr).trans (hv r mr.1 (hl.trans hxr).le hr')
  exact ((lower_interpolate l x r a b G hlx hxr hwd hG ul ur).1.trans_eq hactive)

/-- Actual rotation of the common rib in the positive-turn case. -/
theorem positive_turn (hh : 0 < h) (he : 0 < η) (hw : η < π)
    (hq : q ≤ 0) (hp : 0 < G + gap G q η)
    (hβ : tilt h G q 0 = β + tilt h G q η) :
    0 < β ∧ β < η ∧ β < π/2 := by
  have hL : 0 < ribLength h G q := Real.sqrt_pos.mpr (by positivity)
  have hsin := sin_pos_of_pos_of_lt_pi he hw
  have hc := cos_lt_cos_of_nonneg_of_le_pi he.le le_rfl hw
  rw [cos_pi] at hc
  have hq' : tang G q η < tang G q 0 := by
    have heq : (tang G q 0 - tang G q η)*(1+cos η) =
        (G + gap G q η)*sin η := by
      simp only [gap,tang,cos_zero,sin_zero]
      linarith only [congrArg (fun t => q*t) (sin_sq_add_cos_sq η)]
    apply sub_pos.mp
    exact pos_of_mul_pos_left (heq.symm ▸ mul_pos hp hsin) (by linarith)
  have tlo (x : ℝ) : -(π/2) < tilt h G q x := neg_pi_div_two_lt_arctan _
  have thi (x : ℝ) : tilt h G q x < π/2 := arctan_lt_pi_div_two _
  have hpos : 0 < β := by
    by_contra! hn
    have hs := sin_le_sin_of_le_of_le_pi_div_two (tlo 0).le (thi η).le
      (show tilt h G q 0 ≤ tilt h G q η by linarith)
    have hs' := mul_le_mul_of_nonneg_left hs hL.le
    rw [(rib_tilt hh G q 0).2,(rib_tilt hh G q η).2] at hs'
    exact hq'.not_ge hs'
  have hn : tilt h G q 0 ≤ 0 := by
    unfold tilt
    rw [show tang G q 0 = q by simp [tang]]
    exact arctan_le_zero.mpr (div_nonpos_of_nonpos_of_nonneg hq (H_pos hh _).le)
  have hb := bearing_mono hh G q he
  unfold bearing at hb
  exact ⟨hpos, by linarith, by linarith [tlo η]⟩

theorem hinge_height (hh : 0 < h)
    (hβ : tilt h G q 0 = β + tilt h G q η) :
    H h (gap G q η) = gap G q β + offset h G * cos β := by
  have h0 := (rib_tilt hh G q 0).1
  have ht := (rib_tilt hh G q 0).2
  rw [show gap G q 0 = G by simp [gap]] at h0
  rw [show tang G q 0 = q by simp [tang]] at ht
  rw [← (rib_tilt hh G q η).1, show tilt h G q η = tilt h G q 0 - β by linarith,
    cos_sub]
  simp only [offset,gap]
  linarith only [congrArg (fun z => z*cos β) h0,congrArg (fun z => z*sin β) ht]

/-- The only threatening bottom normals x are between η and 2β.
The projection of the exposed vertex at β must be below the
nonnegative part of g(η), by interpolation along its own vector. -/
theorem beyond_hinge {g g' : ℝ} (hh : 0 < h)
    (hb : β < η) (hx : η < x) (hw : x-β < π)
    (h0 : 0 < G) (h1 : g' < G) (h2 : G ≤ g)
    (he : gap a b η ≤ g') (ha : g ≤ gap a b x) :
    gap a b β + offset h g * cos (x-β) < H h g' := by
  let c := max 0 g'
  have hc : 0 ≤ c := le_max_left _ _
  have hc' : c < g := (max_lt h0 h1).trans_le h2
  have he' : gap a b β < c := by
    by_contra! hu
    have hd := hc'.trans_le ha
    exact ((lower_interpolate β η x a b c hb hx hw hc hu hd.le).2 hd).not_ge
      (he.trans (le_max_right _ _))
  have hu : offset h g * cos (x-β) ≤ offset h c :=
    le_trans (mul_le_of_le_one_right (offset_pos hh _).le (cos_le_one _))
      ((offset_anti hh).antitone hc'.le)
  have hH : H h c ≤ H h g' := by
    rcases le_total 0 g' with h' | h'
    · simp [c,max_eq_right h']
    · rw [show c = 0 by exact max_eq_left h']
      simp only [H, zero_pow (by decide : 2 ≠ 0),add_zero]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  linarith only [add_lt_add_of_lt_of_le he' hu,hH,show offset h c = H h c-c from rfl]

theorem native_tip_strict {g : ℝ} (hh : 0 < h)
    (hβ : tilt h G q 0 = β + tilt h G q η)
    (hη : 0 < η) (hw : η < π) (hq : q ≤ 0) (hp : 0 < G + gap G q η)
    (hx : η < x) (hfull : x < 2*π)
    (hb : gap a b β ≤ gap G q β) (he : gap a b η ≤ gap G q η)
    (hmin : G ≤ g) (ha : g ≤ gap a b x) :
    gap a b β + offset h g * cos (x-β) < H h (gap G q η) := by
  obtain ⟨h0,h1,h2⟩ := positive_turn hh hη hw hq hp hβ
  obtain ⟨hG,hg⟩ := positive_branch hη hw hq hp
  by_cases hs : x ≤ 2*β
  · exact beyond_hinge hh h1 hx (by linarith [pi_pos]) hG hg hmin he ha
  have hc : cos (x-β) < cos β := by
    by_cases hm : x-β ≤ π
    · exact cos_lt_cos_of_nonneg_of_le_pi h0.le hm (by linarith)
    · rw [← cos_sub_two_pi (x-β),← cos_neg (x-β-2*π)]
      exact cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith) (by linarith)
  have hpos : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith,h2⟩
  rw [hinge_height hh hβ]
  exact add_lt_add_of_le_of_lt hb ((mul_lt_mul_of_pos_left hc (offset_pos hh g)).trans_le
    (mul_le_mul_of_nonneg_right ((offset_anti hh).antitone hmin) hpos.le))

theorem forward_split (hb : 0 ≤ β)
    (hw : R-L < π) (hR : R ≤ 2*π) (hl : L < x) (hr : x < R)
    (hx : x ≤ Marks.split L R) :
    x-L ≤ π/2 ∧ (L-β < π/2 ∨ (β+π/2 ≤ L ∧ x ≤ β+3*π/2)) := by
  obtain ⟨hd,h⟩ := Marks.left_fan hR hw hl hr hx
  refine ⟨hd,?_⟩
  rcases h with h | h
  · exact Or.inl (by linarith)
  · by_cases hj : β+π/2 ≤ L
    · exact Or.inr ⟨hj,by linarith [h.2]⟩
    · exact Or.inl (by linarith)

theorem reverse_split (hu : β < π/2) (he : β ≤ L)
    (hw : R-L < π) (hl : L < x) (hr : x < R)
    (hx : Marks.split L R ≤ x) :
    R-x ≤ π/2 ∧ (2*π-R+β < π/2 ∨ (β+π/2 ≤ x ∧ R ≤ β+3*π/2)) := by
  refine ⟨by linarith [(Marks.split_range (hl.trans hr).le hw).2.2.2],?_⟩
  rcases lt_or_ge (β+3*π/2) R with hn | hn
  · exact Or.inl (by linarith)
  right
  refine ⟨?_,hn⟩
  have ht := (le_max_right (max L (R-π/2)) (min π (min R (L+π/2)))).trans hx
  rcases min_le_iff.mp ht with ht | ht
  · linarith
  rcases min_le_iff.mp ht with ht | ht <;> linarith


end Prismatoid.Prescribed

end

/-! ## PrismatoidRoof -/

/-!
The reference supporting line. Coordinates put the initial upper
vertex at zero. The scalar v is the offset at the root. The reflected
polygon uses parameter d+r. A reverse chart has both d and r negated.
-/

noncomputable section

namespace Prismatoid.Native

open Set Real Petals Sectors ArcTest FanMotion Coordinates Development Polygon

variable {B A : Set Point} {s : Finset ℝ} {ℓ : ℝ → ℝ}
variable {x y h d r v σ : ℝ} {p a b : Point}

def rootOffset (B A : Set Point) (h : ℝ) := offset h (score B A 0)

structure Roof (B : Set Point) (s : Finset ℝ) (ℓ : ℝ → ℝ) (h d r v : ℝ) : Prop where
  cap : Cycle s ℓ
  height : 0 < h
  value : v = rootOffset B (body s ℓ) h
  cosine : 0 < cos d
  original : Supports (body s ℓ) d 0
  lower : ∀ b ∈ B, proj d b < v*cos d
  upper : ∀ z ∈ lid s ℓ id (d+r) v, v*cos d ≤ proj d z

def SmallTip (B A : Set Point) (h d v x : ℝ) :=
  ∀ a, Supports A x a → proj d (top B A h x a) < v*cos d

theorem at_zero (c : Cycle s ℓ) : Supports (body s ℓ) 0 0 := by
  have he := (c.outgoing (show 0 ∈ Ico 0 (2*π) from ⟨le_rfl,by linarith [pi_pos]⟩)).1
  rwa [c.start] at he

theorem Roof.positive (w : Roof B s ℓ h d r v) : 0 < v := by
  rw [w.value]
  exact Development.offset_pos w.height _

theorem Roof.base (w : Roof B s ℓ h d r v) : StrictlyClears B (lid s ℓ id (d+r) v) :=
  ⟨-d,by rw [cos_neg]; exact w.cosine,fun p hp z hz => by rw [neg_neg]; exact (w.lower p hp).trans_le (w.upper z hz)⟩

theorem Roof.small (w : Roof B s ℓ h d r v) {x : ℝ}
    (ht : SmallTip B (body s ℓ) h d v x) :
    StrictlyClears (face B (body s ℓ) h x) (lid s ℓ id (d+r) v) := by
  refine ⟨-d,by rw [cos_neg]; exact w.cosine,?_⟩
  intro p hp z hz
  rw [neg_neg]
  apply lt_of_lt_of_le _ (w.upper z hz)
  obtain ⟨b,a,hb,ha,u,t,hu,ht',he,rfl⟩ := mem_face.mp hp
  rw [proj_linear]
  rcases hu.eq_or_lt with hu | hu
  · rw [← hu,show t = 1 by linarith,zero_mul,zero_add,one_mul]
    exact ht a ha
  linarith only [mul_lt_mul_of_pos_left (w.lower _ hb.1) hu,
    mul_le_mul_of_nonneg_left (ht a ha).le ht',congrArg (fun t => t*(v*cos d)) he]

theorem Roof.tip (w : Roof B s ℓ h d r v)
    (hx : offset h (score B (body s ℓ) x) * cos (x-d) < v*cos d) :
    SmallTip B (body s ℓ) h d v x := by
  intro a ha
  have ha' := w.original.2 _ ha.1
  rw [show proj d 0 = 0 by simp [proj]] at ha'
  rw [top,proj_plus,proj_frame]
  exact add_lt_of_nonpos_of_lt ha' hx

theorem Roof.tip_back (w : Roof B s ℓ h d r v) (hx : cos (x-d) ≤ 0) :
    SmallTip B (body s ℓ) h d v x :=
  w.tip (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
    (Development.offset_pos w.height _).le hx) (mul_pos w.positive w.cosine))

theorem Roof.tip_front (w : Roof B s ℓ h 0 r v) (hx : normal x ≠ normal 0)
    (hs : score B (body s ℓ) 0 ≤ score B (body s ℓ) x) :
    SmallTip B (body s ℓ) h 0 v x := by
  have hc : cos (x-0) < 1 := lt_of_le_of_ne (cos_le_one _)
    (fun he => hx (normal_cos he).symm)
  refine w.tip ?_
  rw [cos_zero,mul_one,w.value]
  have hv := Development.offset_pos w.height (score B (body s ℓ) x)
  exact lt_of_lt_of_le ((mul_lt_mul_of_pos_left hc hv).trans_eq (mul_one _))
    ((offset_anti w.height).antitone hs)

theorem Roof.below (w : Roof B s ℓ h d r v)
    {f : FanChain.Fan} (hs : f.s = s) (he : f.ℓ = ℓ) (hb : Supports B f.L f.b)
    (hL : f.L ≠ 0 → SmallTip B (body s ℓ) h d v f.L) :
    f.Below h d v := by
  subst s ℓ
  have hd : f.L = 0 ∧ proj d (f.attached h) = v*cos d ∨
      proj d (f.attached h) < v*cos d := by
    rw [← attached hb]
    by_cases hl : f.L = 0
    · left
      refine ⟨hl,?_⟩
      rw [hl,f.cap.start,top,zero_add,proj_frame,zero_sub,cos_neg,w.value]
      rfl
    · exact Or.inr (hL hl _ (f.cap.outgoing ⟨f.start,f.order.trans_le f.stop⟩).1)
  exact ⟨w.positive,w.lower _ hb.1,hd.elim (fun h => h.2.le) (fun h => h.le),
    fun e => hd.elim And.left fun h => (h.ne e).elim⟩

theorem Roof.root (w : Roof B s ℓ h d r v)
    (hf : ∀ a, Supports (body s ℓ) 0 a → proj d a = 0) :
    Clears (face B (body s ℓ) h 0) (lid s ℓ id (d+r) v) ∧
    ∀ p ∈ face B (body s ℓ) h 0, p ∈ lid s ℓ id (d+r) v →
      ∃ a, Supports (body s ℓ) 0 a ∧ p = a + (v,0) := by
  have aux (p) (hp : p ∈ face B (body s ℓ) h 0) :
      proj d p < v*cos d ∨
        (proj d p = v*cos d ∧ ∃ a, Supports (body s ℓ) 0 a ∧ p = a+(v,0)) := by
    obtain ⟨b,a,hb,ha,u,t,hu,ht,he,rfl⟩ := mem_face.mp hp
    have h₁ : top B (body s ℓ) h 0 a = a + (v,0) := by
      simp [top,frame,w.value,rootOffset]
    have h₂ : proj d (top B (body s ℓ) h 0 a) = v*cos d := by
      rw [top,proj_plus,hf a ha,zero_add,proj_frame,zero_sub,cos_neg,w.value]
      rfl
    rcases hu.eq_or_lt with hu | hu
    · rw [← hu,show t = 1 by linarith,zero_smul,zero_add,one_smul]
      exact Or.inr ⟨h₂,a,ha,h₁⟩
    · left
      rw [proj_linear,h₂]
      linarith only [mul_lt_mul_of_pos_left (w.lower _ hb.1) hu,congrArg (fun t => t*(v*cos d)) he]
  refine ⟨⟨-d,by rw [cos_neg]; exact w.cosine,?_⟩,?_⟩
  · intro p hp z hz
    rw [neg_neg]
    exact le_trans ((aux _ hp).elim (fun h => h.le) (fun h => h.1.le)) (w.upper _ hz)
  · intro p hp hz
    exact ((aux _ hp).resolve_left (not_lt.mpr (w.upper _ hz))).2

theorem flat_roof (hh : 0 < h) (c : Cycle s ℓ)
    (hw : ∀ i ∈ s, r ≤ i ∧ i ≤ 2*π+r)
    (hb : Supports B 0 b) :
    Roof B s ℓ h 0 r (rootOffset B (body s ℓ) h) := by
  refine ⟨c,hh,rfl,by simp,at_zero c,?_,fun _ => Reflection.bound c hw⟩
  intro a ha
  rw [cos_zero,mul_one,rootOffset,score_eq hb (at_zero c),difference,offset,
    show proj 0 0 = 0 by simp [proj]]
  linarith only [hb.2 a ha,H_pos hh (0-proj 0 b)]

variable {η G q : ℝ}

/-- Conditions on the common rib of an outward turn. The coordinates
of the root pivot b are (-G,-q). The upper vertex is zero. -/
structure Swing (B : Set Point) (s : Finset ℝ) (ℓ : ℝ → ℝ) (h d η : ℝ) (b : Point) : Prop where
  cap : Cycle s ℓ
  height : 0 < h
  start : 0 < η
  stop : η < π
  left : Supports B 0 b
  right : Supports B η b
  cone : ∀ i ∈ s, η ≤ i
  move : (-b).2 ≤ 0
  sign : 0 < (-b).1 + gap (-b).1 (-b).2 η
  actual : tilt h (-b).1 (-b).2 0 = d + tilt h (-b).1 (-b).2 η

theorem Swing.bounds (w : Swing B s ℓ h d η b) : 0 < d ∧ d < η ∧ d < π/2 :=
  Prescribed.positive_turn w.height w.start w.stop w.move w.sign w.actual

theorem Swing.apex (w : Swing B s ℓ h d η b) : Supports (body s ℓ) η 0 :=
  Reflection.supports_zero w.cap (fun i hi =>
    ⟨w.cone i hi,by linarith [show i ≤ 2*π from (w.cap.cap.angle _ hi).2,w.start]⟩)

theorem Swing.score (w : Swing B s ℓ h d η b) : score B (body s ℓ) 0 = (-b).1 := by
  rw [score_eq w.left (at_zero w.cap),difference]
  simp [proj]

theorem Swing.height_eq (w : Swing B s ℓ h d η b) :
    H h (gap (-b).1 (-b).2 η) =
      -proj d b + rootOffset B (body s ℓ) h * cos d := by
  rw [Prescribed.hinge_height w.height w.actual,← proj_gap,rootOffset,w.score]
  simp [proj]
  ring

theorem Swing.roof (w : Swing B s ℓ h d η b) :
    Roof B s ℓ h d η (rootOffset B (body s ℓ) h) := by
  obtain ⟨hd,h₁,h₂⟩ := w.bounds
  have hn : d ∈ Icc 0 η := ⟨hd.le,h₁.le⟩
  have hc : 0 < cos d := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],h₂⟩
  refine ⟨w.cap,w.height,rfl,hc,
    exposed_between (at_zero w.cap) w.apex w.start (by linarith [w.stop]) hn,?_,?_⟩
  · intro p hp
    have hb := exposed_between w.left w.right w.start (by linarith [w.stop]) hn
    linarith only [hb.2 p hp,w.height_eq,H_pos w.height (gap (-b).1 (-b).2 η)]
  · intro z hz
    rw [Reflection.lid_image] at hz
    obtain ⟨a,ha,rfl⟩ := hz
    rw [Reflection.reflected,add_sub_cancel_left]
    have ht := w.apex.2 _ ha
    rw [show proj η 0 = 0 by simp [proj]] at ht
    linarith

theorem Swing.tip (w : Swing B s ℓ h d η b)
    (hl : η < x) (hr : x < 2*π)
    (hs : Native.score B (body s ℓ) 0 ≤ Native.score B (body s ℓ) x)
    (hb : ∃ c, Supports B x c) :
    SmallTip B (body s ℓ) h d (rootOffset B (body s ℓ) h) x := by
  intro a ha
  obtain ⟨c,hc⟩ := hb
  have hp (y : ℝ) (hy : Supports (body s ℓ) y 0) :
      gap (a-b).1 (a-b).2 y ≤ gap (-b).1 (-b).2 y := by
    rw [← proj_gap,← proj_gap,proj_sub,← zero_sub b,proj_sub]
    linarith [hy.2 _ ha.1]
  have hs' : Native.score B (body s ℓ) x ≤ gap (a-b).1 (a-b).2 x := by
    rw [← proj_gap,proj_sub,score_eq hc ha,difference]
    exact sub_le_sub_left (hc.2 _ w.left.1) _
  rw [w.score] at hs
  have he := Prescribed.native_tip_strict w.height w.actual w.start w.stop w.move
    w.sign hl hr (hp d w.roof.original) (hp η w.apex) hs hs'
  rw [w.height_eq,← proj_gap,proj_sub] at he
  rw [top,proj_plus,proj_frame]
  linarith only [he]

end Prismatoid.Native

end

/-! ## PrismatoidRun -/

/-!
An unmarked bottom triangle. Its score need not be bounded by that
of the root. The data below specify a run between two marks, with no
upper normal strictly inside. They imply a single strict separator for
the actual convex hull of the entire bottom edge and its native tip.
-/

noncomputable section

namespace Prismatoid.Native

open Set Real Petals Sectors ArcTest FanMotion Coordinates Development Polygon

variable {B : Set Point} {s : Finset ℝ} {ℓ : ℝ → ℝ}
variable {x h L R σ : ℝ} {a b : Point}

structure BetweenMarks (B : Set Point) (s : Finset ℝ) (ℓ : ℝ → ℝ) (L x R : ℝ) : Prop where
  cap : Cycle s ℓ
  compact : IsCompact B
  base : B.Nonempty
  start : 0 ≤ L
  stop : R ≤ 2*π
  left : L < x
  right : x < R
  width : R-L < π
  gap : ∀ i ∈ s, i < R → i ≤ L
  first : score B (body s ℓ) 0 ≤ score B (body s ℓ) L
  last : score B (body s ℓ) 0 ≤ score B (body s ℓ) R

theorem BetweenMarks.first_vertex (w : BetweenMarks B s ℓ L x R) :
    Supports (body s ℓ) L (before s ℓ R) := by
  rw [← after_eq_before (w.left.trans w.right) w.gap]
  exact (w.cap.outgoing ⟨w.start,(w.left.trans w.right).trans_le w.stop⟩).1

theorem BetweenMarks.end_vertex (w : BetweenMarks B s ℓ L x R) :
    Supports (body s ℓ) R (before s ℓ R) :=
  w.cap.exposed ⟨w.start.trans (w.left.trans w.right).le,w.stop⟩

theorem BetweenMarks.exposed (w : BetweenMarks B s ℓ L x R) :
    Supports (body s ℓ) x (before s ℓ R) :=
  exposed_between w.first_vertex w.end_vertex (w.left.trans w.right) w.width
    ⟨w.left.le,w.right.le⟩

theorem BetweenMarks.only (w : BetweenMarks B s ℓ L x R) (ha : Supports (body s ℓ) x a) :
    a = before s ℓ R := by
  have hs : x ∈ Ioc 0 (2*π) := ⟨w.start.trans_lt w.left,w.right.le.trans w.stop⟩
  have hn : x ∉ s := fun h => w.left.not_ge (w.gap x h w.right)
  exact (w.cap.unique hs hn ha).trans (w.cap.unique hs hn w.exposed).symm

theorem BetweenMarks.bounds (w : BetweenMarks B s ℓ L x R) (hb : b ∈ B) :
    score B (body s ℓ) 0 ≤ proj L (before s ℓ R-b) ∧
    score B (body s ℓ) 0 ≤ proj R (before s ℓ R-b) := by
  rw [proj_sub,proj_sub]
  constructor
  · apply w.first.trans
    rw [score,support_eq w.first_vertex]
    exact sub_le_sub_left (support_ge w.compact hb L) _
  · apply w.last.trans
    rw [score,support_eq w.end_vertex]
    exact sub_le_sub_left (support_ge w.compact hb R) _

theorem BetweenMarks.nonnegative (w : BetweenMarks B s ℓ L x R)
    (hg : 0 ≤ score B (body s ℓ) 0) :
    score B (body s ℓ) 0 ≤ score B (body s ℓ) x := by
  obtain ⟨b,hb⟩ := support_exists w.compact w.base x
  obtain ⟨h₁,h₂⟩ := w.bounds hb.1
  rw [proj_gap] at h₁ h₂
  have hh := Prescribed.lower_interpolate _ _ _ _ _ _ w.left w.right w.width hg h₁ h₂
  rw [score_eq hb w.exposed,difference,← proj_sub,proj_gap]
  exact hh.1

theorem BetweenMarks.endpoint (w : BetweenMarks B s ℓ L x R) (hb : Supports B x b) :
    ∃ q, b = before s ℓ R + frame x (-score B (body s ℓ) x) q ∧
      leftSupport (-score B (body s ℓ) 0) (-score B (body s ℓ) x) L x q ∧
      rightSupport (-score B (body s ℓ) 0) (-score B (body s ℓ) x) x R q := by
  let q := tangent x (b-before s ℓ R)
  have he : b = before s ℓ R + frame x (-score B (body s ℓ) x) q := by
    unfold q
    rw [score_eq hb w.exposed,difference,neg_sub,← proj_sub,point_frame]
    abel
  have ht : before s ℓ R - b = -(frame x (-score B (body s ℓ) x) q) := by
    conv => lhs; rw [he]
    abel
  obtain ⟨h₁,h₂⟩ := w.bounds hb.1
  rw [ht,← zero_sub,proj_sub,show proj L 0 = 0 by simp [proj],frame_proj,
    show L-x = -(x-L) by ring,cos_neg,sin_neg] at h₁
  rw [ht,← zero_sub,proj_sub,show proj R 0 = 0 by simp [proj],frame_proj] at h₂
  exact ⟨q,he,by unfold leftSupport; linarith,by unfold rightSupport; linarith⟩

theorem offset_U (h g : ℝ) : offset h g = U h (-g) := by
  simp [offset,H,U,sub_eq_add_neg]

theorem BetweenMarks.clear (w : BetweenMarks B s ℓ L x R) (hh : 0 < h)
    (hc : ∀ i ∈ s, σ ≤ i ∧ i ≤ 2*π+σ)
    (hn : x < π/2) (hs : σ ≤ x)
    (hp : score B (body s ℓ) x < score B (body s ℓ) 0) :
    StrictlyClears (face B (body s ℓ) h x) (lid s ℓ id σ (rootOffset B (body s ℓ) h)) := by
  obtain ⟨b,hb⟩ := support_exists w.compact w.base x
  obtain ⟨q,_,h₁,h₂⟩ := w.endpoint hb
  have hu : Run (-score B (body s ℓ) 0) (-score B (body s ℓ) x) L x R :=
    ⟨w.start,w.left,w.right,w.width,hn,q,h₁,h₂⟩
  have hw : RunCap s ℓ id x R σ := ⟨w.cap.cap,hc,fun i hi hi' => (w.gap i hi hi').trans w.left.le⟩
  obtain ⟨φ,hf⟩ := hu.separator hh (neg_lt_neg hp) hs
  refine ⟨φ,cos_pos_of_mem_Ioo ⟨by linarith [hf.angle.1,pi_pos],
    by linarith [hf.angle.2,w.start,w.left]⟩,?_⟩
  intro p hp' z hz
  apply lt_of_lt_of_le _ (hw.support hf.angle hf.reaches hz)
  obtain ⟨b',a,hb',ha,u,t,hu',ht,he,rfl⟩ := mem_face.mp hp'
  obtain ⟨q',he',hl,_⟩ := w.endpoint hb'
  rw [w.only ha,he',top,proj_linear,proj_plus,proj_plus,frame_tilt,frame_tilt,
    rootOffset,offset_U,offset_U,zero_mul,sub_zero]
  change _ < proj (-φ) (before s ℓ R) + _
  let a₁ := hf.lower _ hl
  rcases hu'.eq_or_lt with hu' | hu'
  · rw [← hu',show t = 1 by linarith,zero_mul,zero_add,one_mul]
    exact add_lt_add_right hf.tip _
  linarith only [mul_lt_mul_of_pos_left a₁ hu',mul_le_mul_of_nonneg_left hf.tip.le ht,
    congrArg (fun z => z * (proj (-φ) (before s ℓ R)+U h (-score B (body s ℓ) 0)*cos φ)) he]

end Prismatoid.Native

end

/-! ## PrismatoidReversal -/

/-!
Reversing a travel chart. Reflect in a horizontal line, allowing
a vertical shift at a shared hinge. The same formulas also transport
locations more than a quarter-turn away from the start.
-/

noncomputable section

namespace Prismatoid.Reversal

open Set Real Petals Sectors ArcTest FanMotion Coordinates Native

variable {B A : Set Point} {x y k h t u v d : ℝ} {p a b : Point}

def mirror (k : ℝ) (p : Point) : Point := (p.1,k-p.2)
def back (x : ℝ) := 2*π-x

theorem back_back (x : ℝ) : back (back x) = x := sub_sub_cancel _ _
theorem back_zero : back 0 = 2*π := sub_zero _
theorem back_end : back (2*π) = 0 := sub_self _
theorem back_lt : back x < back y ↔ y < x := sub_lt_sub_iff_left _
theorem back_le : back x ≤ back y ↔ y ≤ x := sub_le_sub_iff_left _
theorem back_cos (x : ℝ) : cos (back x) = cos x := by simp [back,cos_sub]
theorem back_sin (x : ℝ) : sin (back x) = -sin x := by simp [back,sin_sub]

theorem twice (k : ℝ) (p : Point) : mirror k (mirror k p) = p := by simp [mirror]

theorem image_twice (k : ℝ) (A : Set Point) : mirror k '' (mirror k '' A) = A := by
  rw [image_image]
  simp [twice]

theorem member : mirror k p ∈ mirror k '' A ↔ p ∈ A := by
  constructor
  · rintro ⟨a,ha,he⟩
    rwa [← twice k p,← he,twice]
  · exact fun hp => mem_image_of_mem _ hp

theorem inv_member : mirror k p ∈ A ↔ p ∈ mirror k '' A := by
  constructor
  · intro h
    exact ⟨_,h,twice k p⟩
  · rintro ⟨a,ha,rfl⟩
    rwa [twice]

theorem mirror_sq (k : ℝ) (a b : Point) :
    FanMotion.sq (mirror k a - mirror k b) = FanMotion.sq (a-b) := by
  simp [FanMotion.sq,mirror]
  ring

theorem affine (k : ℝ) (a b : Point) (he : u+v = 1) :
    mirror k (u • a + v • b) = u • mirror k a + v • mirror k b := by
  rw [show v = 1-u by linarith]
  ext <;> simp [mirror]
  ring

theorem segment_image (k : ℝ) (a b : Point) :
    mirror k '' segment ℝ a b = segment ℝ (mirror k a) (mirror k b) := by
  ext p
  constructor
  · rintro ⟨_,⟨u,v,hu,hv,he,rfl⟩,rfl⟩
    exact ⟨u,v,hu,hv,he,(affine _ _ _ he).symm⟩
  · rintro ⟨u,v,hu,hv,he,rfl⟩
    exact ⟨_,⟨u,v,hu,hv,he,rfl⟩,affine _ _ _ he⟩

theorem seg_mem :
    mirror k p ∈ segment ℝ (mirror k a) (mirror k b) ↔ p ∈ segment ℝ a b := by
  rw [← segment_image,member]

theorem compact (hc : IsCompact A) (k : ℝ) : IsCompact (mirror k '' A) :=
  hc.image (by unfold mirror; fun_prop)

theorem convex (hc : Convex ℝ A) (k : ℝ) : Convex ℝ (mirror k '' A) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv he
  exact ⟨_,hc ha hb hu hv he,affine _ _ _ he⟩

theorem projection (x k : ℝ) (p : Point) :
    proj (back x) (mirror k p) = proj x p - k*sin x := by
  simp only [proj,mirror,back_cos,back_sin]
  ring

theorem negative (x k : ℝ) (p : Point) :
    proj (-x) (mirror k p) = proj x p - k*sin x := by
  simp only [proj,mirror,cos_neg,sin_neg]
  ring

theorem tangent_projection (x k : ℝ) (p : Point) :
    tangent (back x) (mirror k p) = k*cos x - tangent x p := by
  simp only [tangent,proj,mirror,cos_add_pi_div_two,sin_add_pi_div_two,back_cos,back_sin]
  ring

theorem supports :
    Supports (mirror k '' A) (back x) (mirror k a) ↔ Supports A x a := by
  constructor
  · intro ha
    refine ⟨member.mp ha.1,fun b hb => ?_⟩
    have he := ha.2 _ (mem_image_of_mem _ hb)
    rwa [projection,projection,sub_le_sub_iff_right] at he
  · intro ha
    refine ⟨member.mpr ha.1,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    rw [projection,projection]
    exact sub_le_sub_right (ha.2 _ hb) _

theorem incoming :
    Incoming (mirror k '' A) (back x) (mirror k a) ↔ Outgoing A x a := by
  constructor
  · intro ha
    refine ⟨supports.mp ha.1,fun b hb => ?_⟩
    have he := ha.2 _ (supports.mpr hb)
    rwa [tangent_projection,tangent_projection,sub_le_sub_iff_left] at he
  · intro ha
    refine ⟨supports.mpr ha.1,?_⟩
    rintro _ ⟨⟨b,hb,rfl⟩,he⟩
    rw [tangent_projection,tangent_projection]
    exact sub_le_sub_left (ha.2 _ (supports.mp ⟨member.mpr hb,he⟩)) _

theorem outgoing :
    Outgoing (mirror k '' A) (back x) (mirror k a) ↔ Incoming A x a := by
  rw [← incoming (k := k),image_twice,back_back,twice]

theorem shift (k x d : ℝ) (a : Point) :
    mirror k (a+frame x d 0) = mirror k a + frame (back x) d 0 := by
  ext <;> simp [mirror,frame,back_sin,back_cos]
  ring

theorem diff (k x : ℝ) (b a : Point) :
    difference (back x) (mirror k b) (mirror k a) = difference x b a := by
  rw [difference,projection,projection,difference]
  ring

theorem map_location (k : ℝ) (w : Location B A h x b a p t d) :
    Location (mirror k '' B) (mirror k '' A) h (back x)
      (mirror k b) (mirror k a) (mirror k p) t d := by
  refine ⟨supports.mpr w.base,supports.mpr w.lid,w.pos,w.le,?_,?_,?_⟩
  · rw [w.place,shift,affine k _ _ (show 1-t+t=1 by ring)]
  · rw [diff]
    exact w.amount
  · rw [diff]
    exact w.exact

theorem map_located (k : ℝ) (w : located B A h x p) :
    located (mirror k '' B) (mirror k '' A) h (back x) (mirror k p) := by
  obtain ⟨_,_,_,_,w⟩ := w
  exact ⟨_,_,_,_,map_location k w⟩

theorem score_eq (k : ℝ) (hb : Supports B x b) (ha : Supports A x a) :
    score (mirror k '' B) (mirror k '' A) (back x) = score B A x := by
  rw [Native.score_eq (supports.mpr hb) (supports.mpr ha),diff,Native.score_eq hb ha]

theorem top_eq (k h : ℝ) (hb : Supports B x b) (ha : Supports A x a) :
    top (mirror k '' B) (mirror k '' A) h (back x) (mirror k a) =
      mirror k (top B A h x a) := by
  rw [top,score_eq k hb ha,top,shift]

theorem in_face (k : ℝ) (hp : p ∈ face B A h x) :
    mirror k p ∈ face (mirror k '' B) (mirror k '' A) h (back x) := by
  obtain ⟨b,a,hb,ha,hp⟩ := mem_face.mp hp
  exact mem_face.mpr ⟨_,_,supports.mpr hb,supports.mpr ha,by rw [top_eq k h hb ha,seg_mem]; exact hp⟩

theorem face_image (k h x : ℝ) (B A : Set Point) :
    face (mirror k '' B) (mirror k '' A) h (back x) = mirror k '' face B A h x := by
  ext p
  constructor
  · intro hp
    apply inv_member.mp
    simpa only [image_twice,back_back] using in_face k hp
  · rintro ⟨q,hq,rfl⟩
    exact in_face _ hq

theorem clear (k : ℝ) (hc : Clears A B) : Clears (mirror k '' A) (mirror k '' B) := by
  obtain ⟨φ,hw,hm⟩ := hc
  refine ⟨-φ,by rwa [cos_neg],?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [negative,negative]
  exact sub_le_sub_right (hm _ ha _ hb) _

theorem strict (k : ℝ) (hc : StrictlyClears A B) :
    StrictlyClears (mirror k '' A) (mirror k '' B) := by
  obtain ⟨φ,hw,hm⟩ := hc
  refine ⟨-φ,by rwa [cos_neg],?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [negative,negative]
  exact sub_lt_sub_right (hm _ ha _ hb) _

theorem proj_end (p : Point) : proj (2*π) p = proj 0 p := by simp [proj]

theorem frame_end (u v : ℝ) : frame (2*π) u v = frame 0 u v := by simp [frame]

theorem support_end (A : Set Point) : support A (2*π) = support A 0 := by
  simp [support,show proj (2*π) = proj 0 by exact funext proj_end]

theorem score_end (B A : Set Point) : score B A (2*π) = score B A 0 := by
  simp [score,support_end]

theorem supports_end : Supports A (2*π) p ↔ Supports A 0 p := by
  simp only [Supports,proj_end]

theorem top_end (B A : Set Point) (h : ℝ) :
    top B A h (2*π) = top B A h 0 := by
  ext
  all_goals simp [top,score_end,frame_end]

theorem face_end (B A : Set Point) (h : ℝ) : face B A h (2*π) = face B A h 0 := by
  simp only [face,supports_end,top_end]

theorem normal_end : normal (2*π) = normal 0 := frame_end 1 0

theorem normal_neq (hx : x ∈ Ioo 0 (2*π)) : normal x ≠ normal 0 :=
  fun e => hx.1.ne' (normal_unique e (by linarith [hx.1,pi_pos]) (by linarith [hx.2]))

theorem backward_tip (hc : SmallTip B A h d v x) (k : ℝ)
    (hb : Supports B x b) (hk : k*sin d = 0) :
    SmallTip (mirror k '' B) (mirror k '' A) h (-d) v (back x) := by
  rintro _ ⟨⟨a,ha,rfl⟩,hw⟩
  have ha' := supports.mp (show Supports (mirror k '' A) (back x) (mirror k a)
    from ⟨member.mpr ha,hw⟩)
  rw [top_eq k h hb ha',negative,hk,sub_zero,cos_neg]
  exact hc _ ha'

end Prismatoid.Reversal

end

/-! ## PrismatoidReverseCycle -/

/-!
The reversed upper cap is again a closed cyclic list based at its
outgoing vertex. The shift parameter k is the tangential coordinate
of the original incoming vertex. In the unshared case k vanishes.
-/

noncomputable section

namespace Prismatoid.Reversal

open Set Real Petals Sectors ArcTest FanMotion Polygon Assembly

variable {s : Finset ℝ} {ℓ : ℝ → ℝ} {x y k : ℝ} {p : Point}

def turnBack (x : ℝ) := if x = 2*π then 2*π else back x
def rev (s : Finset ℝ) := s.image turnBack
def lengths (ℓ : ℝ → ℝ) (x : ℝ) := ℓ (turnBack x)
def shiftY (s : Finset ℝ) (ℓ : ℝ → ℝ) := (before s ℓ (2*π)).2

theorem turn_range (hx : x ∈ Ioc 0 (2*π)) : turnBack x ∈ Ioc 0 (2*π) := by
  unfold turnBack
  split
  · exact ⟨by linarith [pi_pos],le_rfl⟩
  · next h => exact ⟨sub_pos.mpr (hx.2.lt_of_ne h),sub_le_self _ hx.1.le⟩

theorem involution (hx : 0 < x) : turnBack (turnBack x) = x := by
  by_cases h : x = 2*π
  · simp [h,turnBack]
  · have he : back x ≠ 2*π := (sub_lt_self _ hx).ne
    simp [turnBack,h,he,back_back]

theorem full (c : Cycle s ℓ) (hi : x ∈ s) : x ∈ Ioc 0 (2*π) :=
  ⟨(c.strict _ hi).1,(c.cap.angle _ hi).2⟩

theorem inj (c : Cycle s ℓ) : Set.InjOn turnBack ↑s := by
  intro x hx y hy e
  simpa only [involution (full c hx).1,involution (full c hy).1] using congrArg turnBack e

theorem in_rev (c : Cycle s ℓ) (hx : 0 < x) : turnBack x ∈ rev s ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    have e : y = x := by
      simpa only [involution (full c hy).1,involution hx] using congrArg turnBack he
    exact e ▸ hy
  · exact fun h => Finset.mem_image_of_mem _ h

theorem in_rev_mid (c : Cycle s ℓ) (hx : x ∈ Ioo 0 (2*π)) :
    back x ∈ rev s ↔ x ∈ s := by
  simpa only [turnBack,ite_eq_right hx.2.ne] using in_rev c hx.1

theorem in_rev_end (c : Cycle s ℓ) : 2*π ∈ rev s ↔ 2*π ∈ s := by
  simpa only [turnBack,ite_true] using in_rev c (show 0 < 2*π by linarith [pi_pos])

theorem turn_sin (x : ℝ) : sin (turnBack x) = -sin x := by
  unfold turnBack
  split
  · next h => simp [h]
  · exact back_sin x

theorem turn_cos (x : ℝ) : cos (turnBack x) = cos x := by
  unfold turnBack
  split
  · next h => simp [h]
  · exact back_cos x

theorem reverse_cycle (c : Cycle s ℓ) : Cycle (rev s) (lengths ℓ) := by
  have hp (i) (hi : i ∈ rev s) : i ∈ Ioc 0 (2*π) ∧ 0 < lengths ℓ i := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    rw [lengths,involution (full c hx).1]
    exact ⟨turn_range (full c hx),(c.strict _ hx).2⟩
  refine ⟨⟨fun i hi => (hp i hi).2.le,fun i hi => ⟨(hp i hi).1.1.le,(hp i hi).1.2⟩,?_,?_⟩,
    fun i hi => ⟨(hp i hi).1.1,(hp i hi).2⟩⟩
  · rw [rev,Finset.sum_image (inj c),← neg_zero,← c.cap.closedX,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp [lengths,involution (full c hi).1,turn_sin]
  · rw [rev,Finset.sum_image (inj c),← c.cap.closedY]
    apply Finset.sum_congr rfl
    intro i hi
    simp [lengths,involution (full c hi).1,turn_cos]

theorem seam (c : Cycle s ℓ) :
    before s ℓ (2*π) = (0,shiftY s ℓ) := by
  have hs := c.incoming_seam.1
  have h₀ := Native.at_zero c
  have he := (hs.2 _ h₀.1).antisymm (h₀.2 _ hs.1)
  exact Prod.ext (by simpa [proj] using he.symm) rfl

theorem no_shift (c : Cycle s ℓ) (hu : 2*π ∉ s) : shiftY s ℓ = 0 := by
  rw [shiftY,← no_step hu,c.finish]
  rfl

theorem mirrored_seam (c : Cycle s ℓ) (a : Point) :
    mirror (shiftY s ℓ) a = mirror 0 (a - before s ℓ (2*π)) := by
  rw [seam c]
  ext <;> simp [mirror]

theorem mirror_sum (s : Finset ℝ) (f : ℝ → Point) :
    mirror 0 (∑ i ∈ s, f i) = ∑ i ∈ s, mirror 0 (f i) := by
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,mirror,Finset.sum_neg_distrib]

theorem mirror_edge (i v : ℝ) :
    frame (turnBack i) 0 v = mirror 0 (-frame i 0 v) := by
  ext <;> simp [frame,turn_cos,turn_sin,mirror]

theorem before_back (c : Cycle s ℓ) (hx : x ∈ Ico 0 (2*π)) :
    before (rev s) (lengths ℓ) (back x) = mirror (shiftY s ℓ) (afterVertex s ℓ x) := by
  rw [mirrored_seam c]
  simp only [before,afterVertex,chain]
  rw [rev,Finset.sum_image (inj c),
    ← Finset.sum_sub_distrib,mirror_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [id,lengths,involution (full c hi).1]
  rcases (full c hi).2.eq_or_lt with he | he
  · have hn : ¬2*π < back x := not_lt.mpr (sub_le_self _ hx.1)
    simp [he,turnBack,hn,hx.2.not_ge,mirror]
    rfl
  · rw [mirror_edge]
    simp only [show turnBack i = back i by simp [turnBack,he.ne],back_lt]
    rcases le_or_gt i x with h | h
    · simp [h,h.not_gt,he,mirror]
      rfl
    · simp [h,h.not_ge,he]

theorem after_back (c : Cycle s ℓ) (hx : x ∈ Ioc 0 (2*π)) :
    afterVertex (rev s) (lengths ℓ) (back x) = mirror (shiftY s ℓ) (before s ℓ x) := by
  rw [mirrored_seam c]
  simp only [before,afterVertex,chain]
  rw [rev,Finset.sum_image (inj c),
    ← Finset.sum_sub_distrib,mirror_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [id,lengths,involution (full c hi).1]
  rcases (full c hi).2.eq_or_lt with he | he
  · have hn : ¬2*π ≤ back x := (sub_lt_self _ hx.1).not_ge
    simp [he,turnBack,hn,hx.2.not_gt,mirror]
    rfl
  · rw [mirror_edge]
    simp only [show turnBack i = back i by simp [turnBack,he.ne],back_le]
    rcases lt_or_ge i x with h | h
    · simp [h,h.not_ge,he,mirror]
      rfl
    · simp [h,h.not_gt,he]

theorem trivial_prefix (c : Cycle s ℓ) (hx : x ∉ Ioc 0 (2*π)) : before s ℓ x = 0 := by
  rcases le_or_gt x 0 with h | h
  · apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (not_lt.mpr (h.trans (full c hi).1.le))
  · have he : 2*π < x := lt_of_not_ge (fun he => hx ⟨h,he⟩)
    rw [← c.finish]
    apply Finset.sum_congr rfl
    intro i hi
    simp [(full c hi).2,(full c hi).2.trans_lt he]

theorem after_mem (c : Cycle s ℓ) (hx : x ∈ Ico 0 (2*π)) :
    afterVertex s ℓ x ∈ body s ℓ := (c.outgoing hx).1.1

theorem back_range (hx : x ∈ Ioc 0 (2*π)) : back x ∈ Ico 0 (2*π) :=
  ⟨sub_nonneg.mpr hx.2,sub_lt_self _ hx.1⟩

theorem back_range' (hx : x ∈ Ico 0 (2*π)) : back x ∈ Ioc 0 (2*π) :=
  ⟨sub_pos.mpr hx.2,sub_le_self _ hx.1⟩

theorem body_image (c : Cycle s ℓ) :
    body (rev s) (lengths ℓ) = mirror (shiftY s ℓ) '' body s ℓ := by
  have hc := reverse_cycle c
  apply Subset.antisymm
  · apply convexHull_min _ (Reversal.convex (Polygon.convex _ _) _)
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ Ioc 0 (2*π)
    · refine ⟨_,after_mem c (back_range hx),?_⟩
      rw [← before_back c (back_range hx),back_back]
    · rw [trivial_prefix hc hx]
      exact ⟨_,before_mem s ℓ (2*π),by rw [seam c]; simp [mirror]⟩
  · apply image_subset_iff.mpr
    apply convexHull_min
    · rintro _ ⟨x,rfl⟩
      change mirror _ _ ∈ body _ _
      by_cases hx : x ∈ Ioc 0 (2*π)
      · rw [← after_back c hx]
        exact after_mem hc (back_range hx)
      · rw [trivial_prefix c hx,← c.start,← before_back c ⟨le_rfl,by linarith [pi_pos]⟩]
        exact before_mem _ _ _
    · intro a ha b hb u v hu hv he
      change mirror _ (u • a + v • b) ∈ body _ _
      rw [affine _ _ _ he]
      exact Polygon.convex _ _ ha hb hu hv he

theorem rev_reflect (k σ v : ℝ) (a : Point) (hs : k = 0 ∨ σ = 0) :
    reflect (-σ) v (mirror k a) = mirror k (reflect σ v a) := by
  rcases hs with rfl | rfl <;> ext <;> simp [mirror,reflect]
  all_goals ring

theorem lid_image (c : Cycle s ℓ) {σ : ℝ} (v : ℝ) (hs : 2*π ∉ s ∨ σ = 0) :
    lid (rev s) (lengths ℓ) id (-σ) v = mirror (shiftY s ℓ) '' lid s ℓ id σ v := by
  have he := hs.imp_left (no_shift c)
  rw [Reflection.lid_image,Reflection.lid_image,body_image c,image_image,image_image]
  exact congrArg (fun f => f '' body s ℓ) (funext (fun a => rev_reflect _ _ _ a he))

theorem reverse_endpoints (c : Cycle s ℓ) (hx : x ∈ Ioc 0 (2*π)) :
    before (rev s) (lengths ℓ) (turnBack x) = mirror (shiftY s ℓ) (afterVertex s ℓ x) ∧
    afterVertex (rev s) (lengths ℓ) (turnBack x) = mirror (shiftY s ℓ) (before s ℓ x) := by
  rcases hx.2.eq_or_lt with he | he
  · subst x
    have hb := before_back c (show 0 ∈ Ico 0 (2*π) from ⟨le_rfl,by linarith [pi_pos]⟩)
    have ha := after_back c (show 2*π ∈ Ioc 0 (2*π) from ⟨hx.1,le_rfl⟩)
    rw [back_zero,c.start] at hb
    rw [back_end,(reverse_cycle c).start] at ha
    rw [turnBack,ite_eq_left rfl,c.finish,(reverse_cycle c).finish]
    exact ⟨hb,ha⟩
  · rw [turnBack,ite_eq_right he.ne]
    exact ⟨before_back c ⟨hx.1.le,he⟩,after_back c hx⟩

theorem hinge_image (c : Cycle s ℓ) {σ : ℝ} (v : ℝ) (hs : 2*π ∉ s ∨ σ = 0)
    (hx : x ∈ Ioc 0 (2*π)) :
    Reflection.hinge (rev s) (lengths ℓ) (-σ) v (turnBack x) =
      mirror (shiftY s ℓ) '' Reflection.hinge s ℓ σ v x := by
  obtain ⟨h₁,h₂⟩ := reverse_endpoints c hx
  have he := hs.imp_left (no_shift c)
  rw [Reflection.hinge,Reflection.hinge,segment_image,h₁,h₂,
    rev_reflect _ _ _ _ he,rev_reflect _ _ _ _ he,segment_symm]

end Prismatoid.Reversal

end

/-! ## PrismatoidEvents -/

/-!
The cyclic event lists in the chart of the chosen bottom edge.
Both ends of the chart are inserted as sentinels. They already
belong to the chosen bottom edge. In the upper list they can be
artificial. They are never counted as new upper triangles.
-/

noncomputable section

namespace Prismatoid.Events

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal

variable {B A : Set Point} {s t : Finset ℝ} {ℓ : ℝ → ℝ}
variable {x y L R i j k : ℝ} {a b : Point}

def Full (B : Set Point) := ∀ x, ∃ a ∈ B, ∃ b ∈ B, proj x a < proj x b

theorem Full.mirror (w : Full B) (k : ℝ) : Full (Reversal.mirror k '' B) := by
  intro x
  obtain ⟨a,ha,b,hb,he⟩ := w (-x)
  refine ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,?_⟩
  simpa only [neg_neg] using
    (show proj (- -x) (Reversal.mirror k a) < proj (- -x) (Reversal.mirror k b) by
      rw [negative,negative]
      exact sub_lt_sub_right he _)

theorem Full.apart (w : Full B) (h : Supports B x a) (h' : Supports B (x+π) a) : False := by
  obtain ⟨b,hb,c,hc,he⟩ := w x
  have hm : ∀ p, proj (x+π) p = -proj x p := by
    intro p
    simp [proj]
    ring
  have hh := h'.2 b hb
  rw [hm,hm,neg_le_neg_iff] at hh
  exact (hh.trans_lt (he.trans_le (h.2 _ hc))).false

theorem Full.width (w : Full B) (hl : L ≤ R)
    (h : ∀ x ∈ Icc L R, Supports B x a) : R-L < π := by
  by_contra! hw
  exact w.apart (h L ⟨le_rfl,hl⟩) (h (L+π) ⟨by linarith [pi_pos],by linarith⟩)

def closed (s : Finset ℝ) := insert 0 (insert (2*π) s)
def reverse (s : Finset ℝ) := s.image back

structure ListOK (s : Finset ℝ) : Prop where
  start : 0 ∈ s
  stop : 2*π ∈ s
  range : ∀ x ∈ s, x ∈ Icc 0 (2*π)

structure Gap (s : Finset ℝ) (L R : ℝ) : Prop where
  left : L ∈ s
  right : R ∈ s
  order : L < R
  empty : ∀ x ∈ s, x < R → x ≤ L

theorem Gap.unique (w : Gap s L R) (w' : Gap s i j)
    (h : x ∈ Ioo L R) (h' : x ∈ Ioo i j) : L = i ∧ R = j := by
  have hL := (w'.empty _ w.left (h.1.trans h'.2)).antisymm (w.empty _ w'.left (h'.1.trans h.2))
  refine ⟨hL,?_⟩
  rcases lt_trichotomy R j with hu | hu | hu
  · exact (w'.order.not_ge (by linarith [w'.empty _ w.right hu,w.order])).elim
  · exact hu
  · exact (w.order.not_ge (by linarith [w.empty _ w'.right hu,w'.order])).elim

theorem Gap.not_mem (w : Gap s L R) (h : x ∈ Ioo L R) : x ∉ s :=
  fun hm => h.1.not_ge (w.empty x hm h.2)

theorem reverse_mem : back x ∈ reverse s ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    have e : y = x := by simpa only [back_back] using congrArg back he
    exact e ▸ hy
  · exact fun h => Finset.mem_image_of_mem _ h

theorem reverse_iff : x ∈ reverse s ↔ back x ∈ s := by
  simpa only [back_back] using (reverse_mem (x := back x) (s := s))

theorem ListOK.rev (c : ListOK s) : ListOK (reverse s) := by
  refine ⟨reverse_iff.mpr (by rw [back_zero]; exact c.stop),
          reverse_iff.mpr (by rw [back_end]; exact c.start),?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨sub_nonneg.mpr (c.range _ hy).2,sub_le_self _ (c.range _ hy).1⟩

theorem Gap.rev (w : Gap s L R) : Gap (reverse s) (back R) (back L) := by
  refine ⟨reverse_mem.mpr w.right,reverse_mem.mpr w.left,back_lt.mpr w.order,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact fun h => back_le.mpr (le_of_not_gt fun h' => (back_lt.mp h).not_ge (w.empty _ hy h'))

theorem ListOK.pair (c : ListOK s) (hx : x ∈ Ioo 0 (2*π)) (hn : x ∉ s) :
    ∃ L R, Gap s L R ∧ x ∈ Ioo L R := by
  obtain ⟨L,hL,hm⟩ := (s.filter (· < x)).exists_max_image id
    ⟨_,Finset.mem_filter.mpr ⟨c.start,hx.1⟩⟩
  obtain ⟨R,hR,hn'⟩ := (s.filter (x < ·)).exists_min_image id
    ⟨_,Finset.mem_filter.mpr ⟨c.stop,hx.2⟩⟩
  obtain ⟨hl,h₁⟩ := Finset.mem_filter.mp hL
  obtain ⟨hr,h₂⟩ := Finset.mem_filter.mp hR
  refine ⟨L,R,⟨hl,hr,h₁.trans h₂,?_⟩,h₁,h₂⟩
  intro i hi hi'
  rcases lt_trichotomy i x with h | h | h
  · exact hm i (Finset.mem_filter.mpr ⟨hi,h⟩)
  · exact (hn (h ▸ hi)).elim
  exact (hi'.not_ge (hn' i (Finset.mem_filter.mpr ⟨hi,h⟩))).elim

theorem closed_ok (c : Cycle s ℓ) : ListOK (closed s) := by
  refine ⟨by simp [closed],by simp [closed],?_⟩
  intro i hi
  simp only [closed,Finset.mem_insert] at hi
  rcases hi with e | e | h
  · exact ⟨e.ge,by linarith [pi_pos]⟩
  · exact ⟨by linarith [pi_pos],e.le⟩
  · exact c.cap.angle _ h

theorem in_closed (hx : x ∈ Ioo 0 (2*π)) : x ∈ closed s ↔ x ∈ s := by
  simp [closed,hx.1.ne',hx.2.ne]

theorem closed_rev (c : Cycle s ℓ) : closed (rev s) = reverse (closed s) := by
  ext i
  have h := closed_ok c
  have h' := closed_ok (reverse_cycle c)
  by_cases hl : i = 0
  · rw [hl]
    exact iff_of_true h'.start h.rev.start
  by_cases hr : i = 2*π
  · rw [hr]
    exact iff_of_true h'.stop h.rev.stop
  by_cases ho : i ∈ Icc 0 (2*π)
  · have hx : i ∈ Ioo 0 (2*π) := ⟨ho.1.lt_of_ne (Ne.symm hl),ho.2.lt_of_ne hr⟩
    have hy : back i ∈ Ioo 0 (2*π) := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
    rw [in_closed hx,reverse_iff,in_closed hy,← in_rev_mid c hy,back_back]
  · exact iff_of_false (fun hi => ho (h'.range i hi)) (fun hi => ho (h.rev.range i hi))

theorem Gap.vertex (w : Gap (closed s) L R) (c : Cycle s ℓ) :
    ∀ x ∈ Icc L R, Supports (body s ℓ) x (before s ℓ R) := by
  have hL := (closed_ok c).range _ w.left
  have hR := (closed_ok c).range _ w.right
  intro x hx
  rcases hx.2.eq_or_lt with e | h
  · rw [e]
    exact c.exposed hR
  · rw [← after_eq_before h (fun i hi h' => (w.empty i
      (by simp [closed,hi]) h').trans hx.1)]
    exact (c.outgoing ⟨hL.1.trans hx.1,h.trans_le hR.2⟩).1

theorem Gap.width (w : Gap (closed s) L R) (c : Cycle s ℓ) (hf : Full (body s ℓ)) :
    R-L < π := hf.width w.order.le (w.vertex c)

theorem precedes (hL : L ∈ s) (hi : i ∈ s) (hx : L < i) :
    ∃ R, Gap s L R ∧ R ≤ i := by
  obtain ⟨R,hR,hm⟩ := (s.filter (L < ·)).exists_min_image id
    ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩⟩
  obtain ⟨hr,he⟩ := Finset.mem_filter.mp hR
  exact ⟨R,⟨hL,hr,he,fun j hj h => le_of_not_gt (fun h' =>
    h.not_ge (hm j (Finset.mem_filter.mpr ⟨hj,h'⟩)))⟩,hm i (Finset.mem_filter.mpr ⟨hi,hx⟩)⟩

theorem follows (hi : i ∈ s) (hR : R ∈ s) (hx : i < R) :
    ∃ L, Gap s L R ∧ i ≤ L := by
  obtain ⟨L,hL,hm⟩ := (s.filter (· < R)).exists_max_image id
    ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩⟩
  obtain ⟨hl,he⟩ := Finset.mem_filter.mp hL
  exact ⟨L,⟨hl,hR,he,fun j hj h => hm j (Finset.mem_filter.mpr ⟨hj,h⟩)⟩,
    hm i (Finset.mem_filter.mpr ⟨hi,hx⟩)⟩

theorem Gap.left_mark (w : Gap s L R) (hi : i ∈ t) (hx : i ∈ Ioo L R) :
    Marks.marked s t L := by
  obtain ⟨j,hj,hmin⟩ := (t.filter (L < ·)).exists_min_image id
    ⟨i,Finset.mem_filter.mpr ⟨hi,hx.1⟩⟩
  obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hj
  have hji : j ≤ i := hmin _ (Finset.mem_filter.mpr ⟨hi,hx.1⟩)
  have hr := hji.trans_lt hx.2
  refine ⟨w.left,Or.inr ⟨j,hm,w.not_mem ⟨hl,hr⟩,Or.inl ?_⟩⟩
  intro z hz h
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rcases Finset.mem_union.mp hz with hb | ha
    · exact w.not_mem ⟨h₁,h₂.trans hr⟩ hb
    · exact h₂.not_ge (hmin z (Finset.mem_filter.mpr ⟨ha,h₁⟩))
  · exact (hl.trans (h₁.trans h₂)).false

theorem reverse_union (s t : Finset ℝ) : reverse (s ∪ t) = reverse s ∪ reverse t :=
  Finset.image_union _ _

theorem between : Marks.between (back x) (back y) (back i) ↔ Marks.between x y i := by
  simp only [Marks.between,back_lt]
  tauto

theorem neighbor (h : Marks.neighbor s t x y) :
    Marks.neighbor (reverse s) (reverse t) (back x) (back y) := by
  rw [Marks.neighbor,← reverse_union]
  rcases h with h | h
  · left
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact fun hm => h i hi (between.mp hm)
  · right
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    intro hx hy
    exact between.mpr (h i hi (fun e => hx (congrArg back e)) (fun e => hy (congrArg back e)))

theorem reverse_reverse (s : Finset ℝ) : reverse (reverse s) = s := by
  ext
  rw [reverse_iff,reverse_mem]

theorem mark_back (h : Marks.marked s t x) :
    Marks.marked (reverse s) (reverse t) (back x) := by
  refine ⟨reverse_mem.mpr h.1,?_⟩
  rcases h.2 with h | ⟨y,hy,hn,hm⟩
  · exact Or.inl (reverse_mem.mpr h)
  · exact Or.inr ⟨_,reverse_mem.mpr hy,mt reverse_mem.mp hn,neighbor hm⟩

theorem Gap.right_mark (w : Gap s L R) (hi : i ∈ t) (hx : i ∈ Ioo L R) :
    Marks.marked s t R := by
  simpa only [reverse_reverse,back_back] using mark_back (w.rev.left_mark (reverse_mem.mpr hi)
    ⟨back_lt.mpr hx.2,back_lt.mpr hx.1⟩)

end Prismatoid.Events

end

/-! ## PrismatoidBase -/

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

end

/-! ## PrismatoidChart -/

/-!
Normalized input for the prescribed-base construction. The upper
polygon starts at zero, and the chosen bottom edge has normal zero.
The sentinel 2π duplicates that bottom edge. The maximum criterion
is imposed only at marked events. The proofs below transfer it to
the reverse chart and obtain all required unmarked-edge bounds.
When the upper set has no area we take the strongest possible
bound over all bottom events. In this case we omit the lid.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals ArcTest FanMotion Polygon Reversal Coordinates Events Native

structure Chart where
  B : Set Point
  t : Finset ℝ
  base : Events.Base B t
  s : Finset ℝ
  ℓ : ℝ → ℝ
  cap : Cycle s ℓ
  guard : Full (body s ℓ) ∨ ∀ x ∈ t, score B (body s ℓ) 0 ≤ score B (body s ℓ) x
  best : ∀ x, Marks.marked t (closed s) x →
    score B (body s ℓ) 0 ≤ score B (body s ℓ) x

namespace Chart

variable (c : Chart) {x y h η σ L R d : ℝ} {p a b : Point}

def A := body c.s c.ℓ
def g := score c.B c.A
def G := c.g 0
def v (h : ℝ) := rootOffset c.B c.A h
def home (h x : ℝ) := face c.B c.A h x
def capImage (h σ : ℝ) := lid c.s c.ℓ id σ (c.v h)
def rim (h σ η : ℝ) := Reflection.hinge c.s c.ℓ σ (c.v h) η
def k := shiftY c.s c.ℓ
def swap := mirror c.k

theorem base_pt (x : ℝ) : ∃ b, Supports c.B x b :=
  support_exists c.base.compact c.base.exists_pt x

theorem upper_pt (x : ℝ) : ∃ a, Supports c.A x a :=
  support_exists (Polygon.compact _ _) ⟨_,before_mem _ _ 0⟩ x

theorem start_A : Supports c.A 0 0 := Native.at_zero c.cap

theorem swap_swap (p : Point) : c.swap (c.swap p) = p := twice c.k p

theorem zero_k (hu : 2*π ∉ c.s) : c.k = 0 := no_shift c.cap hu

theorem score_mirror (x : ℝ) :
    score (c.swap '' c.B) (body (rev c.s) (lengths c.ℓ)) (back x) = c.g x := by
  obtain ⟨b,hb⟩ := c.base_pt x
  obtain ⟨a,ha⟩ := c.upper_pt x
  rw [body_image c.cap]
  exact Reversal.score_eq c.k hb ha

def flip : Chart where
  B := c.swap '' c.B
  t := reverse c.t
  base := c.base.rev c.k
  s := rev c.s
  ℓ := lengths c.ℓ
  cap := reverse_cycle c.cap
  guard := by
    rcases c.guard with h | h
    · exact Or.inl (by rw [body_image c.cap]; exact h.mirror c.k)
    right
    intro x hx
    have he := c.score_mirror (back x)
    rw [back_back] at he
    have hz := c.score_mirror 0
    rw [back_zero,score_end] at hz
    rw [he,hz]
    exact h _ (reverse_iff.mp hx)
  best := by
    intro x hx
    rw [closed_rev c.cap] at hx
    have hh := mark_back hx
    rw [reverse_reverse,reverse_reverse] at hh
    have he := c.score_mirror (back x)
    rw [back_back] at he
    have hz := c.score_mirror 0
    rw [back_zero,score_end] at hz
    rw [he,hz]
    exact c.best _ hh

theorem flip_A : c.flip.A = c.swap '' c.A := body_image c.cap

theorem mirrored (hf : Full c.A) : Full c.flip.A := by
  rw [c.flip_A]; exact hf.mirror c.k

theorem flip_B : c.flip.B = c.swap '' c.B := rfl

theorem flip_g (x : ℝ) : c.flip.g (back x) = c.g x := c.score_mirror x

theorem flip_G : c.flip.G = c.G := by
  have h := c.flip_g 0
  rw [back_zero,g,score_end] at h
  exact h

theorem flip_v (h : ℝ) : c.flip.v h = c.v h := congrArg (Development.offset h) c.flip_G

theorem flip_home (h x : ℝ) : c.flip.home h (back x) = c.swap '' c.home h x := by
  rw [home,c.flip_A,c.flip_B]
  exact face_image c.k h x c.B c.A

theorem flip_lid (h : ℝ) (hs : 2*π ∉ c.s ∨ σ = 0) :
    c.flip.capImage h (-σ) = c.swap '' c.capImage h σ := by
  rw [capImage,c.flip_v]
  exact Reversal.lid_image c.cap _ hs

theorem flip_rim (h : ℝ) (hs : 2*π ∉ c.s ∨ σ = 0) (hx : x ∈ Ioc 0 (2*π)) :
    c.flip.rim h (-σ) (turnBack x) = c.swap '' c.rim h σ x := by
  rw [rim,c.flip_v]
  exact hinge_image c.cap _ hs hx

theorem flip_tip (ht : SmallTip c.B c.A h d (c.v h) x) (hk : c.k*sin d = 0) :
    SmallTip c.flip.B c.flip.A h (-d) (c.flip.v h) (back x) := by
  obtain ⟨_,hb⟩ := c.base_pt x
  rw [c.flip_B,c.flip_A,c.flip_v]
  exact backward_tip ht _ hb hk

theorem between (hx : x ∈ c.t) (hp : c.g x < c.G) :
    ∃ L R, BetweenMarks c.B c.s c.ℓ L x R := by
  have hm : ¬Marks.marked c.t (closed c.s) x := fun h => hp.not_ge (c.best _ h)
  have hn : x ∉ closed c.s := fun h => hm ⟨hx,Or.inl h⟩
  have h₀ := c.base.list.range _ hx
  have h₁ : x ∈ Ioo 0 (2*π) := ⟨h₀.1.lt_of_ne (by rintro rfl; exact hn (closed_ok c.cap).start),
    h₀.2.lt_of_ne (by intro e; rw [e] at hn; exact hn (closed_ok c.cap).stop)⟩
  obtain ⟨a,b,hg,h⟩ := (closed_ok c.cap).pair h₁ hn
  have hh (i : ℝ) (hi : i ∈ closed c.s) (hl : a < i) : b ≤ i :=
    le_of_not_gt (fun hr => hl.not_ge (hg.empty _ hi hr))
  obtain ⟨L,R,hL,hR,_,hl,hr,_,hw,he⟩ := Marks.enclose hg.left hg.right
    (hg.width c.cap (c.guard.resolve_right (fun he => hp.not_ge (he _ hx)))) hh hx h.1 h.2 hm
  exact ⟨L,R,c.cap,c.base.compact,c.base.exists_pt,(c.base.list.range _ hL.1).1,
    (c.base.list.range _ hR.1).2,hl,hr,hw,fun _ hi => he _ (by simp [closed,hi]),
    c.best _ hL,c.best _ hR⟩

theorem minimum (hG : 0 ≤ c.G) (hx : x ∈ c.t) : c.G ≤ c.g x := by
  by_contra! hp
  obtain ⟨_,_,w⟩ := c.between hx hp
  exact hp.not_ge (w.nonnegative hG)

theorem tilt_clear (hh : 0 < h) (hc : ∀ i ∈ c.s, σ ≤ i ∧ i ≤ 2*π+σ)
    (hx : x ∈ c.t) (hn : x < π/2) (hs : σ ≤ x) (hp : c.g x < c.G) :
    StrictlyClears (c.home h x) (c.capImage h σ) := by
  obtain ⟨_,_,w⟩ := c.between hx hp
  exact w.clear hh hc hn hs hp

theorem roof_zero (hh : 0 < h) (hc : ∀ i ∈ c.s, σ ≤ i ∧ i ≤ 2*π+σ) :
    Roof c.B c.s c.ℓ h 0 σ (c.v h) := by
  obtain ⟨_,hb⟩ := c.base_pt 0
  exact flat_roof hh c.cap hc hb

theorem flat_clear (hh : 0 < h) (hc : ∀ i ∈ c.s, σ ≤ i ∧ i ≤ 2*π+σ)
    (hx : x ∈ c.t) (hm : x ∈ Ioo 0 (2*π)) (hn : x ≤ 3*π/2) (hs : σ ≤ x) :
    StrictlyClears (c.home h x) (c.capImage h σ) := by
  have w := c.roof_zero hh hc
  rw [← zero_add σ]
  rcases le_or_gt c.G (c.g x) with h | h
  · exact w.small (w.tip_front (normal_neq hm) h)
  rcases le_or_gt (π/2) x with ho | ho
  · exact w.small (w.tip_back (by rw [sub_zero]; exact cos_nonpos_of_pi_div_two_le_of_le ho (by linarith)))
  · rw [zero_add]
    exact c.tilt_clear hh hc hx ho hs h

end Chart

end Prismatoid

end

/-! ## PrismatoidWalk -/

/-!
A legal direction at a chosen marked edge. For the two-direction
case the comparison uses the length of the bottom edge. In the
one-direction case we construct the earlier mark, derive the
normal-cone width at the seam and apply the projection inequality.
-/

noncomputable section

namespace Prismatoid.Chart

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native
open Development

variable {c : Chart} {η u x y R : ℝ} {a b : Point}

structure Next (c : Chart) (η : ℝ) : Prop where
  unshared : 2*π ∉ c.s
  upper : η ∈ c.s
  first : ∀ i ∈ c.s, η ≤ i
  bottom : ∀ i ∈ c.t, 0 < i → η < i

def Eligible (c : Chart) (η : ℝ) :=
  Next c η ∧ (c.G+c.g η ≤ 0 ∨ ∀ b, Outgoing c.B 0 b → (-b).2 ≤ 0)

def MarkedRoot (c : Chart) :=
  2*π ∈ c.s ∨ (∃ η, Next c η) ∨ (∃ η, Next c.flip η)

theorem Next.pos (w : Next c η) : 0 < η := (c.cap.strict _ w.upper).1

theorem Next.lt (w : Next c η) : η < 2*π := w.bottom _ c.base.list.stop (by linarith [pi_pos])

theorem Next.gap (w : Next c η) : Gap (closed c.s) 0 η := by
  refine ⟨(closed_ok c.cap).start,by simp [closed,w.upper],w.pos,?_⟩
  intro i hi hi'
  simp only [closed,Finset.mem_insert] at hi
  rcases hi with e | e | h
  · exact e.le
  · exact (hi'.not_ge (w.lt.le.trans_eq e.symm)).elim
  · exact (hi'.not_ge (w.first _ h)).elim

theorem Next.short (w : Next c η) : η < π := by
  obtain ⟨R,hg,_⟩ := precedes c.base.list.start c.base.list.stop (by linarith [pi_pos])
  have hr := c.base.width hg
  rw [sub_zero] at hr
  exact (w.bottom _ hg.right hg.order).trans hr

theorem Next.apex (w : Next c η) (hx : x ∈ Icc 0 η) : Supports c.A x 0 :=
  Reflection.supports_zero c.cap (fun i hi =>
    ⟨hx.2.trans (w.first _ hi),by linarith [show i ≤ 2*π from (c.cap.cap.angle _ hi).2,hx.1]⟩)

theorem Next.from_origin (w : Next c η) : before c.s c.ℓ η = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact ite_eq_right (not_lt.mpr (w.first i hi))

theorem Next.startB (w : Next c η) (hb : Outgoing c.B 0 b)
    (hx : x ∈ Icc 0 η) : Supports c.B x b := by
  obtain ⟨R,hg,_⟩ := precedes c.base.list.start c.base.list.stop (by linarith [pi_pos])
  obtain ⟨b',hw⟩ := c.base.pivot _ _ hg
  rw [same_outgoing hb hw.first]
  exact hw.all _ ⟨hx.1,hx.2.trans (w.bottom _ hg.right hg.order).le⟩

theorem Next.score_at (w : Next c η) (hb : Outgoing c.B 0 b) (hx : x ∈ Icc 0 η) :
    c.g x = Development.gap (-b).1 (-b).2 x := by
  rw [g,Native.score_eq (w.startB hb hx) (w.apex hx),difference,← proj_sub,zero_sub,proj_gap]

theorem root_score (c : Chart) (hb : Supports c.B 0 b) : c.G = (-b).1 := by
  rw [G,g,Native.score_eq hb c.start_A,difference]
  simp [proj]

theorem Next.base_gap (w : Next c η) (hg : Gap c.t 0 R) : η < R :=
  w.bottom _ hg.right hg.order

theorem Next.width (w : Next c η) (hf : Full c.A) (hu : u ∈ c.s)
    (hl : ∀ i ∈ c.s, i ≤ u) : back u + η < π := by
  have he : u < 2*π := (Reversal.full c.cap hu).2.lt_of_ne (by
    intro e; exact w.unshared (e ▸ hu))
  have hz : 0 < back u := sub_pos.mpr he
  have hs : ∀ x ∈ Icc (-(back u)) η, Supports c.A x 0 := by
    intro x hx
    apply Reflection.supports_zero c.cap
    intro i hi
    exact ⟨hx.2.trans (w.first i hi),by unfold back at hx; linarith [hl i hi,hx.1]⟩
  linarith only [hf.width (show -(back u) ≤ η by linarith [w.pos]) hs]

theorem Next.last (w : Next c η) :
    ∃ u ∈ c.s, (∀ i ∈ c.s, i ≤ u) ∧ u ∈ Ioo 0 (2*π) := by
  obtain ⟨u,hu,hm⟩ := c.s.exists_max_image id ⟨η,w.upper⟩
  exact ⟨_,hu,hm,(Reversal.full c.cap hu).1,(Reversal.full c.cap hu).2.lt_of_ne
    (by intro e; exact w.unshared (e ▸ hu))⟩

theorem Next.other (w : Next c η) (hu : u ∈ c.s) (hl : ∀ i ∈ c.s, i ≤ u)
    (hx : u ∈ Ioo 0 (2*π)) (ht : ∀ i ∈ c.t, i < 2*π → i < u) :
    Next c.flip (back u) := by
  refine ⟨mt (in_rev_end c.cap).mp w.unshared,(in_rev_mid c.cap hx).mpr hu,?_,?_⟩
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (show i ∈ rev c.s from hi)
    have h : y ≠ 2*π := by intro e; exact w.unshared (e ▸ hy)
    rw [turnBack,ite_eq_right h]
    exact back_le.mpr (hl _ hy)
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (show i ∈ reverse c.t from hi)
    intro h
    exact back_lt.mpr (ht _ hy (sub_pos.mp h))

theorem Next.previous (w : Next c η) (hf : Full c.A) (hn : ¬∃ y, Next c.flip y) :
    ∃ δ, 0 < δ ∧ δ+η < π ∧ c.G ≤ c.g (back δ) ∧ Supports c.A (back δ) 0 := by
  obtain ⟨u,hu,hl,hx⟩ := w.last
  have he : ∃ i ∈ c.t, i < 2*π ∧ u ≤ i := by
    by_contra! hh
    exact hn ⟨_,w.other hu hl hx hh⟩
  obtain ⟨i,hi,hi',h'⟩ := he
  have hm : ∃ j, Marks.marked c.t (closed c.s) j ∧ u ≤ j ∧ j < 2*π := by
    by_cases hh : u ∈ c.t
    · exact ⟨u,⟨hh,Or.inl (by simp [closed,hu])⟩,le_rfl,hx.2⟩
    obtain ⟨L,R,hg,hw⟩ := c.base.list.pair hx hh
    have hr : R ≤ i := le_of_not_gt (fun he => hw.1.not_ge (h'.trans (hg.empty _ hi he)))
    exact ⟨R,hg.right_mark (by simp [closed,hu]) hw,hw.2.le,hr.trans_lt hi'⟩
  obtain ⟨j,hj,ho,hj'⟩ := hm
  refine ⟨back j,sub_pos.mpr hj',by linarith [back_le.mpr ho,w.width hf hu hl],?_⟩
  rw [back_back]
  refine ⟨c.best _ hj,?_⟩
  have hs : Supports c.A (-back j) 0 := by
    apply Reflection.supports_zero c.cap
    exact fun i hi => ⟨by linarith [(Reversal.full c.cap hi).1,show 0 < back j from sub_pos.mpr hj'],
      by unfold back; linarith [hl i hi]⟩
  have heq : proj (-back j) = proj j := by
    ext p
    simp [proj,back_cos,back_sin]
  simpa only [Supports,heq] using hs

theorem eligible_of_vertex (w : Next c η) (hb : Outgoing c.B 0 b)
    (h : c.G+c.g η ≤ 0 ∨ (-b).2 ≤ 0) : Eligible c η := by
  exact ⟨w,h.imp_right (fun hm _ hv => by rw [same_outgoing hv hb]; exact hm)⟩

theorem Next.single (w : Next c η) (hf : Full c.A) (hn : ¬∃ y, Next c.flip y) : Eligible c η := by
  obtain ⟨δ,hd,hw,hm,hs⟩ := w.previous hf hn
  obtain ⟨_,b,_,hb,_⟩ := (c.base.edge _ c.base.list.start).endpoints
  have he : c.G ≤ Development.gap (-b).1 (-b).2 (-δ) := by
    apply hm.trans
    rw [g,score,support_eq hs,← proj_gap,← zero_sub b,proj_sub]
    have hx (p : Point) : proj (-δ) p = proj (back δ) p := by simp [proj,back_cos,back_sin]
    rw [hx,hx]
    exact sub_le_sub_left (support_ge c.base.compact hb.1.1 _) _
  rw [c.root_score hb.1] at he
  apply eligible_of_vertex w hb
  rw [c.root_score hb.1,w.score_at hb ⟨w.pos.le,le_rfl⟩]
  exact Prescribed.direction_single hd w.pos hw he

theorem Next.double (w : Next c η) (w' : Next c.flip y) :
    Eligible c η ∨ Eligible c.flip y := by
  obtain ⟨a,b,ha,hb,ht⟩ := (c.base.edge _ c.base.list.start).endpoints
  have hm : Outgoing c.flip.B 0 (c.swap a) := by
    have hh := (Reversal.outgoing (k := c.k)).mpr (incoming_end.mpr ha)
    rw [back_end] at hh
    exact hh
  have he : (-b).2 + (-c.swap a).2 = -(tangent 0 b-tangent 0 a) := by
    simp [tangent,proj,swap,mirror,c.zero_k w.unshared]
    ring
  rcases Prescribed.direction_pair he (sub_pos.mpr ht) with h | h
  · exact Or.inl (eligible_of_vertex w hb (Or.inr h))
  · exact Or.inr (eligible_of_vertex w' hm (Or.inr h))

theorem next_twice (w : Next c.flip.flip η) : Next c η := by
  have hs : c.flip.flip.s = c.s := by
    change rev (rev c.s) = c.s
    unfold rev
    rw [Finset.image_image]
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
      rw [Function.comp_apply,involution (Reversal.full c.cap hj).1] at he
      exact he ▸ hj
    · intro hi
      exact Finset.mem_image.mpr ⟨i,hi,involution (Reversal.full c.cap hi).1⟩
  have ht : c.flip.flip.t = c.t := reverse_reverse _
  obtain ⟨hu,ha,hb,hc⟩ := w
  rw [hs] at hu ha hb
  rw [ht] at hc
  exact ⟨hu,ha,hb,hc⟩

theorem choose (w : MarkedRoot c) (ha : Full c.A) :
    2*π ∈ c.s ∨ (∃ η, Eligible c η) ∨ (∃ η, Eligible c.flip η) := by
  rcases w with h | h
  · exact Or.inl h
  right
  by_cases hf : ∃ η, Next c η
  · obtain ⟨η,hη⟩ := hf
    by_cases hr : ∃ y, Next c.flip y
    · obtain ⟨y,hy⟩ := hr
      exact (hη.double hy).imp (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)
    · exact Or.inl ⟨_,hη.single ha hr⟩
  · obtain ⟨y,hy⟩ := h.resolve_left hf
    exact Or.inr ⟨_,hy.single (c.mirrored ha) (fun ⟨_,w⟩ => hf ⟨_,next_twice w⟩)⟩

end Prismatoid.Chart

end

/-! ## PrismatoidPlan -/

/-!
A height-independent choice of connection. For each height derive
the actual hinge turn and reference directions, including the zero
turn. The branch deciding the first split is a comparison on the
footprints alone.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native
open Development

structure Plan (c : Chart) where
  η : ℝ
  b : Point
  start : Outgoing c.B 0 b
  choice : (η = 0 ∧ (Full c.A → 2*π ∈ c.s)) ∨ c.Eligible η

theorem Chart.plan (c : Chart) (h : c.MarkedRoot) (hf : Full c.A) : Nonempty (Plan c) ∨ Nonempty (Plan c.flip) := by
  rcases Chart.choose h hf with hs | ⟨η,he⟩ | ⟨η,he⟩
  · obtain ⟨_,b,_,hb,_⟩ := (c.base.edge _ c.base.list.start).endpoints
    exact Or.inl ⟨0,b,hb,Or.inl ⟨rfl,fun _ => hs⟩⟩
  · obtain ⟨_,b,_,hb,_⟩ := (c.base.edge _ c.base.list.start).endpoints
    exact Or.inl ⟨η,b,hb,Or.inr he⟩
  · obtain ⟨_,b,_,hb,_⟩ := (c.flip.base.edge _ c.flip.base.list.start).endpoints
    exact Or.inr ⟨η,b,hb,Or.inr he⟩

namespace Plan

variable {c : Chart} (w : Plan c) {h x y : ℝ}

def openTurn := 0 < w.η ∧ 0 < c.G + c.g w.η
def β (h : ℝ) := tilt h (-w.b).1 (-w.b).2 0 - tilt h (-w.b).1 (-w.b).2 w.η
def d (h : ℝ) := max 0 (w.β h)
def r (h : ℝ) := w.η+w.β h-w.d h
def σ (h : ℝ) := w.d h+w.r h
def hingeAngle := FanChain.Fan.lifted w.η
def lidAt (h : ℝ) := c.capImage h (w.σ h)
def hingeAt (h : ℝ) := c.rim h (w.σ h) w.hingeAngle

theorem eta_range : 0 ≤ w.η ∧ w.η < π := by
  rcases w.choice with ⟨hz,_⟩ | he
  · rw [hz]
    exact ⟨le_rfl,pi_pos⟩
  · exact ⟨he.1.pos.le,he.1.short⟩

theorem shared (he : w.η = 0) (hf : Full c.A) : 2*π ∈ c.s :=
  (w.choice.resolve_right (fun h => h.1.pos.ne' he)).2 hf

theorem unshared (he : 0 < w.η) : c.Next w.η :=
  (w.choice.resolve_left (fun h => he.ne' h.1)).1

theorem hinge_range : w.hingeAngle ∈ Ioc 0 (2*π) := by
  unfold hingeAngle FanChain.Fan.lifted
  rcases w.eta_range.1.eq_or_lt with he | he
  · rw [← he,ite_eq_right (lt_irrefl _),add_zero]
    exact ⟨two_pi_pos,le_rfl⟩
  · rw [ite_eq_left he]
    exact Reversal.full c.cap (w.unshared he).upper

theorem hinge_mem (hf : Full c.A) : w.hingeAngle ∈ c.s := by
  unfold hingeAngle FanChain.Fan.lifted
  rcases w.eta_range.1.eq_or_lt with he | he
  · rw [← he,ite_eq_right (lt_irrefl _),add_zero]
    exact w.shared he.symm hf
  · rw [ite_eq_left he]
    exact (w.unshared he).upper

theorem first (hx : x ∈ c.s) : w.η ≤ x := by
  rcases w.eta_range.1.eq_or_lt with he | he
  · exact he.ge.trans (c.cap.strict _ hx).1.le
  · exact (w.unshared he).first _ hx

theorem bottom (hx : x ∈ c.t) (hp : 0 < x) : w.η < x := by
  rcases w.eta_range.1.eq_or_lt with he | he
  · exact he.ge.trans_lt hp
  · exact (w.unshared he).bottom _ hx hp

theorem actual (h : ℝ) :
    tilt h (-w.b).1 (-w.b).2 0 = w.β h + tilt h (-w.b).1 (-w.b).2 w.η :=
  (sub_add_cancel _ _).symm

theorem actual_turn (hh : 0 < h) : w.β h = turn h (gap (-w.b).1 (-w.b).2) 0 w.η := by
  have he := turn_fixed_pair hh (-w.b).1 (-w.b).2 0 w.η
  unfold bearing at he
  unfold β
  linarith

theorem turn_at_pivot (hh : 0 < h) (he : 0 < w.η) :
    w.β h = angleAt h (relative c.A w.b) 0 w.η := by
  have ha : Supports (relative c.A w.b) 0 (-w.b) := by simpa using rel_support w.b c.start_A
  have hb : Supports (relative c.A w.b) w.η (-w.b) := by
    simpa using rel_support w.b ((w.unshared he).apex ⟨he.le,le_rfl⟩)
  have e := first_turn hh (rel_compact (Polygon.compact _ _) _) ha hb he w.eta_range.2
  exact sub_eq_iff_eq_add.mpr e

theorem turn_bounds (hh : 0 < h) (he : 0 < w.η) :
    -w.η < w.β h ∧ w.β h < w.η := by
  rw [w.actual_turn hh]
  simpa only [sub_zero] using turn_contraction hh (gap_cont (-w.b).1 (-w.b).2) he

theorem beta_zero (he : w.η = 0) (h : ℝ) : w.β h = 0 := by simp [β,he]

theorem coordinates (he : 0 < w.η) :
    c.G+c.g w.η = (-w.b).1+gap (-w.b).1 (-w.b).2 w.η := by
  rw [c.root_score w.start.1,(w.unshared he).score_at w.start ⟨he.le,le_rfl⟩]

theorem beta_nonpos (hh : 0 < h) (hn : ¬w.openTurn) : w.β h ≤ 0 := by
  rcases w.eta_range.1.eq_or_lt with he | he
  · exact (w.beta_zero he.symm h).le
  rw [w.actual_turn hh]
  apply adjacent_turn hh _ _ he w.eta_range.2
  have ht : c.G+c.g w.η ≤ 0 := le_of_not_gt (fun ho => hn ⟨he,ho⟩)
  rw [show gap (-w.b).1 (-w.b).2 0 = (-w.b).1 by simp [gap],← w.coordinates he]
  exact ht

theorem swing (hh : 0 < h) (ho : w.openTurn) : Swing c.B c.s c.ℓ h (w.β h) w.η w.b := by
  have he := w.unshared ho.1
  have hx := w.choice.resolve_left (fun h => ho.1.ne' h.1)
  refine ⟨c.cap,hh,ho.1,w.eta_range.2,w.start.1,he.startB w.start ⟨ho.1.le,le_rfl⟩,
    he.first,(hx.2.resolve_left ho.2.not_ge) w.b w.start,?_,w.actual h⟩
  exact ho.2.trans_eq (w.coordinates ho.1)

theorem flat (hh : 0 < h) (hn : ¬w.openTurn) : w.d h = 0 :=
  max_eq_left (w.beta_nonpos hh hn)

theorem raised (hh : 0 < h) (ho : w.openTurn) : w.d h = w.β h ∧ w.r h = w.η := by
  have e : w.d h = w.β h := max_eq_right (w.swing hh ho).bounds.1.le
  exact ⟨e,by rw [r,e,add_sub_cancel_right]⟩

theorem d_range (hh : 0 < h) : 0 ≤ w.d h ∧ w.d h < π/2 ∧ w.d h ≤ w.η := by
  by_cases ho : w.openTurn
  · obtain ⟨h₁,h₂,h₃⟩ := (w.swing hh ho).bounds
    rw [(w.raised hh ho).1]
    exact ⟨h₁.le,h₃,h₂.le⟩
  · rw [w.flat hh ho]
    exact ⟨le_rfl,by linarith [pi_pos],w.eta_range.1⟩

theorem r_range (hh : 0 < h) : 0 ≤ w.r h ∧ w.r h ≤ w.η ∧ (0 < w.η → 0 < w.r h) := by
  by_cases ho : w.openTurn
  · rw [(w.raised hh ho).2]
    exact ⟨ho.1.le,le_rfl,id⟩
  rw [r,w.flat hh ho,sub_zero]
  rcases w.eta_range.1.eq_or_lt with he | he
  · rw [w.beta_zero he.symm h,add_zero]
    exact ⟨he.le,le_rfl,id⟩
  · exact ⟨by linarith [(w.turn_bounds hh he).1],by linarith [w.beta_nonpos hh ho],
      fun _ => by linarith [(w.turn_bounds hh he).1]⟩

theorem sigma_eq (h : ℝ) : w.σ h = w.η + w.β h := by unfold σ r; ring

theorem sigma_shared (h : ℝ) (he : w.η = 0) : w.σ h = 0 := by
  rw [sigma_eq,beta_zero w he h,he,add_zero]

theorem root_case (h : ℝ) : 2*π ∉ c.s ∨ w.σ h = 0 := by
  rcases w.eta_range.1.eq_or_lt with e | e
  · exact Or.inr (w.sigma_shared h e.symm)
  · exact Or.inl (w.unshared e).unshared

theorem k_zero (hh : 0 < h) : c.k * sin (w.d h) = 0 := by
  rcases w.eta_range.1.eq_or_lt with e | e
  · have hd := (w.d_range hh).1.antisymm (by linarith [(w.d_range hh).2.2])
    rw [← hd,sin_zero,mul_zero]
  · rw [c.zero_k (w.unshared e).unshared,zero_mul]

theorem cone_forward (hh : 0 < h) (i : ℝ) (hi : i ∈ c.s) :
    w.d h ≤ i ∧ w.η ≤ i ∧ i ≤ 2*π+w.η := by
  have he := w.first hi
  exact ⟨(w.d_range hh).2.2.trans he,he,by
    linarith [w.eta_range.1,(Reversal.full c.cap hi).2]⟩

theorem cone_reverse (hh : 0 < h) (i : ℝ) (hi : i ∈ c.flip.s) :
    -w.d h ≤ i ∧ -w.η ≤ i ∧ i ≤ 2*π-w.η := by
  obtain ⟨hp,hs⟩ := Reversal.full c.flip.cap hi
  refine ⟨by linarith [(w.d_range hh).1],by linarith [w.eta_range.1],?_⟩
  rcases w.eta_range.1.eq_or_lt with hη | hη
  · linarith
  have he : i < 2*π := hs.lt_of_ne (by
    intro e
    subst i
    exact (w.unshared hη).unshared ((in_rev_end c.cap).mp hi))
  have hm : back i ∈ c.s := (in_rev_mid c.cap
      (show back i ∈ Ioo 0 (2*π) from ⟨sub_pos.mpr he,sub_lt_self _ hp⟩)).mp
    (by rw [back_back]; exact hi)
  have hl := w.first hm
  unfold back at hl
  linarith

theorem side_forward (hh : 0 < h) :
    (0 < w.r h ∧ w.r h ≤ w.η) ∨ (w.η ≤ w.r h ∧ w.r h ≤ 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := w.r_range hh
  rcases w.eta_range.1.eq_or_lt with e | e
  · exact Or.inr ⟨by linarith,by linarith⟩
  · exact Or.inl ⟨h₃ e,h₂⟩

theorem side_reverse (hh : 0 < h) : -w.η ≤ -w.r h ∧ -w.r h ≤ 0 :=
  ⟨neg_le_neg (w.r_range hh).2.1,neg_nonpos.mpr (w.r_range hh).1⟩

end Plan

end Prismatoid

end

/-! ## PrismatoidPlanRoof -/

/-!
Native faces of a chosen plan, for any positive height. This joins
the cyclic input, the reference direction and the turned or unturned
support proofs. Every non-root bottom face strictly clears the lid.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native
open Development

variable {c : Chart} (w : Plan c) {h x y : ℝ} {p a b : Point}

theorem roof (hh : 0 < h) : Roof c.B c.s c.ℓ h (w.d h) (w.r h) (c.v h) := by
  by_cases ho : w.openTurn
  · obtain ⟨hd,hr⟩ := w.raised hh ho
    rw [hd,hr]
    exact (w.swing hh ho).roof
  · rw [w.flat hh ho]
    obtain ⟨hr,hη,_⟩ := w.r_range hh
    exact c.roof_zero hh (fun i hi => ⟨hη.trans (w.first hi),
      by linarith [(Reversal.full c.cap hi).2]⟩)

theorem flip_lid (h : ℝ) :
    c.flip.capImage h (-w.d h + -w.r h) = c.swap '' w.lidAt h := by
  rw [← neg_add]
  exact c.flip_lid h (w.root_case h)

theorem flip_rim (h : ℝ) :
    c.flip.rim h (-w.d h + -w.r h) (FanChain.Fan.lifted (-w.η)) =
      c.swap '' w.hingeAt h := by
  have he : FanChain.Fan.lifted (-w.η) = turnBack w.hingeAngle := by
    rcases w.eta_range.1.eq_or_lt with h | h
    · simp [hingeAngle,FanChain.Fan.lifted,← h,turnBack]
    · have h' := (w.unshared h).lt
      simp [hingeAngle,FanChain.Fan.lifted,turnBack,h,h'.ne,not_lt.mpr (neg_nonpos.mpr h.le),
        back,sub_eq_add_neg]
  rw [he,← neg_add]
  exact c.flip_rim h (w.root_case h) w.hinge_range

theorem roof_flip (hh : 0 < h) :
    Roof c.flip.B c.flip.s c.flip.ℓ h (-w.d h) (-w.r h) (c.flip.v h) := by
  have hc := w.roof hh
  refine ⟨c.flip.cap,hh,rfl,by rw [cos_neg]; exact hc.cosine,?_,?_,?_⟩
  · exact Reflection.supports_zero c.flip.cap (fun i hi =>
      ⟨(w.cone_reverse hh i hi).1,by
        linarith [(w.d_range hh).2.2,(w.cone_reverse hh i hi).2.2]⟩)
  · rintro _ ⟨b,hb,rfl⟩
    rw [Chart.swap,negative,w.k_zero hh,sub_zero,cos_neg,c.flip_v]
    exact hc.lower _ hb
  · intro z hz
    change z ∈ c.flip.capImage h (-w.d h + -w.r h) at hz
    rw [w.flip_lid] at hz
    obtain ⟨q,hq,rfl⟩ := hz
    rw [Chart.swap,negative,w.k_zero hh,sub_zero,cos_neg,c.flip_v]
    exact hc.upper _ hq

theorem open_score (ho : w.openTurn) : 0 < c.G := by
  have he := w.choice.resolve_left (fun h => ho.1.ne' h.1)
  have hq := (he.2.resolve_left ho.2.not_ge) w.b w.start
  rw [c.root_score w.start.1]
  exact (Prescribed.positive_branch ho.1 w.eta_range.2 hq
    (ho.2.trans_eq (w.coordinates ho.1))).1

theorem small (hh : 0 < h) (hx : x ∈ c.t) (hr : x ∈ Ioo 0 (2*π)) (hs : c.G ≤ c.g x) :
    SmallTip c.B c.A h (w.d h) (c.v h) x := by
  by_cases ho : w.openTurn
  · rw [(w.raised hh ho).1]
    exact (w.swing hh ho).tip (w.bottom hx hr.1) hr.2 hs (c.base_pt x)
  · have hf := w.roof hh
    rw [w.flat hh ho] at hf ⊢
    exact hf.tip_front (normal_neq hr) hs

theorem marked_tip (hh : 0 < h) (hm : Marks.marked c.t (closed c.s) x)
    (hr : x ∈ Ioo 0 (2*π)) : SmallTip c.B c.A h (w.d h) (c.v h) x :=
  w.small hh hm.1 hr (c.best _ hm)

theorem opposite_tip (hh : 0 < h) (hm : Marks.marked c.flip.t (closed c.flip.s) x)
    (hr : x ∈ Ioo 0 (2*π)) : SmallTip c.flip.B c.flip.A h (-w.d h) (c.flip.v h) x := by
  have hs : c.G ≤ c.g (back x) := by
    rw [← c.flip_g,back_back,← c.flip_G]
    exact c.flip.best _ hm
  have ht := c.flip_tip (w.small hh (reverse_iff.mp hm.1)
    ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩ hs) (w.k_zero hh)
  rwa [back_back] at ht

theorem strict_home (hh : 0 < h) (hx : x ∈ c.t) (hr : x ∈ Ioo 0 (2*π)) :
    StrictlyClears (c.home h x) (w.lidAt h) := by
  by_cases ho : w.openTurn
  · exact (w.roof hh).small (w.small hh hx hr (c.minimum (w.open_score ho).le hx))
  have hs : w.σ h = w.r h := by rw [σ,w.flat hh ho,zero_add]
  obtain ⟨hr₁,hr₂,_⟩ := w.r_range hh
  rcases le_or_gt x (3*π/2) with hπ | hπ
  · exact c.flat_clear hh (σ := w.σ h) (fun i hi =>
      ⟨by linarith [w.first hi],by linarith [(Reversal.full c.cap hi).2]⟩)
      hx hr hπ (by linarith [w.bottom hx hr.1])
  have hb : back x ∈ Ioo 0 (2*π) := ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩
  have hd : StrictlyClears (c.flip.home h (back x)) (c.flip.capImage h (-w.σ h)) :=
    c.flip.flat_clear hh (fun i hi => ⟨by linarith [(c.flip.cap.strict _ hi).1],
      by linarith [(w.cone_reverse hh i hi).2.2]⟩) (reverse_mem.mpr hx) hb
      (by unfold back; linarith [pi_pos]) (by linarith [hb.1])
  rw [c.flip_home,c.flip_lid h (w.root_case h)] at hd
  simpa only [Chart.swap,image_twice,lidAt] using Reversal.strict c.k hd

theorem apex_zero (hu : 0 < w.η) (ha : Supports c.A 0 a) : a = 0 := by
  have he := c.cap.unique (show 2*π ∈ Ioc 0 (2*π) from ⟨by linarith [pi_pos],le_rfl⟩)
    (w.unshared hu).unshared (supports_end.mpr ha)
  rw [← no_step (w.unshared hu).unshared,c.cap.finish] at he
  exact he

theorem root_upper (h : ℝ) (ha : Supports c.A 0 a) : proj (w.d h) a = 0 := by
  rcases w.eta_range.1.eq_or_lt with he | he
  · rw [d,w.beta_zero he.symm h,max_self]
    have hh := support_eq ha
    rw [support_eq c.start_A] at hh
    simpa [proj] using hh.symm
  · rw [w.apex_zero he ha]
    simp [proj]

theorem root_clear (hh : 0 < h) : Clears (c.home h 0) (w.lidAt h) :=
  ((w.roof hh).root (fun _ ha => w.root_upper h ha)).1

theorem root_contact (hh : 0 < h) (hp : p ∈ c.home h 0) (hz : p ∈ w.lidAt h) :
    ∃ a, Supports c.A 0 a ∧ p = a + (c.v h,0) :=
  ((w.roof hh).root (fun _ ha => w.root_upper h ha)).2 p hp hz

theorem root_tip (hh : 0 < h) (hu : 0 < w.η)
    (hp : p ∈ c.home h 0) (hz : p ∈ w.lidAt h) : p = (c.v h,0) := by
  obtain ⟨a,ha,he⟩ := w.root_contact hh hp hz
  rwa [w.apex_zero hu ha,zero_add] at he

theorem hinge_subset (h : ℝ) : w.hingeAt h ⊆ w.lidAt h := by
  unfold hingeAt Chart.rim Reflection.hinge lidAt Chart.capImage
  rw [← Reflection.reflects_segment,Reflection.lid_image]
  apply image_mono
  exact (Polygon.convex _ _).segment_subset (before_mem _ _ _)
    ((c.cap.face w.hinge_range).mpr (right_mem_segment ℝ _ _)).1

theorem shared_reflect (h : ℝ) (he : w.η = 0) (ha : Supports c.A 0 a) :
    reflect (w.σ h) (c.v h) a = a + (c.v h,0) := by
  have hh := support_eq ha
  rw [support_eq c.start_A] at hh
  have hz : a.1 = 0 := by simpa [proj] using hh.symm
  rw [w.sigma_shared h he]
  ext <;> simp [reflect,hz]

theorem shared_hinge (h : ℝ) (he : w.η = 0) :
    p ∈ w.hingeAt h ↔ ∃ a, Supports c.A 0 a ∧ p = a + (c.v h,0) := by
  have hη : w.hingeAngle = 2*π := by simp [hingeAngle,FanChain.Fan.lifted,he]
  unfold hingeAt Chart.rim Reflection.hinge
  rw [hη,← Reflection.reflects_segment]
  have hs (a : Point) : a ∈ segment ℝ (before c.s c.ℓ (2*π))
      (Assembly.afterVertex c.s c.ℓ (2*π)) ↔ Supports c.A 0 a := by
    rw [← c.cap.face ⟨by linarith [pi_pos],le_rfl⟩,supports_end]
    rfl
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(hs _).mp ha,w.shared_reflect h he ((hs _).mp ha)⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(hs _).mpr ha,w.shared_reflect h he ha⟩

theorem shared_attachment (h : ℝ) (he : w.η = 0) : w.hingeAt h ⊆ c.home h 0 := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := (w.shared_hinge h he).mp hp
  have ht : a+(c.v h,0) = top c.B c.A h 0 a := by simp [top,Chart.v,rootOffset,frame]
  rw [ht]
  exact mem_face.mpr ⟨_,a,w.start.1,ha,right_mem_segment ℝ _ _⟩

theorem upper_hinge (h : ℝ) (hu : 0 < w.η) :
    w.hingeAt h = segment ℝ (c.v h,0) ((c.v h,0) + frame (w.β h) 0 (c.ℓ w.η)) := by
  have hw := w.unshared hu
  unfold hingeAt Chart.rim Reflection.hinge hingeAngle FanChain.Fan.lifted
  rw [ite_eq_left hu,step hw.upper,hw.from_origin,Reflection.reflects_tangent,
    w.sigma_eq,add_sub_cancel_left]
  simp [reflect]

theorem pin_hinge (h : ℝ) : (c.v h,0) ∈ w.hingeAt h := by
  rcases w.eta_range.1.eq_or_lt with e | e
  · exact (w.shared_hinge h e.symm).mpr ⟨_,c.start_A,(zero_add _).symm⟩
  · rw [w.upper_hinge h e]
    exact left_mem_segment ℝ _ _

end Prismatoid.Plan

end

/-! ## PrismatoidSplit -/

/-!
All cuts are made before a height is specified. A bottom gap is
split into a forward and a reverse interval. Only a nonempty angular
interval needs a fan. If the split is an event, at most one of
these intervals contains it.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native

structure Opening (c : Chart) where
  L : ℝ
  R : ℝ
  gap : Gap c.t L R

namespace Opening

variable {c : Chart} (o : Opening c) {x y : ℝ}

def b : Point := Classical.choose (c.base.pivot _ _ o.gap)

theorem pivot : Events.Pivot c.B o.L o.R o.b := Classical.choose_spec (c.base.pivot _ _ o.gap)
theorem start : 0 ≤ o.L := (c.base.list.range _ o.gap.left).1
theorem stop : o.R ≤ 2*π := (c.base.list.range _ o.gap.right).2
theorem width : o.R-o.L < π := c.base.width o.gap
theorem order : o.L < o.R := o.gap.order

theorem mid (hx : x ∈ Ioo o.L o.R) : x ∈ Ioo 0 (2*π) :=
  ⟨o.start.trans_lt hx.1,hx.2.trans_le o.stop⟩

theorem unique (o' : Opening c) (h : x ∈ Ioo o.L o.R) (h' : x ∈ Ioo o'.L o'.R) :
    o = o' := by
  obtain ⟨hL,hR⟩ := o.gap.unique o'.gap h h'
  cases o
  cases o'
  congr

theorem containing (hx : x ∈ c.s) (hn : x ∉ c.t) :
    ∃ o : Opening c, x ∈ Ioo o.L o.R := by
  have ht : x < 2*π := (Reversal.full c.cap hx).2.lt_of_ne (by
    intro he; rw [he] at hn; exact hn c.base.list.stop)
  obtain ⟨L,R,g,h⟩ := c.base.list.pair ⟨(Reversal.full c.cap hx).1,ht⟩ hn
  exact ⟨⟨L,R,g⟩,h⟩

theorem hinge_pivot (w : Plan c) (hl : o.L = 0) : o.b = w.b :=
  same_outgoing (hl ▸ o.pivot.first) w.start

theorem after_eta (w : Plan c) : w.η < o.R := w.bottom o.gap.right (o.start.trans_lt o.order)

end Opening

namespace Plan

variable {c : Chart} (w : Plan c) (o : Opening c) {x : ℝ}

def initial := o.L = 0 ∧ 0 < w.η

open Classical in
def cut :=
  if w.initial o then
    if w.openTurn then min o.R (w.η+π/2)
    else min o.R (max w.η (π/2))
  else Marks.split o.L o.R

open Classical in
def toLeft : Bool := decide (w.initial o ∨ w.cut o ≤ π)

theorem ordinary_cut (hn : ¬w.initial o) : w.cut o = Marks.split o.L o.R := by
  simp [cut,hn]

theorem first_cut (hi : w.initial o) :
    w.η ≤ w.cut o ∧ w.cut o ≤ o.R ∧
    (w.openTurn → w.cut o = min o.R (w.η+π/2)) ∧
    (¬w.openTurn → w.cut o = min o.R (max w.η (π/2))) ∧
    w.toLeft o = true := by
  have he : w.toLeft o = true := by simp [toLeft,hi]
  rw [cut,ite_eq_left hi]
  by_cases ho : w.openTurn
  · rw [ite_eq_left ho]
    exact ⟨le_min (o.after_eta w).le (by linarith [pi_pos]),min_le_left _ _,
      fun _ => rfl,fun hn => (hn ho).elim,he⟩
  · rw [ite_eq_right ho]
    exact ⟨le_min (o.after_eta w).le (le_max_left _ _),min_le_left _ _,
      fun h => (ho h).elim,fun _ => rfl,he⟩

theorem bounds : o.L ≤ w.cut o ∧ w.cut o ≤ o.R := by
  by_cases hi : w.initial o
  · exact ⟨hi.1.le.trans (hi.2.le.trans (w.first_cut o hi).1),(w.first_cut o hi).2.1⟩
  · rw [w.ordinary_cut o hi]
    have hs := Marks.split_range o.order.le o.width
    exact ⟨hs.1,hs.2.1⟩

def leftSide (x : ℝ) := x ∈ Ioo o.L o.R ∧
    (x < w.cut o ∨ (x = w.cut o ∧ w.toLeft o = true))

def rightSide (x : ℝ) := x ∈ Ioo o.L o.R ∧
    (w.cut o < x ∨ (x = w.cut o ∧ w.toLeft o = false))

theorem sides (hx : x ∈ Ioo o.L o.R) : w.leftSide o x ∨ w.rightSide o x := by
  rcases lt_trichotomy x (w.cut o) with h | h | h
  · exact Or.inl ⟨hx,Or.inl h⟩
  · cases e : w.toLeft o
    · exact Or.inr ⟨hx,Or.inr ⟨h,e⟩⟩
    · exact Or.inl ⟨hx,Or.inr ⟨h,e⟩⟩
  · exact Or.inr ⟨hx,Or.inl h⟩

theorem exclusive (hl : w.leftSide o x) (hr : w.rightSide o x) : False := by
  rcases hl.2 with h | ⟨h,e⟩ <;> rcases hr.2 with h' | ⟨h',e'⟩
  · exact h.not_ge h'.le
  · exact h.ne h'
  · exact h'.ne h.symm
  · rw [e] at e'; contradiction

theorem hinge_first (hi : w.initial o) : w.leftSide o w.η := by
  have h := w.first_cut o hi
  exact ⟨⟨hi.1.le.trans_lt hi.2,o.after_eta w⟩,h.1.lt_or_eq.imp_right fun e => ⟨e,h.2.2.2.2⟩⟩

theorem leftSide_le (hx : w.leftSide o x) : x ≤ w.cut o :=
  hx.2.elim (fun h => h.le) (fun h => h.1.le)

theorem rightSide_le (hx : w.rightSide o x) : w.cut o ≤ x :=
  hx.2.elim (fun h => h.le) (fun h => h.1.ge)

theorem initial_rightSide (hi : w.initial o) (hx : w.rightSide o x)
    {h : ℝ} (hh : 0 < h) :
    o.R-x ≤ π/2 ∧ w.d h+π/2 ≤ x ∧ o.R ≤ w.d h+3*π/2 := by
  have hR : o.R < π := by linarith [o.width,hi.1]
  have hw := w.first_cut o hi
  have hd := (w.d_range hh).1
  have he := w.rightSide_le o hx
  have hb : w.d h+π/2 ≤ x := by
    by_cases hp : w.openTurn
    · rw [hw.2.2.1 hp] at he
      rcases min_le_iff.mp he with h | h
      · exact (hx.1.2.not_ge h).elim
      · linarith [(w.d_range hh).2.2]
    · rw [hw.2.2.2.1 hp] at he
      rw [w.flat hh hp]
      rcases min_le_iff.mp he with h | h
      · exact (hx.1.2.not_ge h).elim
      · linarith [(max_le_iff.mp h).2]
  exact ⟨by linarith,hb,by linarith [pi_pos]⟩

theorem initial_wide (hi : w.initial o) (hn : ¬w.openTurn) (he : π/2 < w.η) :
    w.cut o = w.η := by
  rw [(w.first_cut o hi).2.2.2.1 hn,max_eq_left he.le,min_eq_right (o.after_eta w).le]

end Plan

end Prismatoid

end

/-! ## PrismatoidWing -/

/-!
A fan together with its unique place in the cyclic list.
The local coordinates are those used in FanChain, and the world
coordinates are those of the chosen base. Each upper event that
is not already a trapezoid occurs in exactly one fan.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

structure Wing {c : Chart} (w : Plan c) where
  o : Opening c
  revSide : Bool
  proper : if revSide then w.cut o < o.R else o.L < w.cut o

namespace Wing

variable {c : Chart} {w : Plan c} (u : Wing w) {x y h : ℝ} {a b p : Point}

def angle (x : ℝ) := if u.revSide then back x else x
def atPoint (p : Point) := if u.revSide then c.swap p else p
def chart := if u.revSide then c.flip else c
def anchor := if u.revSide then u.o.R else u.o.L
def opposite := if u.revSide then u.o.L else u.o.R
def terminal : Bool :=
  if u.revSide then decide (u.o.L < w.cut u.o) && !w.toLeft u.o
  else decide (w.cut u.o < u.o.R) && w.toLeft u.o

theorem angle_twice (x : ℝ) : u.angle (u.angle x) = x := by
  unfold angle
  split
  · exact back_back _
  · rfl

theorem point_twice (p : Point) : u.atPoint (u.atPoint p) = p := by
  unfold atPoint
  split
  · exact c.swap_swap _
  · rfl

theorem chart_B : u.chart.B = u.atPoint '' c.B := by
  unfold chart atPoint
  cases u.revSide
  · exact (image_id _).symm
  · exact c.flip_B

theorem chart_A : u.chart.A = u.atPoint '' c.A := by
  unfold chart atPoint
  cases u.revSide
  · exact (image_id _).symm
  · exact c.flip_A

theorem seg_image (a b : Point) : u.atPoint '' segment ℝ a b =
    segment ℝ (u.atPoint a) (u.atPoint b) := by
  unfold atPoint
  cases u.revSide
  · exact image_id _
  · exact segment_image _ _ _

theorem anchor_mem : u.anchor ∈ c.t := by
  unfold anchor
  split
  · exact u.o.gap.right
  · exact u.o.gap.left

theorem travel : Gap u.chart.t (u.angle u.anchor) (u.angle u.opposite) := by
  unfold chart angle anchor opposite
  cases u.revSide
  · exact u.o.gap
  · exact u.o.gap.rev

theorem pivot : Events.Pivot u.chart.B (u.angle u.anchor) (u.angle u.opposite) (u.atPoint u.o.b) := by
  unfold chart angle anchor opposite atPoint
  cases u.revSide
  · exact u.o.pivot
  · exact u.o.pivot.rev _

theorem width :
    u.angle u.anchor < u.angle (w.cut u.o) ∧ u.angle (w.cut u.o) ≤ u.angle u.opposite := by
  have hs := u.proper
  unfold angle anchor opposite
  cases e : u.revSide <;> simp only [e,Bool.false_eq_true,ite_false,ite_true,back_lt,back_le] at hs ⊢
  · exact ⟨hs,(w.bounds u.o).2⟩
  · exact ⟨hs,(w.bounds u.o).1⟩

def fan : Fan where
  s := u.chart.s
  ℓ := u.chart.ℓ
  cap := u.chart.cap
  b := u.atPoint u.o.b
  L := u.angle u.anchor
  R := u.angle (w.cut u.o)
  takeLast := u.terminal
  start := (u.chart.base.list.range _ u.travel.left).1
  stop := u.width.2.trans (u.chart.base.list.range _ u.travel.right).2
  order := u.width.1
  width := lt_of_le_of_lt (sub_le_sub_right u.width.2 _) (u.chart.base.width u.travel)

theorem first : Outgoing u.chart.B u.fan.L u.fan.b := u.pivot.first

theorem end_support : Supports u.chart.B u.fan.R u.fan.b :=
  u.pivot.all _ ⟨u.width.1.le,u.width.2⟩

def assigns (x : ℝ) := u.fan.interval (u.angle x)

theorem assigns_iff (x : ℝ) :
    u.assigns x ↔ if u.revSide then w.rightSide u.o x else w.leftSide u.o x := by
  have hs := w.bounds u.o
  unfold assigns Fan.interval
  simp only [fan,terminal,angle,anchor]
  cases u.revSide
  · simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq,Plan.leftSide]
    constructor
    · rintro ⟨h,h' | ⟨rfl,hr,he⟩⟩
      · exact ⟨⟨h,h'.trans_le hs.2⟩,Or.inl h'⟩
      · exact ⟨⟨h,hr⟩,Or.inr ⟨rfl,he⟩⟩
    · rintro ⟨⟨h,hr⟩,h' | ⟨rfl,he⟩⟩
      · exact ⟨h,Or.inl h'⟩
      · exact ⟨h,Or.inr ⟨rfl,hr,he⟩⟩
  · have hnot : (!w.toLeft u.o) = true ↔ w.toLeft u.o = false := by cases w.toLeft u.o <;> decide
    have hback : back x = back (w.cut u.o) ↔ x = w.cut u.o := sub_right_inj
    simp only [ite_true,Bool.and_eq_true,decide_eq_true_eq,hnot,Plan.rightSide,back_lt,hback]
    constructor
    · rintro ⟨h,h' | ⟨rfl,hl,he⟩⟩
      · exact ⟨⟨hs.1.trans_lt h',h⟩,Or.inl h'⟩
      · exact ⟨⟨hl,h⟩,Or.inr ⟨rfl,he⟩⟩
    · rintro ⟨⟨hl,h⟩,h' | ⟨rfl,he⟩⟩
      · exact ⟨h,Or.inl h'⟩
      · exact ⟨h,Or.inr ⟨rfl,hl,he⟩⟩

theorem in_gap (hu : u.assigns x) : x ∈ Ioo u.o.L u.o.R := by
  have hm := (u.assigns_iff x).mp hu
  split at hm <;> exact hm.1

theorem inside (hu : u.assigns x) : x ∈ Ioo 0 (2*π) := u.o.mid (u.in_gap hu)

theorem not_base (hu : u.assigns x) : x ∉ c.t := u.o.gap.not_mem (u.in_gap hu)

theorem same (v : Wing w) (hu : u.assigns x) (hv : v.assigns x) : u = v := by
  have he := u.o.unique v.o (u.in_gap hu) (v.in_gap hv)
  have h₁ := (u.assigns_iff x).mp hu
  have h₂ := (v.assigns_iff x).mp hv
  rw [he] at h₁
  have hs : u.revSide = v.revSide := by
    cases hu' : u.revSide <;> cases hv' : v.revSide <;> rw [hu'] at h₁ <;> rw [hv'] at h₂
    · exact (w.exclusive v.o h₁ h₂).elim
    · exact (w.exclusive v.o h₂ h₁).elim
  cases u
  cases v
  congr

theorem input (hx : x ∈ Ioo 0 (2*π)) : u.angle x ∈ u.fan.s ↔ x ∈ c.s := by
  change u.angle x ∈ u.chart.s ↔ _
  unfold angle chart
  cases u.revSide
  · rfl
  · exact in_rev_mid c.cap hx

theorem takes (x : ℝ) : u.fan.takes (u.angle x) ↔ x ∈ c.s ∧ u.assigns x := by
  constructor
  · intro h
    exact ⟨(u.input (u.inside h.2)).mp h.1,h.2⟩
  · rintro ⟨h,h'⟩
    exact ⟨(u.input (u.inside h')).mpr h,h'⟩

theorem at_home (h : ℝ) :
    u.chart.home h u.fan.L = u.atPoint '' c.home h u.anchor := by
  change u.chart.home h (u.angle u.anchor) = _
  unfold chart angle atPoint
  cases u.revSide
  · exact (image_id _).symm
  · exact c.flip_home _ _

theorem covered (w : Plan c) (hx : x ∈ c.s) (hn : x ∉ c.t) :
    ∃! u : Wing w, u.fan.takes (u.angle x) := by
  obtain ⟨o,ho⟩ := Opening.containing hx hn
  suffices ∃ u : Wing w, u.assigns x by
    obtain ⟨u,hu⟩ := this
    exact ⟨u,(u.takes x).mpr ⟨hx,hu⟩,fun v hv => v.same u ((v.takes x).mp hv).2 hu⟩
  rcases w.sides o ho with hl | hr
  · let u : Wing w := ⟨o,false,ho.1.trans_le (w.leftSide_le o hl)⟩
    exact ⟨u,(u.assigns_iff x).mpr (by change w.leftSide o x; exact hl)⟩
  · let u : Wing w := ⟨o,true,(w.rightSide_le o hr).trans_lt ho.2⟩
    exact ⟨u,(u.assigns_iff x).mpr (by change w.rightSide o x; exact hr)⟩

theorem assigned_mem (hx : u.fan.takes x) : u.assigns (u.angle x) := by
  exact ((u.takes _).mp (by rwa [angle_twice])).2

theorem travel_at (hx : u.fan.takes x) : x ∈ Ioo u.fan.L (u.angle u.opposite) := by
  have hg := u.in_gap (u.assigned_mem hx)
  have hL : u.fan.L = u.angle u.anchor := rfl
  rw [hL]
  unfold angle at hg
  unfold angle anchor opposite
  cases e : u.revSide
  · simpa only [e,Bool.false_eq_true,ite_false] using hg
  · rw [e] at hg
    simp only [ite_true] at hg ⊢
    exact ⟨by simpa only [back,sub_sub_cancel] using back_lt.mpr hg.2,
      by simpa only [back,sub_sub_cancel] using back_lt.mpr hg.1⟩

theorem marked (hx : u.fan.takes x) :
    Marks.marked u.chart.t (closed u.chart.s) u.fan.L :=
  u.travel.left_mark (i := x) (by simp [closed,show x ∈ u.chart.s from hx.1]) (u.travel_at hx)

theorem world_mark (hx : u.fan.takes x) : Marks.marked c.t (closed c.s) u.anchor := by
  have hu := u.assigned_mem hx
  have hs : u.angle x ∈ c.s := ((u.takes _).mp (by rwa [angle_twice])).1
  have ht : u.angle x ∈ closed c.s := by simp [closed,hs]
  unfold anchor
  split
  · exact u.o.gap.right_mark ht (u.in_gap hu)
  · exact u.o.gap.left_mark ht (u.in_gap hu)

end Wing

end Prismatoid

end

/-! ## PrismatoidTravel -/

/-!
Transport the local fan tests back to the original normal circle.
The anchor of a wing is a bottom event. Even at a shared root,
the two travel frames put the lid on exactly the same hinge.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} (u : Wing w) {x y h : ℝ} {p q : Point} {A B : Set Point}

def sign (x : ℝ) := if u.revSide then -x else x

def panel (h x : ℝ) := u.atPoint '' u.fan.triangleAt h x
def attach (h : ℝ) := u.atPoint (u.fan.attached h)
def leftEnd (h x : ℝ) := u.atPoint (u.fan.edgePoint h x)
def rightEnd (h x : ℝ) := u.atPoint (u.fan.edgePoint h x +
  frame (u.fan.γ h x) 0 (u.fan.ℓ x))

theorem member : u.atPoint p ∈ u.atPoint '' A ↔ p ∈ A := by
  unfold atPoint
  cases u.revSide
  · change p ∈ id '' A ↔ _
    rw [image_id]
  · exact Reversal.member

theorem image_twice (A : Set Point) : u.atPoint '' (u.atPoint '' A) = A := by
  rw [image_image]
  simp [u.point_twice]

theorem mem_iff : p ∈ u.atPoint '' A ↔ u.atPoint p ∈ A := by
  simpa only [point_twice] using (u.member (p := u.atPoint p) (A := A))

theorem in_panel : p ∈ u.panel h x ↔ u.atPoint p ∈ u.fan.triangleAt h x := u.mem_iff

theorem seg_iff (a b : Point) :
    p ∈ segment ℝ (u.atPoint a) (u.atPoint b) ↔ u.atPoint p ∈ segment ℝ a b := by
  rw [← u.seg_image,u.mem_iff]

theorem transfer (hw : Clears A B) : Clears (u.atPoint '' A) (u.atPoint '' B) := by
  unfold atPoint
  cases u.revSide
  · change Clears (id '' A) (id '' B)
    rwa [image_id,image_id]
  · exact Reversal.clear _ hw

theorem transfer_strict (hw : StrictlyClears A B) :
    StrictlyClears (u.atPoint '' A) (u.atPoint '' B) := by
  unfold atPoint
  cases u.revSide
  · change StrictlyClears (id '' A) (id '' B)
    rwa [image_id,image_id]
  · exact Reversal.strict _ hw

theorem tag (hw : located u.chart.B u.chart.A h x (u.atPoint p)) :
    located c.B c.A h (u.angle x) p := by
  rw [u.chart_A,u.chart_B] at hw
  unfold angle
  unfold atPoint at hw
  cases e : u.revSide
  · rw [e] at hw
    change located (id '' c.B) (id '' c.A) h x p at hw
    rwa [image_id,image_id] at hw
  · rw [e] at hw
    change located (mirror c.k '' c.B) (mirror c.k '' c.A) h x (mirror c.k p) at hw
    simpa only [Reversal.image_twice,twice,ite_true] using map_located c.k hw

theorem upper_triangle (hx : u.fan.takes x) : u.angle x ∈ c.s ∧ u.angle x ∉ c.t := by
  have hm := u.assigned_mem hx
  exact ⟨(u.input (u.inside hm)).mp (by rw [angle_twice]; exact hx.1),u.not_base hm⟩

theorem local_ceiling (hh : 0 < h) :
    Roof u.chart.B u.chart.s u.chart.ℓ h (u.sign (w.d h)) (u.sign (w.r h)) (u.chart.v h) := by
  unfold chart sign
  cases u.revSide
  · exact w.roof hh
  · exact w.roof_flip hh

theorem lid_image (h : ℝ) :
    lid u.fan.s u.fan.ℓ id (u.sign (w.d h)+u.sign (w.r h)) (u.chart.v h) =
      u.atPoint '' w.lidAt h := by
  change u.chart.capImage h (u.sign (w.d h)+u.sign (w.r h)) = _
  unfold chart sign atPoint
  cases u.revSide
  · exact (image_id _).symm
  · exact w.flip_lid h

theorem rim_image (h : ℝ) :
    Reflection.hinge u.fan.s u.fan.ℓ (u.sign (w.d h)+u.sign (w.r h)) (u.chart.v h)
      (Fan.lifted (u.sign w.η)) = u.atPoint '' w.hingeAt h := by
  change u.chart.rim h (u.sign (w.d h)+u.sign (w.r h)) (Fan.lifted (u.sign w.η)) = _
  unfold chart sign atPoint
  cases u.revSide
  · exact (image_id _).symm
  · exact w.flip_rim h

theorem cone (hh : 0 < h) (i : ℝ) (hi : i ∈ u.fan.s) :
    u.sign (w.d h) ≤ i ∧ u.sign w.η ≤ i ∧ i ≤ 2*π+u.sign w.η := by
  change i ∈ u.chart.s at hi
  unfold chart at hi
  unfold sign
  cases e : u.revSide
  · rw [e] at hi
    exact w.cone_forward hh _ hi
  · rw [e] at hi
    exact w.cone_reverse hh _ hi

theorem side (hh : 0 < h) :
    (0 < u.sign (w.r h) ∧ u.sign (w.r h) ≤ u.sign w.η) ∨
      (u.sign w.η ≤ u.sign (w.r h) ∧ u.sign (w.r h) ≤ 0) := by
  unfold sign
  cases u.revSide
  · exact w.side_forward hh
  · exact Or.inr (w.side_reverse hh)

theorem bounds (hh : 0 < h) (i : ℝ) (hi : i ∈ u.fan.s) :
    (u.sign (w.d h) ≤ i ∧ i ≤ 2*π+u.sign (w.d h)) ∧
    (u.sign (w.r h) ≤ i ∧ i ≤ 2*π+u.sign (w.r h)) := by
  obtain ⟨hd,he,ht⟩ := u.cone hh _ hi
  have hl := (Reversal.full u.fan.cap hi).1
  have hu := (Reversal.full u.fan.cap hi).2
  have h₀ : (0 ≤ u.sign (w.d h) ∧ u.sign (w.d h) ≤ u.sign w.η) ∨
      (u.sign w.η ≤ u.sign (w.d h) ∧ u.sign (w.d h) ≤ 0) := by
    obtain ⟨h1,_,h2⟩ := w.d_range hh
    unfold sign
    cases u.revSide
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨neg_le_neg h2,neg_nonpos.mpr h1⟩
  refine ⟨⟨hd,?_⟩,?_⟩
  · rcases h₀ with h | h <;> linarith [h.1]
  · rcases u.side hh with h | h <;> constructor <;> linarith [h.1,h.2]

theorem reference (hh : 0 < h) : u.sign (w.d h) < π/2 := by
  unfold sign
  cases u.revSide
  · exact (w.d_range hh).2.1
  · exact show -w.d h < π/2 by linarith [(w.d_range hh).1,pi_pos]

theorem below (hh : 0 < h) (hx : u.fan.takes x) :
    u.fan.Below h (u.sign (w.d h)) (u.chart.v h) := by
  apply (u.local_ceiling hh).below rfl rfl u.first.1
  intro hn
  have hr : u.fan.L ∈ Ioo 0 (2*π) :=
    ⟨u.fan.start.lt_of_ne (Ne.symm hn),u.fan.order.trans_le u.fan.stop⟩
  have hm := u.marked hx
  change SmallTip u.chart.B u.chart.A h (u.sign (w.d h)) (u.chart.v h) u.fan.L
  unfold chart at hm ⊢
  unfold sign
  cases e : u.revSide
  · rw [e] at hm
    exact w.marked_tip hh hm hr
  · rw [e] at hm
    exact w.opposite_tip hh hm hr

theorem at_anchor (hl : u.fan.L = 0) : normal u.anchor = normal 0 := by
  change u.angle u.anchor = 0 at hl
  unfold angle at hl
  split at hl
  · have he := congrArg back hl
    rw [back_back,back_zero] at he
    rw [he,normal_end]
  · rw [hl]

theorem root_side (hl : u.fan.L = 0) (hu : 0 < w.η) (hn : ¬(w.initial u.o ∧ u.revSide = false)) :
    u.revSide = true := by
  change u.angle u.anchor = 0 at hl
  cases e : u.revSide
  · simp [angle,anchor,e] at hl
    exact (hn ⟨⟨hl,hu⟩,e⟩).elim
  · rfl

end Prismatoid.Wing

end

/-! ## PrismatoidFit -/

/-!
Join the height-independent split to the angular hypotheses of the
fan tests. The only excluded wing consists of a single hinge triangle
with original normal more than π/2 from the root and nonpositive turn.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} (u : Wing w) {x y h : ℝ} {p : Point}

def leads := w.initial u.o ∧ u.revSide = false
def wide := u.leads ∧ ¬w.openTurn ∧ π/2 < w.η

theorem same_frame (hf : u.revSide = false) : u.chart = c ∧ u.fan.L = u.o.L ∧
    u.fan.R = w.cut u.o ∧ u.fan.b = u.o.b := by
  simp [fan,angle,atPoint,chart,anchor,hf]

theorem left_taken (hf : u.revSide = false) (hx : u.fan.takes x) :
    w.leftSide u.o x := by
  have ha := u.assigned_mem hx
  have he := (u.assigns_iff _).mp ha
  simpa only [angle,hf,Bool.false_eq_true,ite_false] using he

theorem right_taken (hf : u.revSide = true) (hx : u.fan.takes x) :
    w.rightSide u.o (back x) := by
  have he := (u.assigns_iff _).mp (u.assigned_mem hx)
  simpa only [angle,hf,ite_true] using he

theorem leading (hl : u.leads) : u.fan.L = 0 ∧ u.fan.b = w.b ∧ u.fan.upper = relative c.A w.b := by
  obtain ⟨hc,he,_,hb⟩ := u.same_frame hl.2
  have hp := hb.trans (u.o.hinge_pivot w hl.1.1)
  refine ⟨he.trans hl.1.1,hp,?_⟩
  change relative u.chart.A u.fan.b = _
  rw [hc,hp]

theorem leads_takes (hl : u.leads) : u.fan.takes w.η := by
  have hx := (w.unshared hl.1.2).upper
  have ha : u.assigns w.η := (u.assigns_iff _).mpr (by
    rw [hl.2]; exact w.hinge_first _ hl.1)
  simpa only [angle,hl.2,Bool.false_eq_true,ite_false] using (u.takes _).mpr ⟨hx,ha⟩

theorem of_hinge (he : 0 < w.η) (hx : u.fan.takes x) (ha : u.angle x = w.η) : u.leads := by
  have hi := u.assigned_mem hx
  rw [ha] at hi
  have hl : u.o.L = 0 := u.o.start.eq_or_lt.elim Eq.symm
    (fun h => ((w.bottom u.o.gap.left h).not_ge (u.in_gap hi).1.le).elim)
  have hs : w.initial u.o := ⟨hl,he⟩
  refine ⟨hs,?_⟩
  have ht := (u.assigns_iff _).mp hi
  cases e : u.revSide
  · rfl
  · rw [e] at ht
    exact (w.exclusive _ (w.hinge_first _ hs) ht).elim

theorem wide_one (hw : u.wide) (hx : u.fan.takes x) : x = w.η := by
  have hr := u.left_taken hw.1.2 hx
  have he : x ∈ c.s := by
    simpa only [angle,hw.1.2,Bool.false_eq_true,ite_false] using (u.upper_triangle hx).1
  exact le_antisymm ((w.leftSide_le _ hr).trans_eq
    (w.initial_wide _ hw.1.1 hw.2.1 hw.2.2)) (w.first he)

theorem leading_turn (hh : 0 < h) (hl : u.leads) :
    angleAt h u.fan.upper u.fan.L w.η = w.β h := by
  rw [(u.leading hl).1,(u.leading hl).2.2,w.turn_at_pivot hh hl.1.2]

theorem standard_angle (hh : 0 < h) (hn : ¬u.leads) :
    u.sign (w.d h) + u.sign (w.r h) ≤ 2*u.fan.L := by
  have hd := w.d_range hh
  have hr := w.r_range hh
  unfold sign
  cases e : u.revSide
  · rw [(u.same_frame e).2.1]
    have he : w.η ≤ u.o.L := by
      rcases u.o.start.eq_or_lt with h | h
      · exact le_of_not_gt fun hp => hn ⟨⟨h.symm,by linarith⟩,e⟩
      · exact (w.bottom u.o.gap.left h).le
    change w.d h + w.r h ≤ _
    linarith [hd.2.2,hr.2.1]
  · change -w.d h + -w.r h ≤ _
    linarith [hd.1,hr.1,u.fan.start]

theorem regular (hh : 0 < h) (hn : ¬u.leads) (hx : u.fan.takes x) :
    x-u.fan.L ≤ π/2 ∧ (u.fan.L-u.sign (w.d h) < π/2 ∨
      (u.sign (w.d h)+π/2 ≤ u.fan.L ∧ x ≤ u.sign (w.d h)+3*π/2)) := by
  obtain ⟨hd,hu,hη⟩ := w.d_range hh
  unfold sign
  cases e : u.revSide
  · have hw : ¬w.initial u.o := fun hi => hn ⟨hi,e⟩
    have hs := u.left_taken e hx
    have he := w.leftSide_le _ hs
    rw [w.ordinary_cut _ hw] at he
    rw [(u.same_frame e).2.1]
    exact Prescribed.forward_split hd u.o.width u.o.stop hs.1.1 hs.1.2 he
  · have hs := u.right_taken e hx
    have he := w.rightSide_le _ hs
    have hL : u.fan.L = back u.o.R := by simp [fan,angle,anchor,e]
    rw [hL]
    change x-back u.o.R ≤ π/2 ∧ (back u.o.R - -w.d h < π/2 ∨
      (-w.d h+π/2 ≤ back u.o.R ∧ x ≤ -w.d h+3*π/2))
    have h' : u.o.R-back x ≤ π/2 ∧ (2*π-u.o.R+w.d h < π/2 ∨
        (w.d h+π/2 ≤ back x ∧ u.o.R ≤ w.d h+3*π/2)) := by
      by_cases hi : w.initial u.o
      · have ha := w.initial_rightSide u.o hi hs hh
        exact ⟨ha.1,Or.inr ha.2⟩
      · rw [w.ordinary_cut _ hi] at he
        have hη' : w.d h ≤ u.o.L := by
          rcases u.o.start.eq_or_lt with h | h
          · exact hη.trans (le_of_not_gt (fun hp => hi ⟨h.symm,by linarith⟩))
          · exact hη.trans (w.bottom u.o.gap.left h).le
        exact Prescribed.reverse_split hu hη' u.o.width hs.1.1 hs.1.2 he
    unfold back at h' ⊢
    refine ⟨by linarith [h'.1],?_⟩
    rcases h'.2 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith [h.2],by linarith [h.1]⟩

theorem lead_near (hh : 0 < h) (hl : u.leads) (hn : ¬u.wide) :
    u.fan.Near h (u.sign (w.d h)) (u.sign (w.r h)) (u.sign w.η) := by
  have he := (u.leading hl).1
  have ht := u.leading_turn hh hl
  refine ⟨u.reference hh,?_,u.cone hh,u.side hh,Or.inr ?_⟩
  · simp only [he,sign,hl.2,Bool.false_eq_true,ite_false]
    linarith [(w.d_range hh).1,pi_pos]
  simp only [sign,hl.2,Bool.false_eq_true,ite_false]
  refine ⟨he,u.leads_takes hl,?_,?_⟩
  · rw [ht,← w.sigma_eq]
    rfl
  have hc := w.first_cut _ hl.1
  by_cases ho : w.openTurn
  · right
    refine ⟨(w.d_range hh).1,(w.raised hh ho).1.trans ht.symm,?_⟩
    intro i hi
    have hh' := w.leftSide_le _ (u.left_taken hl.2 hi)
    rw [hc.2.2.1 ho] at hh'
    exact sub_le_iff_le_add'.mpr (hh'.trans (min_le_right _ _))
  · left
    intro i hi
    have hs := w.leftSide_le _ (u.left_taken hl.2 hi)
    have hw : w.η ≤ π/2 := le_of_not_gt (fun h' => hn ⟨hl,ho,h'⟩)
    rw [hc.2.2.2.1 ho,max_eq_right hw] at hs
    exact hs.trans (min_le_right _ _)

theorem alternative (hh : 0 < h) (hn : ¬u.wide) :
    u.fan.Near h (u.sign (w.d h)) (u.sign (w.r h)) (u.sign w.η) ∨
      (u.fan.fits h ∧ u.sign (w.d h)+π/2 ≤ u.fan.L ∧
         ∀ i, u.fan.takes i → i ≤ u.sign (w.d h)+3*π/2) := by
  by_cases hl : u.leads
  · exact Or.inl (u.lead_near hh hl hn)
  have hw (i) (hi : u.fan.takes i) := (u.regular hh hl hi).1
  rcases lt_or_ge (u.fan.L-u.sign (w.d h)) (π/2) with he | he
  · exact Or.inl ⟨u.reference hh,he,u.cone hh,u.side hh,Or.inl ⟨u.standard_angle hh hl,hw⟩⟩
  exact Or.inr ⟨u.fan.short hh hw,by linarith,
    fun _ hi => (((u.regular hh hl hi).2).resolve_left he.not_gt).2⟩

theorem fits (hh : 0 < h) (hn : ¬u.wide) : u.fan.fits h :=
  (u.alternative hh hn).elim (fun a => a.fits hh) And.left

theorem far (hh : 0 < h) (hx : u.fan.takes x)
    (hl : u.sign (w.d h)+π/2 ≤ u.fan.L) (hu : x ≤ u.sign (w.d h)+3*π/2) :
    StrictlyClears (u.panel h x) (w.lidAt h) := by
  have hb := u.below hh hx
  have hw := Fan.far_separation hh hx (fun i hi => (u.bounds hh i hi).1)
    (fun i hi => (u.bounds hh i hi).2) hl hu (u.local_ceiling hh).cosine hb.offset hb.pivot
  rw [u.lid_image] at hw
  have he := u.transfer_strict hw
  rw [u.image_twice] at he
  exact he

theorem clear (hh : 0 < h) (hn : ¬u.wide) (hx : u.fan.takes x) :
    Clears (u.panel h x) (w.lidAt h) := by
  rcases u.alternative hh hn with ha | ⟨_,hl,hu⟩
  · have hc := ha.separates hh (u.below hh hx) hx
    rw [u.lid_image] at hc
    have he := u.transfer hc
    rw [u.image_twice] at he
    exact he
  · exact (u.far hh hx hl (hu _ hx)).weak

theorem contact (hh : 0 < h) (hn : ¬u.wide) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) (hz : p ∈ w.lidAt h) :
    u.fan.L = 0 ∧ p ∈ w.hingeAt h ∧
      u.fan.Near h (u.sign (w.d h)) (u.sign (w.r h)) (u.sign w.η) := by
  rcases u.alternative hh hn with ha | ⟨_,hl,hu⟩
  · have hz' := mem_image_of_mem u.atPoint hz
    rw [← u.lid_image h] at hz'
    obtain ⟨he,hw⟩ := ha.contact hh (u.below hh hx) hx (u.in_panel.mp hp) hz'
    rw [u.rim_image,u.member] at hw
    exact ⟨he,hw,ha⟩
  · obtain ⟨_,_,he⟩ := u.far hh hx hl (hu _ hx)
    exact (he p hp p hz).false.elim

end Prismatoid.Wing

end

/-! ## PrismatoidSweep -/

/-!
A triangle with one side on the lid. If a radial segment from the
opposite corner hits a ray from a hinge endpoint, its far endpoint
is on a nonnegative translate of the hinge. This is independent of
the angle at the hinge and needs no coordinate case split.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

def Swept (A : Set Point) (p : Point) := ∃ a ∈ A, ∃ δ : ℝ, 0 ≤ δ ∧ p = a + (δ,0)

namespace Swept

variable {p a b e z : Point} {A B : Set Point} {t δ : ℝ}

theorem along (hp : p ∈ triangle e z b) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hd : 0 < δ) (hit : t • (p-b) = (e-b) + (δ,0)) :
    Swept (segment ℝ e z) p := by
  rw [tri_cycle,triangle,← convexJoin_singleton_segment,mem_convexJoin] at hp
  simp only [mem_singleton_iff,exists_eq_left] at hp
  obtain ⟨y,hy,hp⟩ := hp
  have hq : e+(δ,0) ∈ segment ℝ b p := by
    apply rib_eq.mp
    exact ⟨t,⟨ht.1.le,ht.2⟩,by rw [hit]; abel⟩
  have hs := ((mem_segment_iff_wbtw.mp hp).trans_left_right
    (mem_segment_iff_wbtw.mp hq)).mem_segment
  obtain ⟨u,v,hu,hv,he,rfl⟩ := hs
  refine ⟨u • e + v • y,convex_segment e z (left_mem_segment ℝ e z) hy hu hv he,
    u*δ,mul_nonneg hu hd.le,?_⟩
  rw [smul_add,add_right_comm]
  simp

theorem enlarge (hp : Swept A p) (hu : A ⊆ B) : Swept B p := by
  obtain ⟨a,ha,δ,hd,e⟩ := hp
  exact ⟨_,hu ha,δ,hd,e⟩

theorem contact (hp : Swept A p) (hc : Clears B A) (hb : p ∈ B) : p ∈ A := by
  obtain ⟨a,ha,δ,hd,rfl⟩ := hp
  rcases hd.eq_or_lt with e | e
  · rw [← e,show ((0,0) : Point) = 0 from rfl,add_zero]
    exact ha
  · exact (hc.translate e ha hb).elim

theorem strict (hp : Swept A p) (hc : StrictlyClears B A) : p ∉ B := by
  intro hb
  have ha := hp.contact hc.weak hb
  obtain ⟨_,_,h⟩ := hc
  exact (h p hb p ha).false

end Swept

end Prismatoid

end

/-! ## PrismatoidHinge -/

/-!
The leading upper triangle really has the chosen edge as one side.
For a wide leading triangle the ray test may fail. In that event
the point is in the closed positive sweep of the lid. Only the
initial tip can then touch another panel.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} (u : Wing w) {x h : ℝ} {p : Point}

def firstAt (x : ℝ) := ∀ i ∈ u.fan.s, i < x → i ≤ u.fan.L

theorem first_hinge (hl : u.leads) : u.firstAt w.η := by
  intro i hi ht
  change i ∈ u.chart.s at hi
  rw [(u.same_frame hl.2).1] at hi
  exact (ht.not_ge (w.first hi)).elim

theorem leading_frame (hl : u.leads) : u.atPoint = id ∧ u.angle = id := by
  constructor <;> ext <;> simp [atPoint,angle,hl.2]

theorem leading_pin (hl : u.leads) (h : ℝ) : u.fan.attached h = (c.v h,0) := by
  have hL := (u.leading hl).1
  have hb := (u.leading hl).2.1
  rw [u.fan.attached_origin h hL]
  have he : u.fan.initial = -w.b := by
    unfold Fan.initial Fan.z
    change Assembly.afterVertex u.chart.s u.chart.ℓ u.fan.L-u.fan.b = _
    rw [hL,hb,(u.same_frame hl.2).1,c.cap.start,zero_sub]
  rw [Fan.u,he,hL]
  change (Development.offset h (proj 0 (-w.b)),0) = (Development.offset h c.G,0)
  rw [c.root_score w.start.1]
  simp [proj]

theorem hinge_start (hh : 0 < h) (hl : u.leads) :
    u.fan.edgePoint h w.η = (c.v h,0) :=
  (u.fan.attached_place hh (u.leads_takes hl) (u.first_hinge hl)).trans (u.leading_pin hl h)

theorem hinge_angle (hh : 0 < h) (hl : u.leads) : u.fan.γ h w.η = w.β h := by
  rw [Fan.γ,ite_eq_right (not_le.mpr (u.leads_takes hl).2.1),u.leading_turn hh hl]

theorem hinge_form (hh : 0 < h) (hl : u.leads) :
    u.panel h w.η = triangle (c.v h,0) ((c.v h,0)+frame (w.β h) 0 (c.ℓ w.η)) w.b := by
  rw [panel,(u.leading_frame hl).1,image_id]
  change triangle (u.fan.edgePoint h w.η) (u.fan.edgePoint h w.η +
    frame (u.fan.γ h w.η) 0 (u.fan.ℓ w.η)) u.fan.b = _
  have he : u.fan.ℓ = c.ℓ := congrArg Chart.ℓ (u.same_frame hl.2).1
  rw [u.hinge_start hh hl,u.hinge_angle hh hl,he,(u.leading hl).2.1]

theorem hinge_panel (hh : 0 < h) (hl : u.leads) :
    u.panel h w.η = convexJoin ℝ {w.b} (w.hingeAt h) := by
  rw [u.hinge_form hh hl,w.upper_hinge h hl.1.2,tri_cycle,triangle,convexJoin_singleton_segment]

theorem hinge_contains (hh : 0 < h) (hl : u.leads) :
    w.hingeAt h ⊆ u.panel h w.η := by
  rw [u.hinge_panel hh hl]
  exact subset_convexJoin_right (singleton_nonempty _)

theorem hinge_separate (hh : 0 < h) (hl : u.leads)
    (hp : p ∈ u.panel h w.η) (hz : p ∈ w.lidAt h) : p ∈ w.hingeAt h := by
  have hn := w.unshared hl.1.2
  have ha := hn.apex (x := w.η) ⟨hn.pos.le,le_rfl⟩
  have hb := u.fan.start_above_pivot hh (u.leads_takes hl)
  rw [u.hinge_angle hh hl,(u.leading hl).2.1,u.hinge_start hh hl] at hb
  have hz' : c.v h * cos (w.β h) ≤ proj (w.β h) p := by
    unfold Plan.lidAt Chart.capImage at hz
    rw [Reflection.lid_image] at hz
    obtain ⟨a,ha',rfl⟩ := hz
    rw [Reflection.reflected,w.sigma_eq,add_sub_cancel_right]
    have ht := ha.2 a ha'
    rw [show proj w.η 0 = 0 by simp [proj]] at ht
    linarith
  have he : proj (w.β h) (c.v h,0) = c.v h*cos (w.β h) := by simp [proj,mul_comm]
  rw [he] at hb
  have ht : proj (w.β h) p ≤ c.v h*cos (w.β h) := by
    rw [u.hinge_form hh hl] at hp
    exact tri_le hp he.le (by rw [proj_plus,he,frame_proj,sub_self]; simp) hb.le
  have hw := (Reflection.on_edge c.cap ⟨hn.pos,hn.lt.le⟩ ha hz)
  rw [w.sigma_eq,add_sub_cancel_left] at hw
  unfold Plan.hingeAt Chart.rim Plan.hingeAngle Fan.lifted
  rw [ite_eq_left hn.pos,w.sigma_eq]
  exact hw.mp (ht.antisymm hz')

theorem wide_fits (hh : 0 < h) (hw : u.wide) (he : -(π/2) < w.β h) : u.fan.fits h := by
  left
  intro i hi
  rw [u.wide_one hw hi,u.leading_turn hh hw.1,(u.leading hw.1).1]
  exact ⟨by linarith,by linarith [w.beta_nonpos hh hw.2.1,pi_pos]⟩

theorem swept (hh : 0 < h) (hw : u.wide) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hit : Rays.Beyond u.fan.L (tip h u.fan.L u.fan.initial) (t • (u.atPoint p-u.fan.b))) :
    Swept (w.lidAt h) p := by
  obtain ⟨δ,hd,hit⟩ := hit
  have he : tip h u.fan.L u.fan.initial = (c.v h,0)-w.b := by
    rw [← u.leading_pin hw.1 h,Fan.attached,(u.leading hw.1).2.1,add_sub_cancel_left]
  rw [he,(u.leading hw.1).1,(u.leading hw.1).2.1,(u.leading_frame hw.1).1,id_eq,
    show frame 0 δ 0 = (δ,0) by simp [frame]] at hit
  rw [u.wide_one hw hx,u.hinge_form hh hw.1] at hp
  apply Swept.enlarge _ (w.hinge_subset h)
  rw [w.upper_hinge h hw.1.1.2]
  exact Swept.along hp ht hd hit

theorem only_pin (hh : 0 < h) (hn : ¬u.wide) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) (hz : p ∈ w.lidAt h)
    (he : π/2 < w.η) (ho : ¬w.openTurn) (ht : w.β h ≤ -(π/2)) :
    p = (c.v h,0) := by
  obtain ⟨hl,_,ha⟩ := u.contact hh hn hx hp hz
  have hη : 0 < w.η := by linarith [pi_pos]
  have hs := u.root_side hl hη (fun hm => hn ⟨hm,ho,he⟩)
  have hd : u.sign (w.d h) = 0 := by simp [sign,hs,w.flat hh ho]
  have h₁ : u.sign w.η < u.sign (w.r h) := by
    simp only [sign,hs,ite_true,Plan.r,w.flat hh ho]
    linarith [pi_pos]
  have h₂ : u.sign (w.r h) < 0 := by
    simp only [sign,hs,ite_true]
    exact neg_neg_of_pos ((w.r_range hh).2.2 hη)
  have hb := u.below hh hx
  have hz' := mem_image_of_mem u.atPoint hz
  rw [← u.lid_image] at hz'
  rw [hd] at ha hb hz'
  have hem := (ha.reverse_point hh hb hx h₁ h₂ (u.in_panel.mp hp) hz').2
  have eq₁ : c.k = 0 := c.zero_k (w.unshared hη).unshared
  have eq₂ : u.chart.v h = c.v h := by rw [chart,hs,ite_eq_left rfl,c.flip_v]
  rw [eq₂] at hem
  rw [← u.point_twice p,hem]
  simp [atPoint,hs,Chart.swap,mirror,eq₁]

theorem wide_same (v : Wing w) (hu : u.wide) (hv : v.wide) : u = v := by
  have h₁ := u.assigned_mem (u.leads_takes hu.1)
  have h₂ := v.assigned_mem (v.leads_takes hv.1)
  rw [(u.leading_frame hu.1).2,id_eq] at h₁
  rw [(v.leading_frame hv.1).2,id_eq] at h₂
  exact u.same v h₁ h₂

end Prismatoid.Wing

end

/-! ## PrismatoidPosition -/

/-!
Classify every point of an upper triangle. Away from its pivot
the point lies on the attachment rib of the first triangle, has a
location with normal in the assigned interval, or lies in the
sweep of the lid hinge in the exceptional case.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} (u : Wing w) {x h : ℝ} {p : Point}

structure Tether (h x : ℝ) (p : Point) : Prop where
  first : u.firstAt x
  endpt : u.leftEnd h x = u.attach h
  along : p ∈ segment ℝ u.o.b (u.attach h)
  native : p ∈ c.home h u.anchor
  tag : located c.B c.A h u.anchor p

def AssignedTo (h : ℝ) (p : Point) :=
  ∃ y, u.assigns y ∧ located c.B c.A h y p

structure Beyond (h : ℝ) (p : Point) : Prop where
  wide : u.wide
  angle : w.β h ≤ -(π/2)
  swept : Swept (w.lidAt h) p
  off : p ≠ (c.v h,0)

theorem on_home (h : ℝ) (hp : u.atPoint p ∈ segment ℝ u.fan.b (u.fan.attached h)) :
    p ∈ c.home h u.anchor := by
  have he : u.atPoint p ∈ u.chart.home h u.fan.L := attached_in (f := u.fan) u.first.1 hp
  rwa [u.at_home,u.member] at he

theorem tether (hh : 0 < h) (hx : u.fan.takes x) (hn : p ≠ u.o.b)
    (hf : u.firstAt x) (hp : u.atPoint p ∈ segment ℝ u.fan.b (u.fan.attached h)) :
    u.Tether h x p := by
  have he : u.fan.edgePoint h x = u.fan.attached h := u.fan.attached_place hh hx hf
  have hno : u.atPoint p ≠ u.fan.b :=
    fun e => hn (by simpa only [show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
      using congrArg u.atPoint e)
  refine ⟨hf,congrArg u.atPoint he,?_,u.on_home h hp,?_⟩
  · have hm := mem_image_of_mem u.atPoint hp
    rw [u.seg_image,show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice,u.point_twice] at hm
    exact hm
  · have hw := u.tag (u.fan.attached_location u.first.1 hp hno)
    change located c.B c.A h (u.angle (u.angle u.anchor)) p at hw
    rwa [angle_twice] at hw

theorem position (hh : 0 < h) (hx : u.fan.takes x) (hp : p ∈ u.panel h x)
    (hn : p ≠ u.o.b) :
    u.Tether h x p ∨ u.AssignedTo h p ∨ u.Beyond h p := by
  have hno : u.atPoint p ≠ u.fan.b :=
    fun e => hn (by simpa only [show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
      using congrArg u.atPoint e)
  have hcase : u.fan.fits h ∨ (u.wide ∧ w.β h ≤ -(π/2)) := by
    by_cases hw : u.wide
    · rcases le_or_gt (w.β h) (-(π/2)) with h | h
      · exact Or.inr ⟨hw,h⟩
      · exact Or.inl (u.wide_fits hh hw h)
    · exact Or.inl (u.fits hh hw)
  by_cases hr : ∀ t ∈ Ioc (0 : ℝ) 1,
      ¬Rays.Beyond u.fan.L (tip h u.fan.L u.fan.initial) (t • (u.atPoint p-u.fan.b))
  · rcases u.fan.classify_radial hh hx u.first.1 u.end_support (u.in_panel.mp hp) hno hr
      with ⟨ha,_,hf,_⟩ | ⟨y,hy,ht⟩
    · exact Or.inl (u.tether hh hx hn hf ha)
    · exact Or.inr (Or.inl ⟨u.angle y,by unfold assigns; rwa [angle_twice],u.tag ht⟩)
  push Not at hr
  obtain ⟨t,ht,hit⟩ := hr
  rcases hcase with hf | ⟨hw,ha⟩
  · exact (Rays.initial (u.fan.in_sector hh hx) (initial_polar hh _ _)
      (u.fan.progress hh hf hx) (radial_mem ((u.fan.triangle_iff hh hx).mp
      (u.in_panel.mp hp)) ht) hit).elim
  by_cases he : p = (c.v h,0)
  · refine Or.inl (u.tether hh hx hn ?_ ?_)
    · rw [u.wide_one hw hx]
      exact u.first_hinge hw.1
    · rw [(u.leading_frame hw.1).1,id_eq,u.leading_pin hw.1 h,he]
      exact right_mem_segment ℝ _ _
  exact Or.inr (Or.inr ⟨hw,ha,u.swept hh hw hx hp ht hit,he⟩)

theorem off_base (hh : 0 < h) (hx : u.fan.takes x) (hp : p ∈ u.panel h x)
    (hb : p ∈ c.B) : p = u.o.b := by
  by_contra hn
  rcases u.position hh hx hp hn with ha | ⟨_,_,ht⟩ | hw
  · exact ha.tag.outside hh hb
  · exact ht.outside hh hb
  · exact hw.swept.strict (w.roof hh).base hb

theorem base_vertex : Supports c.B u.anchor u.o.b := by
  unfold anchor
  split
  · exact u.o.pivot.last.1
  · exact u.o.pivot.first.1

variable {y : ℝ} {v : Wing w}

theorem Beyond.avoids_home {u : Wing w} (hw : u.Beyond h p) (hh : 0 < h)
    (hy : y ∈ c.t) : p ∉ c.home h y := by
  intro hp
  have hroot (h₀ : p ∈ c.home h 0) : False := hw.off (w.root_tip hh hw.wide.1.1.2 h₀
    (hw.swept.contact (w.root_clear hh) h₀))
  obtain ⟨hl,hr⟩ := c.base.list.range y hy
  rcases hl.eq_or_lt with hy₀ | hy₀
  · rw [← hy₀] at hp; exact hroot hp
  rcases hr.eq_or_lt with hy₁ | hy₁
  · rw [hy₁,Chart.home,face_end] at hp; exact hroot hp
  exact hw.swept.strict (w.strict_home hh hy ⟨hy₀,hy₁⟩) hp

theorem Beyond.avoids_panel {u : Wing w} (hw : u.Beyond h p) (hh : 0 < h)
    (hv : v ≠ u) (hy : v.fan.takes y) : p ∉ v.panel h y := by
  intro hp
  have hn : ¬v.wide := fun h => hv (v.wide_same u h hw.wide)
  have hz := hw.swept.contact (v.clear hh hn hy) hp
  exact hw.off (v.only_pin hh hn hy hp hz hw.wide.2.2 hw.wide.2.1 hw.angle)

theorem AssignedTo.avoids_home {u : Wing w} (hp : u.AssignedTo h p) (hh : 0 < h)
    (hy : y ∈ c.t) : p ∉ c.home h y := by
  obtain ⟨x,hx,ht⟩ := hp
  intro h
  rcases Native.classify h with hb | hw
  · exact ht.outside hh hb.1
  obtain ⟨hx₁,hx₂⟩ := u.inside hx
  obtain ⟨hy₁,hy₂⟩ := c.base.list.range _ hy
  have he := normal_unique (ht.unique hh hw) (by linarith) (by linarith)
  exact u.not_base hx (he.symm ▸ hy)

theorem AssignedTo.same {u : Wing w} (hp : u.AssignedTo h p) (hq : v.AssignedTo h p)
    (hh : 0 < h) : u = v := by
  obtain ⟨x,hx,ht⟩ := hp
  obtain ⟨y,hy,hv⟩ := hq
  obtain ⟨hx₁,hx₂⟩ := u.inside hx
  obtain ⟨hy₁,hy₂⟩ := v.inside hy
  have he := normal_unique (ht.unique hh hv) (by linarith) (by linarith)
  exact u.same v hx (he.symm ▸ hy)

theorem home_contact (hh : 0 < h) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) (hy : y ∈ c.t) (hy' : p ∈ c.home h y) (hb : p ∉ c.B) :
    u.Tether h x p ∧ normal u.anchor = normal y := by
  have hn : p ≠ u.o.b := fun he => hb (he.symm ▸ u.base_vertex.1)
  rcases u.position hh hx hp hn with ha | ha | ha
  · rcases Native.classify hy' with hm | hm
    · exact (hb hm.1).elim
    exact ⟨ha,ha.tag.unique hh hm⟩
  · exact (ha.avoids_home hh hy hy').elim
  · exact (ha.avoids_home hh hy hy').elim

theorem distinct_contact (hh : 0 < h) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) (hy : v.fan.takes y) (hy' : p ∈ v.panel h y)
    (hb : p ∉ c.B) (he : u ≠ v) :
    u.Tether h x p ∧ v.Tether h y p ∧ normal u.anchor = normal v.anchor := by
  have hn : p ≠ u.o.b := fun e => hb (e.symm ▸ u.base_vertex.1)
  have hn' : p ≠ v.o.b := fun e => hb (e.symm ▸ v.base_vertex.1)
  rcases u.position hh hx hp hn with ha | ha | ha
  · obtain ⟨ht,hm⟩ := v.home_contact hh hy hy' u.anchor_mem ha.native hb
    exact ⟨ha,ht,hm.symm⟩
  · rcases v.position hh hy hy' hn' with h | h | h
    · exact (ha.avoids_home hh v.anchor_mem h.native).elim
    · exact (he (ha.same h hh)).elim
    · exact (h.avoids_panel hh he hx hp).elim
  · exact (ha.avoids_panel hh he.symm hy hy').elim

theorem lid_contact (hh : 0 < h) (hx : u.fan.takes x)
    (hp : p ∈ u.panel h x) (hz : p ∈ w.lidAt h) : p ∈ w.hingeAt h := by
  by_cases hw : u.wide
  · rw [u.wide_one hw hx] at hp
    exact u.hinge_separate hh hw.1 hp hz
  · exact (u.contact hh hw hx hp hz).2.1

end Prismatoid.Wing

end

/-! ## PrismatoidRib -/

/-!
Retained ribs along a fan path. Consecutiveness is independent of
the height. At any positive height the two adjacent placements agree
along the entire rib. Conversely each non-pivot contact within a fan
occurs on one of these ribs.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} (u : Wing w) {x y z h : ℝ} {p : Point}

def enters (x h : ℝ) := segment ℝ u.o.b (u.leftEnd h x)
def exits (x h : ℝ) := segment ℝ u.o.b (u.rightEnd h x)

structure Follows (y x : ℝ) : Prop where
  prev : u.fan.takes x
  next : u.fan.takes y
  order : x < y
  gap : ∀ i ∈ u.fan.s, i < y → i ≤ x

theorem earlier (hy : u.fan.takes y) : u.firstAt y ∨ ∃ x, u.Follows y x := by
  by_cases he : u.firstAt y
  · exact Or.inl he
  · unfold firstAt at he
    push Not at he
    obtain ⟨i,hi,hi',hw⟩ := he
    obtain ⟨x,hx,hmax⟩ := (u.fan.s.filter (· < y)).exists_max_image id
      ⟨_,Finset.mem_filter.mpr ⟨hi,hi'⟩⟩
    obtain ⟨hxm,hx'⟩ := Finset.mem_filter.mp hx
    have hle (j) (hj : j ∈ u.fan.s) (h : j < y) : j ≤ x :=
      hmax j (Finset.mem_filter.mpr ⟨hj,h⟩)
    exact Or.inr ⟨x,u.fan.prior_arc hy hxm (hw.trans_le (hle i hi hi')) hx'.le,hy,hx',hle⟩

theorem Follows.unique {u : Wing w} (hw : u.Follows y x) (hv : u.Follows y z) : x = z :=
  (hv.gap _ hw.prev.1 hw.order).antisymm (hw.gap _ hv.prev.1 hv.order)

theorem Follows.not_first {u : Wing w} (hw : u.Follows y x) : ¬u.firstAt y :=
  fun h => hw.prev.2.1.not_ge (h _ hw.prev.1 hw.order)

def rank (x : ℝ) := (u.fan.s.filter (· < x)).card

theorem Follows.lower {u : Wing w} (hw : u.Follows y x) : u.rank x < u.rank y := by
  apply Finset.card_lt_card
  constructor
  · intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,h.trans hw.order⟩
  · intro hf
    exact (Finset.mem_filter.mp (hf (Finset.mem_filter.mpr ⟨hw.prev.1,hw.order⟩))).2.false

theorem along_path (P : ℝ → Prop)
    (start : ∀ x, u.fan.takes x → u.firstAt x → P x)
    (step : ∀ y x, u.Follows y x → P x → P y) (hx : u.fan.takes x) : P x := by
  suffices ∀ n : ℕ, ∀ i, u.fan.takes i → u.rank i ≤ n → P i from this _ x hx le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi hle
    rcases u.earlier hi with he | ⟨j,hj⟩
    · exact start _ hi he
    · exact step i j hj (ih _ (hj.lower.trans_le hle) j hj.prev le_rfl)

theorem pivot_on (x h : ℝ) : u.o.b ∈ u.enters x h := left_mem_segment ℝ _ _

theorem enters_subset (x h : ℝ) : u.enters x h ⊆ u.panel h x := by
  intro p hp
  have he : u.atPoint p ∈ segment ℝ u.fan.b (u.fan.edgePoint h x) := by
    apply (u.seg_iff _ _).mp
    rw [show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
    exact hp
  apply u.in_panel.mpr
  change _ ∈ triangle (u.fan.edgePoint h x) (u.fan.edgePoint h x + frame (u.fan.γ h x) 0 (u.fan.ℓ x)) u.fan.b
  apply (convex_convexHull ℝ _).segment_subset _ _ he
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)

theorem exits_subset (x h : ℝ) : u.exits x h ⊆ u.panel h x := by
  intro p hp
  let e := u.fan.edgePoint h x + frame (u.fan.γ h x) 0 (u.fan.ℓ x)
  have he : u.atPoint p ∈ segment ℝ u.fan.b e := by
    apply (u.seg_iff _ _).mp
    rw [show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
    exact hp
  apply u.in_panel.mpr
  change _ ∈ triangle (u.fan.edgePoint h x) e u.fan.b
  apply (convex_convexHull ℝ _).segment_subset _ _ he
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)

theorem joins_native (hh : 0 < h) (hx : u.fan.takes x) (hf : u.firstAt x) :
    u.enters x h ⊆ c.home h u.anchor := by
  intro p hp
  apply u.on_home
  rw [← u.fan.attached_place hh hx hf,← u.seg_iff,
    show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
  exact hp

theorem Follows.edge {u : Wing w} (f : u.Follows y x) (hh : 0 < h) :
    u.rightEnd h x = u.leftEnd h y := by
  let a := u.fan
  have he : a.edgeEnd h x = a.edgeStart h y := by
    apply Finset.sum_congr rfl
    intro i hi
    have ho : i ≤ x ↔ i < y := ⟨fun hm => hm.trans_lt f.order,f.gap i hi⟩
    simp only [ho,id]
  have hz := (a.intervals hh f.prev.2.1.le f.order (a.within f.next)).sum
  rw [he,sub_self,sub_eq_zero,← a.sum_first hh f.next.2.1 (a.within f.next),
    ← a.sum_last hh f.prev,sub_left_inj] at hz
  exact congrArg u.atPoint hz.symm

theorem Follows.joins {u : Wing w} (f : u.Follows y x) (hh : 0 < h) :
    u.enters y h ⊆ u.panel h x := by
  rw [enters,← f.edge hh]
  exact u.exits_subset _ _

theorem linked_rib (hh : 0 < h) (hx : u.fan.takes x) (hy : u.fan.takes y) (hl : x < y)
    (hp : p ∈ u.panel h x) (hp' : p ∈ u.panel h y) (hn : p ≠ u.o.b) :
    u.Follows y x ∧ p ∈ u.enters y h := by
  have ht : u.atPoint p ≠ u.fan.b := by
    change u.atPoint p ≠ u.atPoint u.o.b
    exact fun he => hn (by simpa only [point_twice] using congrArg u.atPoint he)
  obtain ⟨he,_,_,hg⟩ := u.fan.self_contact hh hx hy hl (u.in_panel.mp hp) (u.in_panel.mp hp') ht
  rw [← u.seg_iff,show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice] at he
  exact ⟨⟨hx,hy,hl,hg⟩,he⟩

theorem Tether.enters {u : Wing w} (ht : u.Tether h x p) : p ∈ u.enters x h := by
  rw [Wing.enters,ht.endpt]
  exact ht.along

end Prismatoid.Wing

end

/-! ## PrismatoidNet -/

/-!
The uncut hinges, with no height parameter in their selection.
A face placement and a hinge are each a family of point sets over
all heights. A bottom face uses the normal itself as its label to
identify 0 and 2π. A top triangle has its original angle in (0,2π).
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

inductive FaceId where
  | base
  | bottom (n : Point)
  | upper (x : ℝ)
  | lid

abbrev Patch := ℝ → Set Point

namespace Chart

def valid (c : Chart) (f : FaceId) : Prop :=
  match f with
  | .base | .lid => True
  | .bottom n => ∃ x ∈ c.t, normal x = n
  | .upper x => x ∈ c.s ∧ x ∉ c.t

def foot (c : Chart) (x : ℝ) : Patch := fun _ => {b | Supports c.B x b}

end Chart

namespace Plan

variable {c : Chart} {w : Plan c} {x y h : ℝ} {p : Point} {i j : FaceId} {S T : Patch}

def socket (w : Plan c) : FaceId := if 0 < w.η then .upper w.η else .bottom (normal 0)

inductive Side (w : Plan c) : FaceId → Patch → Prop where
  | home (x : ℝ) (hx : x ∈ c.t) : Side w (.bottom (normal x)) (fun h => c.home h x)
  | fan (u : Wing w) (x : ℝ) (hx : u.fan.takes x) :
      Side w (.upper (u.angle x)) (fun h => u.panel h x)

inductive Tile (w : Plan c) : FaceId → Patch → Prop where
  | base : Tile w .base (fun _ => c.B)
  | side (i : FaceId) (S : Patch) (hs : w.Side i S) : Tile w i S
  | lid : Tile w .lid w.lidAt

inductive Retain (w : Plan c) : FaceId → FaceId → Patch → Prop where
  | bottom (x : ℝ) (hx : x ∈ c.t) :
      Retain w (.bottom (normal x)) .base (c.foot x)
  | start (u : Wing w) (x : ℝ) (hx : u.fan.takes x) (hf : u.firstAt x) :
      Retain w (.upper (u.angle x)) (.bottom (normal u.anchor)) (u.enters x)
  | next (u : Wing w) (x y : ℝ) (hf : u.Follows y x) :
      Retain w (.upper (u.angle y)) (.upper (u.angle x)) (u.enters y)
  | cap : Retain w .lid w.socket w.hingeAt

def parent (w : Plan c) (j i : FaceId) := ∃ S, w.Retain i j S

inductive Joined (w : Plan c) (h : ℝ) (p : Point) : FaceId → FaceId → Prop where
  | same (i : FaceId) : Joined w h p i i
  | hinge {i j : FaceId} {S : Patch} (e : w.Retain i j S) (hp : p ∈ S h) : Joined w h p i j
  | symm {i j : FaceId} (e : Joined w h p i j) : Joined w h p j i
  | trans {i j k : FaceId} (e : Joined w h p i j) (e' : Joined w h p j k) : Joined w h p i k

theorem Side.valid (h : w.Side i S) : c.valid i := by
  cases h with
  | home x hx => exact ⟨x,hx,rfl⟩
  | fan u x hx => exact u.upper_triangle hx

theorem Tile.valid (h : w.Tile i S) : c.valid i := by
  cases h with
  | base | lid => trivial
  | side _ _ hs => exact hs.valid

theorem bottom_labels (hx : x ∈ c.t) (hy : y ∈ c.t) (he : normal x = normal y) :
    x = y ∨ (x = 0 ∧ y = 2*π) ∨ (x = 2*π ∧ y = 0) := by
  obtain ⟨h₁,h₂⟩ := c.base.list.range _ hx
  obtain ⟨h₃,h₄⟩ := c.base.list.range _ hy
  by_cases hl : y-2*π < x
  · by_cases hr : x < y+2*π
    · exact Or.inl (normal_unique he hl hr)
    · exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)
  · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)

theorem bottom_congr (hx : x ∈ c.t) (hy : y ∈ c.t) (he : normal x = normal y) :
    (fun h => c.home h x) = (fun h => c.home h y) ∧ c.foot x = c.foot y := by
  rcases bottom_labels hx hy he with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · subst y; exact ⟨rfl,rfl⟩
  · refine ⟨funext (fun h => (face_end _ _ _).symm),?_⟩
    funext h
    exact Set.ext fun _ => supports_end.symm
  · refine ⟨funext (fun h => face_end _ _ _),?_⟩
    funext h
    exact Set.ext fun _ => supports_end

theorem upper_labels {u v : Wing w} (hx : u.fan.takes x) (hy : v.fan.takes y)
    (he : u.angle x = v.angle y) : u = v ∧ x = y := by
  have h₁ := u.assigned_mem hx
  have h₂ := v.assigned_mem hy
  rw [← he] at h₂
  have hu := u.same v h₁ h₂
  subst v
  exact ⟨rfl,by simpa only [Wing.angle_twice] using congrArg u.angle he⟩

theorem Side.agree (h : w.Side i S) (h' : w.Side j T) (he : i = j) : S = T := by
  cases h with
  | home x hx =>
    cases h' with
    | home y hy => exact (bottom_congr hx hy (FaceId.bottom.inj he)).1
    | fan => contradiction
  | fan u x hx =>
    cases h' with
    | home => contradiction
    | fan v y hy =>
      obtain ⟨rfl,rfl⟩ := upper_labels hx hy (FaceId.upper.inj he)
      rfl

theorem Side.lateral (h : w.Side i S) : i ≠ .base ∧ i ≠ .lid := by
  cases h <;> simp

theorem Tile.unique (h : w.Tile i S) (h' : w.Tile i T) : S = T := by
  cases h with
  | base =>
    cases h' with
    | base => rfl
    | side _ _ h => exact (h.lateral.1 rfl).elim
  | lid =>
    cases h' with
    | lid => rfl
    | side _ _ h => exact (h.lateral.2 rfl).elim
  | side _ _ h =>
    cases h' with
    | base => exact (h.lateral.1 rfl).elim
    | lid => exact (h.lateral.2 rfl).elim
    | side _ _ h' => exact h.agree h' rfl

theorem coverage (w : Plan c) (i : FaceId) :
    c.valid i ↔ ∃! S, w.Tile i S := by
  constructor
  · intro hv
    suffices ∃ S, w.Tile i S by
      obtain ⟨S,h⟩ := this
      exact ⟨S,h,fun T ht => ht.unique h⟩
    cases i with
    | base => exact ⟨_,.base⟩
    | lid => exact ⟨_,.lid⟩
    | bottom n =>
      obtain ⟨x,hx,rfl⟩ := hv
      exact ⟨_,.side _ _ (.home x hx)⟩
    | upper x =>
      obtain ⟨u,hu,_⟩ := Wing.covered w hv.1 hv.2
      have hi := Side.fan u _ hu
      rw [u.angle_twice] at hi
      exact ⟨_,.side _ _ hi⟩
  · rintro ⟨S,h,_⟩
    exact h.valid

theorem leading_wing (w : Plan c) (hu : 0 < w.η) : ∃ u : Wing w, u.leads := by
  have hs := w.unshared hu
  obtain ⟨u,hx,_⟩ := Wing.covered w hs.upper (fun h => (hs.bottom _ h hu).false)
  exact ⟨u,u.of_hinge hu hx (u.angle_twice _)⟩

theorem connector (w : Plan c) :
    ∃ S, w.Side w.socket S ∧ ∀ h, 0 < h → w.hingeAt h ⊆ S h := by
  unfold socket
  rcases w.eta_range.1.eq_or_lt with he | he
  · rw [ite_eq_right he.not_lt]
    exact ⟨_,.home _ c.base.list.start,fun h _ => w.shared_attachment h he.symm⟩
  · rw [ite_eq_left he]
    obtain ⟨u,hl⟩ := w.leading_wing he
    have hi := Side.fan u _ (u.leads_takes hl)
    rw [(u.leading_frame hl).2,id_eq] at hi
    exact ⟨_,hi,fun _ hh => u.hinge_contains hh hl⟩

end Plan

end Prismatoid

end

/-! ## PrismatoidTree -/

/-!
The retained adjacencies form a finite rooted tree. Every non-base
face has exactly one parent and repeated parent steps reach the base.
Each retained hinge belongs to both incident closed faces.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} {x y h : ℝ} {p : Point}
variable {i j i' j' : FaceId} {S T U : Patch}

theorem Retain.single (a : w.Retain i j S) (b : w.Retain i' j' T) (he : i = i') :
    j = j' ∧ S = T := by
  cases a with
  | bottom x hx =>
    cases b with
    | bottom y hy => exact ⟨rfl,(bottom_congr hx hy (FaceId.bottom.inj he)).2⟩
    | _ => contradiction
  | start u x hx hf =>
    cases b with
    | start v y hy hg =>
      obtain ⟨rfl,rfl⟩ := upper_labels hx hy (FaceId.upper.inj he)
      exact ⟨rfl,rfl⟩
    | next v y z hg =>
      obtain ⟨rfl,rfl⟩ := upper_labels hx hg.next (FaceId.upper.inj he)
      exact (hg.not_first hf).elim
    | _ => contradiction
  | next u x y hf =>
    cases b with
    | start v z hz hg =>
      obtain ⟨rfl,rfl⟩ := upper_labels hf.next hz (FaceId.upper.inj he)
      exact (hf.not_first hg).elim
    | next v z t hg =>
      obtain ⟨rfl,rfl⟩ := upper_labels hf.next hg.next (FaceId.upper.inj he)
      rw [hf.unique hg]
      exact ⟨rfl,rfl⟩
    | _ => contradiction
  | cap =>
    cases b with
    | cap => exact ⟨rfl,rfl⟩
    | _ => contradiction

theorem Retain.faces (a : w.Retain i j U) :
    ∃ S T, w.Tile i S ∧ w.Tile j T ∧ ∀ h, 0 < h → U h ⊆ S h ∩ T h := by
  cases a with
  | bottom x hx =>
    refine ⟨_,_,.side _ _ (.home x hx),.base,?_⟩
    intro h _ p hp
    change Supports c.B x p at hp
    obtain ⟨a,ha⟩ := c.upper_pt x
    exact ⟨mem_face.mpr ⟨_,_,hp,ha,left_mem_segment ℝ _ _⟩,hp.1⟩
  | start u x hx hf =>
    refine ⟨_,_,.side _ _ (.fan u x hx),.side _ _ (.home _ u.anchor_mem),?_⟩
    exact fun h hh => subset_inter (u.enters_subset x h) (u.joins_native hh hx hf)
  | next u x y hf =>
    refine ⟨_,_,.side _ _ (.fan u y hf.next),.side _ _ (.fan u x hf.prev),?_⟩
    exact fun h hh => subset_inter (u.enters_subset y h) (hf.joins hh)
  | cap =>
    obtain ⟨S,hs,hm⟩ := w.connector
    exact ⟨_,_,.lid,.side _ _ hs,fun h hh => subset_inter (w.hinge_subset h) (hm h hh)⟩

theorem Retain.valid (a : w.Retain i j U) : c.valid i ∧ c.valid j := by
  obtain ⟨_,_,h,h',_⟩ := a.faces
  exact ⟨h.valid,h'.valid⟩

theorem Retain.incident (a : w.Retain i j U) (hi : w.Tile i S) (hj : w.Tile j T)
    (hh : 0 < h) : U h ⊆ S h ∩ T h := by
  obtain ⟨_,_,h₁,h₂,he⟩ := a.faces
  rw [hi.unique h₁,hj.unique h₂]
  exact he h hh

theorem side_parent (hs : w.Side i S) : ∃ j U, w.Retain i j U := by
  cases hs with
  | home x hx => exact ⟨_,_,.bottom x hx⟩
  | fan u x hx =>
    rcases u.earlier hx with he | ⟨y,hf⟩
    · exact ⟨_,_,.start u x hx he⟩
    · exact ⟨_,_,.next u y x hf⟩

theorem root_no_parent (w : Plan c) (i : FaceId) : ¬w.parent i .base := by
  rintro ⟨_,a⟩
  cases a

theorem unique_parent (w : Plan c) (hi : c.valid i) (hn : i ≠ .base) :
    ∃! j, w.parent j i := by
  obtain ⟨S,hs,_⟩ := (w.coverage i).mp hi
  suffices ∃ j U, w.Retain i j U by
    obtain ⟨j,U,h⟩ := this
    refine ⟨j,⟨U,h⟩,?_⟩
    rintro j' ⟨_,h'⟩
    exact (h'.single h rfl).1
  cases hs with
  | base => contradiction
  | side _ _ h => exact side_parent h
  | lid => exact ⟨_,_,.cap⟩

theorem Side.reaches (hs : w.Side i S) : Relation.ReflTransGen w.parent .base i := by
  cases hs with
  | home x hx => exact .single ⟨_,.bottom x hx⟩
  | fan u x hx =>
    apply u.along_path (fun t => Relation.ReflTransGen w.parent .base (.upper (u.angle t))) _ _ hx
    · intro y hy hf
      exact .tail (.single ⟨_,.bottom _ u.anchor_mem⟩) ⟨_,.start u y hy hf⟩
    · intro y z hf ih
      exact .tail ih ⟨_,.next u z y hf⟩

theorem reaches (w : Plan c) (hi : c.valid i) : Relation.ReflTransGen w.parent .base i := by
  obtain ⟨S,hs,_⟩ := (w.coverage i).mp hi
  cases hs with
  | base => exact .refl
  | side _ _ h => exact h.reaches
  | lid =>
    obtain ⟨_,h,_⟩ := w.connector
    exact .tail h.reaches ⟨_,.cap⟩

theorem accessible (w : Plan c) (i : FaceId) : Acc w.parent i := by
  by_cases hi : c.valid i
  · induction w.reaches hi with
    | refl => exact .intro _ fun j h => (w.root_no_parent j h).elim
    | @tail j i _ step ih =>
      obtain ⟨S,hs⟩ := step
      refine .intro _ ?_
      rintro k ⟨T,ht⟩
      rw [(ht.single hs rfl).1]
      exact ih hs.valid.2
  · refine .intro _ ?_
    rintro j ⟨_,h⟩
    exact (hi h.valid.1).elim

theorem wellFounded (w : Plan c) : WellFounded w.parent := ⟨w.accessible⟩

theorem valid_finite (c : Chart) : Set.Finite {f | c.valid f} := by
  let f (x : ℝ) := FaceId.bottom (normal x)
  have h₁ := c.t.finite_toSet.image f
  have h₂ := c.s.finite_toSet.image FaceId.upper
  apply ((h₁.union h₂).insert .base |>.insert .lid).subset
  intro i hi
  cases i with
  | base | lid => simp
  | bottom n =>
    obtain ⟨x,hx,rfl⟩ := hi
    exact Or.inr (Or.inr (Or.inl ⟨x,hx,rfl⟩))
  | upper x =>
    exact Or.inr (Or.inr (Or.inr ⟨x,hi.1,rfl⟩))

end Prismatoid.Plan

end

/-! ## PrismatoidEmbed -/

/-!
All pairwise contacts are identified by the chosen tree of hinges.
This checks boundary points as well as relative interiors, including
coincidences of several faces at a corner.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {c : Chart} {w : Plan c} {x y h : ℝ} {p : Point}
variable {i j : FaceId} {S T : Patch} {u v : Wing w}

theorem fan_corner (h : ℝ) (hx : u.fan.takes x) :
    w.Joined h u.o.b (.upper (u.angle x)) .base := by
  apply u.along_path (fun y => w.Joined h u.o.b (.upper (u.angle y)) .base) _ _ hx
  · intro y hy hf
    exact .trans (.hinge (.start u y hy hf) (u.pivot_on y h))
      (.hinge (.bottom _ u.anchor_mem) u.base_vertex)
  · intro y z hf ih
    exact .trans (.hinge (.next u z y hf) (u.pivot_on y h)) ih

theorem Side.base_contact (hs : w.Side i S) (hh : 0 < h) (hp : p ∈ S h) (hb : p ∈ c.B) :
    w.Joined h p i .base := by
  cases hs with
  | home x hx => exact .hinge (.bottom x hx) (Native.base_contact hh hp hb)
  | fan u x hx =>
    rw [u.off_base hh hx hp hb]
    exact fan_corner h hx

theorem same_fan (hh : 0 < h) (hx : u.fan.takes x) (hp : p ∈ u.panel h x)
    (hy : u.fan.takes y) (hp' : p ∈ u.panel h y) (hb : p ∉ c.B) :
    w.Joined h p (.upper (u.angle x)) (.upper (u.angle y)) := by
  have hn : p ≠ u.o.b := fun he => hb (he.symm ▸ u.base_vertex.1)
  rcases lt_trichotomy x y with ho | ho | ho
  · obtain ⟨hf,he⟩ := u.linked_rib hh hx hy ho hp hp' hn
    exact .symm (.hinge (.next u x y hf) he)
  · rw [ho]
    exact .same _
  · obtain ⟨hf,he⟩ := u.linked_rib hh hy hx ho hp' hp hn
    exact .hinge (.next u y x hf) he

theorem fans (hh : 0 < h) (hx : u.fan.takes x) (hp : p ∈ u.panel h x)
    (hy : v.fan.takes y) (hp' : p ∈ v.panel h y) (hb : p ∉ c.B) :
    w.Joined h p (.upper (u.angle x)) (.upper (v.angle y)) := by
  by_cases he : u = v
  · subst v; exact same_fan hh hx hp hy hp' hb
  obtain ⟨hu,hv,hm⟩ := u.distinct_contact hh hx hp hy hp' hb he
  have h₁ : w.Joined h p (.upper (u.angle x)) (.bottom (normal u.anchor)) :=
    .hinge (.start u x hx hu.first) hu.enters
  rw [hm] at h₁
  exact .trans h₁ (.symm (.hinge (.start v y hy hv.first) hv.enters))

theorem fan_bottom (hh : 0 < h) (hx : u.fan.takes x) (hp : p ∈ u.panel h x)
    (hy : y ∈ c.t) (hp' : p ∈ c.home h y) (hb : p ∉ c.B) :
    w.Joined h p (.upper (u.angle x)) (.bottom (normal y)) := by
  obtain ⟨hu,he⟩ := u.home_contact hh hx hp hy hp' hb
  rw [← he]
  exact .hinge (.start u x hx hu.first) hu.enters

theorem Side.meet (hs : w.Side i S) (ht : w.Side j T) (hh : 0 < h)
    (hp : p ∈ S h) (hp' : p ∈ T h) : w.Joined h p i j := by
  by_cases hb : p ∈ c.B
  · exact .trans (hs.base_contact hh hp hb) (.symm (ht.base_contact hh hp' hb))
  cases hs with
  | home x hx =>
    cases ht with
    | home y hy =>
      have he : normal x = normal y := by
        by_contra hn
        exact hb (Native.separate hh hp hp' hn).1.1
      rw [he]
      exact .same _
    | fan v y hy => exact .symm (fan_bottom hh hy hp' hx hp hb)
  | fan u x hx =>
    cases ht with
    | home y hy => exact fan_bottom hh hx hp hy hp' hb
    | fan v y hy => exact fans hh hx hp hy hp' hb

theorem root_hinge (w : Plan c) (hh : 0 < h) (hp : p ∈ c.home h 0)
    (hz : p ∈ w.lidAt h) : p ∈ w.hingeAt h := by
  rcases w.eta_range.1.eq_or_lt with e | e
  · exact (w.shared_hinge h e.symm).mpr (w.root_contact hh hp hz)
  · rw [w.root_tip hh e hp hz]
    exact w.pin_hinge h

theorem Side.on_hinge (hs : w.Side i S) (hh : 0 < h) (hp : p ∈ S h)
    (hz : p ∈ w.lidAt h) : p ∈ w.hingeAt h := by
  cases hs with
  | home x hx =>
    change p ∈ c.home h x at hp
    obtain ⟨hl,hr⟩ := c.base.list.range x hx
    rcases hl.eq_or_lt with hy | hy
    · rw [← hy] at hp
      exact w.root_hinge hh hp hz
    rcases hr.eq_or_lt with he | he
    · rw [he,Chart.home,face_end] at hp
      exact w.root_hinge hh hp hz
    obtain ⟨_,_,hw⟩ := w.strict_home hh hx ⟨hy,he⟩
    exact (hw p hp p hz).false.elim
  | fan u x hx => exact u.lid_contact hh hx hp hz

theorem Side.lid_contact (hs : w.Side i S) (hh : 0 < h) (hp : p ∈ S h)
    (hz : p ∈ w.lidAt h) : w.Joined h p i .lid := by
  obtain ⟨_,hw,hw'⟩ := w.connector
  have he := hs.on_hinge hh hp hz
  exact .trans (hs.meet hw hh hp (hw' h hh he)) (.symm (.hinge .cap he))

theorem caps (w : Plan c) (hh : 0 < h) (hb : p ∈ c.B) (hz : p ∈ w.lidAt h) : False := by
  obtain ⟨_,_,he⟩ := (w.roof hh).base
  exact (he p hb p hz).false

theorem Tile.meet (hs : w.Tile i S) (ht : w.Tile j T) (hh : 0 < h)
    (hp : p ∈ S h) (hp' : p ∈ T h) : w.Joined h p i j := by
  cases hs with
  | base =>
    cases ht with
    | base => exact .same _
    | side _ _ ht => exact .symm (ht.base_contact hh hp' hp)
    | lid => exact (w.caps hh hp hp').elim
  | side _ _ hs =>
    cases ht with
    | base => exact hs.base_contact hh hp hp'
    | side _ _ ht => exact hs.meet ht hh hp hp'
    | lid => exact hs.lid_contact hh hp hp'
  | lid =>
    cases ht with
    | base => exact (w.caps hh hp' hp).elim
    | side _ _ ht => exact .symm (ht.lid_contact hh hp' hp)
    | lid => exact .same _

end Prismatoid.Plan

end

/-! ## PrismatoidSolid -/

/-!
The physical hull in coordinates (p,z) with p in the horizontal
plane. The height coordinate is the actual z coordinate. Squared
length is the Euclidean sum of squares, not the product sup norm.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

abbrev Space := Point × ℝ

namespace Solid

variable {E F G : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  [AddCommMonoid G] [Module ℝ G] {f : E → F} {g : F → G}

def Aff (f : E → F) := ∀ (a b : E) (u v : ℝ), u+v = 1 →
  f (u • a + v • b) = u • f a + v • f b

theorem Aff.comp (hg : Aff g) (hf : Aff f) : Aff (g ∘ f) := by
  intro a b u v he
  rw [Function.comp_apply,hf _ _ _ _ he,hg _ _ _ _ he]
  rfl

theorem Aff.segment (h : Aff f) (a b : E) :
    f '' _root_.segment ℝ a b = _root_.segment ℝ (f a) (f b) := by
  ext x
  constructor
  · rintro ⟨_,⟨u,v,hu,hv,he,rfl⟩,rfl⟩
    exact ⟨u,v,hu,hv,he,(h _ _ _ _ he).symm⟩
  · rintro ⟨u,v,hu,hv,he,rfl⟩
    exact ⟨_,⟨u,v,hu,hv,he,rfl⟩,h _ _ _ _ he⟩

theorem Aff.join (hf : Aff f) (s t : Set E) :
    f '' convexJoin ℝ s t = convexJoin ℝ (f '' s) (f '' t) := by
  ext x
  rw [mem_convexJoin]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨a,ha,b,hb,hp⟩ := mem_convexJoin.mp hp
    exact ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,by
      rw [← hf.segment]; exact mem_image_of_mem _ hp⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,hp⟩
    rw [← hf.segment] at hp
    obtain ⟨p,hp,rfl⟩ := hp
    exact ⟨p,mem_convexJoin.mpr ⟨a,ha,b,hb,hp⟩,rfl⟩

variable {B A : Set Point} {x y z h k d : ℝ} {a b : Point} {p q : Space} {W : Set Space}

def lift (h : ℝ) (p : Point) : Space := (p,h)
def layer (A : Set Point) (z : ℝ) := lift z '' A
def exposed (A : Set Point) (x : ℝ) := {p | Supports A x p}
def hull (B A : Set Point) (h : ℝ) := convexJoin ℝ (layer B 0) (layer A h)
def wall (B A : Set Point) (h x : ℝ) := hull (exposed B x) (exposed A x) h

def square (p : Space) := FanMotion.sq p.1 + p.2^2

def Rigid (f : Space → Point) (W : Set Space) :=
  ∀ p ∈ W, ∀ q ∈ W, FanMotion.sq (f p-f q) = square (p-q)

theorem sq_zero {p : Point} : FanMotion.sq p = 0 ↔ p = 0 := by
  unfold FanMotion.sq
  constructor
  · intro h
    exact Prod.ext (show p.1 = 0 by nlinarith [sq_nonneg p.2])
      (show p.2 = 0 by nlinarith [sq_nonneg p.1])
  · rintro rfl; simp

theorem square_zero {p : Space} : square p = 0 ↔ p = 0 := by
  unfold square
  constructor
  · intro h
    have ht : 0 ≤ FanMotion.sq p.1 := by unfold FanMotion.sq; positivity
    have he : p.2 = 0 := by nlinarith
    exact Prod.ext (sq_zero.mp (by rw [he] at h; linarith)) he
  · rintro rfl; simp [FanMotion.sq]

theorem Rigid.inj {f : Space → Point} (hr : Rigid f W) : Set.InjOn f W := by
  intro p hp q hq he
  have hz := hr p hp q hq
  rw [he,sub_self,show FanMotion.sq 0 = 0 by simp [FanMotion.sq]] at hz
  exact sub_eq_zero.mp (square_zero.mp hz.symm)

theorem lift_aff (z : ℝ) : Aff (lift z) := by
  intro a b u v he
  apply Prod.ext
  · rfl
  · simp only [lift,Prod.snd_add,Prod.smul_snd,smul_eq_mul,← add_mul,he,one_mul]

theorem layer_mem : p ∈ layer A z ↔ p.1 ∈ A ∧ p.2 = z := by
  constructor
  · rintro ⟨a,ha,rfl⟩; exact ⟨ha,rfl⟩
  · rintro ⟨ha,e⟩; exact ⟨_,ha,by rw [← e]; rfl⟩

theorem convex_layer (hv : Convex ℝ A) (z : ℝ) : Convex ℝ (layer A z) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv' he
  exact ⟨_,hv ha hb hu hv' he,lift_aff z _ _ _ _ he⟩

theorem compact_layer (hc : IsCompact A) (z : ℝ) : IsCompact (layer A z) :=
  hc.image (by unfold lift; fun_prop)

theorem hull_eq (hb : Convex ℝ B) (ha : Convex ℝ A) (hb' : B.Nonempty) (ha' : A.Nonempty)
    (h : ℝ) : hull B A h = convexHull ℝ (layer B 0 ∪ layer A h) :=
  ((convex_layer hb _).convexHull_union (convex_layer ha _) (hb'.image _) (ha'.image _)).symm

theorem mem_hull : p ∈ hull B A h ↔ ∃ b ∈ B, ∃ a ∈ A, p ∈ segment ℝ (lift 0 b) (lift h a) := by
  rw [hull,mem_convexJoin]
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,_,⟨a,ha,rfl⟩,hp⟩
    exact ⟨b,hb,a,ha,hp⟩
  · rintro ⟨b,hb,a,ha,hp⟩
    exact ⟨_,⟨b,hb,rfl⟩,_,⟨a,ha,rfl⟩,hp⟩

theorem mem_wall : p ∈ wall B A h x ↔
    ∃ b a, Supports B x b ∧ Supports A x a ∧ p ∈ segment ℝ (lift 0 b) (lift h a) := by
  rw [wall,mem_hull]
  exact ⟨fun ⟨b,hb,a,ha,hp⟩ => ⟨b,a,hb,ha,hp⟩,fun ⟨b,a,hb,ha,hp⟩ => ⟨b,hb,a,ha,hp⟩⟩

theorem wall_end (B A : Set Point) (h : ℝ) : wall B A h (2*π) = wall B A h 0 := by
  ext p
  simp only [mem_wall,supports_end]

theorem in_hull (hp : p ∈ wall B A h x) : p ∈ hull B A h := by
  obtain ⟨b,a,hb,ha,he⟩ := mem_wall.mp hp
  exact mem_hull.mpr ⟨b,hb.1,a,ha.1,he⟩

theorem height_coord {u v : ℝ} (b a : Point) (hh : 0 < h) :
    ((u • lift 0 b + v • lift h a : Space).2)/h = v := by
  simp [lift,hh.ne']

theorem wall_plane (hh : 0 < h) (hp : p ∈ wall B A h x) :
    proj x p.1 = support B x + (p.2/h)*score B A x := by
  obtain ⟨b,a,hb,ha,u,v,hu,hv,he,rfl⟩ := mem_wall.mp hp
  rw [height_coord _ _ hh,score,support_eq hb,support_eq ha]
  change proj x (u • b + v • a) = _
  rw [proj_linear,show u = 1-v by linarith]
  ring

theorem wall_base (hh : 0 < h) (hp : p ∈ wall B A h x) (hz : p.2 = 0) :
    Supports B x p.1 := by
  obtain ⟨b,a,hb,ha,u,v,hu,hv,he,rfl⟩ := mem_wall.mp hp
  have ht := height_coord (u := u) (v := v) b a hh
  rw [hz,zero_div] at ht
  rw [← ht,show u = 1 by linarith,zero_smul,one_smul,add_zero]
  exact hb

theorem wall_top (hh : 0 < h) (hp : p ∈ wall B A h x) (hz : p.2 = h) :
    Supports A x p.1 := by
  obtain ⟨b,a,hb,ha,u,v,hu,hv,he,rfl⟩ := mem_wall.mp hp
  have ht := height_coord (u := u) (v := v) b a hh
  rw [hz,div_self hh.ne'] at ht
  rw [← ht,show u = 0 by linarith,zero_smul,one_smul,zero_add]
  exact ha

end Solid

end Prismatoid

end

/-! ## PrismatoidBloomPlane -/

/-!
Coordinates of an isometric placement into a supporting plane.
Here `g` is the upper support minus the lower support, the negative
of the signed gap used in the paper. The direction `x` is measured
from the same fixed horizontal axis as the planar development.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors Coordinates Development

variable {h x g : ℝ} {a b p q : Point}

/-- Send the horizontal frame to the orthonormal frame of a plane
through the base pivot. The tangential direction stays horizontal. -/
def onPlane (h g x : ℝ) (b p : Point) : Space :=
  let u := proj x (p-b)
  let v := tangent x (p-b)
  (b + frame x (g / H h g * u) v, h / H h g * u)

theorem onPlane_pivot : onPlane h g x b b = lift 0 b := by
  ext <;> simp [onPlane,lift,frame,tangent,proj]

theorem onPlane_sub : onPlane h g x b p - onPlane h g x b q =
    (frame x (g / H h g * proj x (p-q)) (tangent x (p-q)),
      h / H h g * proj x (p-q)) := by
  ext <;> simp [onPlane,frame,tangent,proj] <;> ring

theorem onPlane_isometry (hh : 0 < h) :
    square (onPlane h g x b p - onPlane h g x b q) = FanMotion.sq (p-q) := by
  rw [onPlane_sub,square]
  simp only [FanMotion.sq_frame]
  have he : (g/H h g)^2 + (h/H h g)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,add_comm (g^2),← H_sq]
    exact div_self (pow_ne_zero _ (H_pos hh g).ne')
  have rhs := FanMotion.sq_frame x (proj x (p-q)) (tangent x (p-q))
  rw [point_frame] at rhs
  rw [rhs]
  linear_combination (proj x (p-q))^2 * he

theorem onPlane_affine (h g x : ℝ) (b : Point) : Aff (onPlane h g x b) := by
  intro a p u v huv
  rw [show v = 1-u by linarith]
  ext <;> simp [onPlane,frame,tangent,proj] <;> ring

theorem onPlane_continuous {g : ℝ → ℝ} (hh : 0 < h) (hg : Continuous g) (b : Point) :
    Continuous (fun z : ℝ × Point => onPlane h (g z.1) z.1 b z.2) := by
  have hH : Continuous (fun z : ℝ × Point => H h (g z.1)) := by
    unfold H
    fun_prop
  have hn (z : ℝ × Point) : H h (g z.1) ≠ 0 := (H_pos hh _).ne'
  have hg' : Continuous (fun z : ℝ × Point => g z.1 / H h (g z.1)) :=
    (hg.comp continuous_fst).div hH hn
  have hh' : Continuous (fun z : ℝ × Point => h / H h (g z.1)) :=
    continuous_const.div hH hn
  have hu : Continuous (fun z : ℝ × Point => proj z.1 (z.2-b)) := by
    unfold proj
    fun_prop
  have hv : Continuous (fun z : ℝ × Point => tangent z.1 (z.2-b)) := by
    unfold tangent proj
    fun_prop
  have hu' := hg'.mul hu
  have hframe : Continuous (fun z : ℝ × Point =>
      frame z.1 (g z.1 / H h (g z.1) * proj z.1 (z.2-b)) (tangent z.1 (z.2-b))) := by
    unfold frame
    fun_prop
  exact (continuous_const.add hframe).prodMk (hh'.mul hu)

theorem onPlane_height (hh : 0 < h) :
    (onPlane h g x b p).2 = 0 ↔ proj x (p-b) = 0 := by
  exact mul_eq_zero_iff_left (div_pos hh (H_pos hh g)).ne'

theorem onPlane_on_table (hh : 0 < h) (hp : (onPlane h g x b p).2 = 0) :
    onPlane h g x b p = lift 0 p := by
  have he := onPlane_height hh |>.mp hp
  apply Prod.ext
  · change b + frame x (g / H h g * proj x (p-b)) (tangent x (p-b)) = p
    rw [he,mul_zero,← he,point_frame,add_sub_cancel]
  · exact hp

/-- The horizontal coordinate of a point in the moving plane
satisfies its supporting-plane equation at every signed height. -/
theorem onPlane_equation (hh : 0 < h) :
    proj x ((onPlane h g x b p).1-b) = g * ((onPlane h g x b p).2 / h) := by
  change proj x (b + _ - b) = _
  simp only [add_sub_cancel_left,frame_proj,sub_self,cos_zero,sin_zero,mul_one,mul_zero,add_zero]
  change g / H h g * proj x (p-b) = g * (h / H h g * proj x (p-b) / h)
  field_simp

/-- The developed rib of altitude `H h g` goes to the spatial rib,
including when the same rib belongs to several support planes. -/
theorem onPlane_rib (hh : 0 < h) (ha : proj x (a-b) = g) :
    onPlane h g x b (b + frame x (H h g) (tangent x (a-b))) = lift h a := by
  have hp := (H_pos hh g).ne'
  have he : g / H h g * H h g = g := div_mul_cancel₀ _ hp
  have hz : h / H h g * H h g = h := div_mul_cancel₀ _ hp
  change (b + frame x _ _, _) = _
  simp only [add_sub_cancel_left,frame_proj,tangent_frame,sub_self,cos_zero,sin_zero,
    mul_one,mul_zero,add_zero,zero_add,he,hz]
  rw [← ha,point_frame,add_sub_cancel]
  rfl

end Prismatoid.Bloom

end

/-! ## PrismatoidBloomFan -/

/-!
An inward rotation is represented by a planar development based at
an intermediate support direction, lifted into that support plane.
These lemmas locate crossings of the table and give the two tests
against the plane of the other fan of the same petal.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors Coordinates Development ArcTest
open FanChain FanMotion

variable {B : Set Point} {f : Fan} {p : Point} {y h : ℝ}

/-- The physical position of a development based at this fan's first
normal. In a sweep that normal is the current comparison direction. -/
def fanInSpace (f : Fan) (h : ℝ) :=
  onPlane h (proj f.L f.initial) f.L f.b

/-- A nonpivot point crossing the table is on a comparison arc
strictly after the current plane. The initial rib has positive
height away from the pivot. The classification is for entire
triangles, including their edges. -/
theorem fan_table_label (hh : 0 < h) (hw : f.R-f.L ≤ π/2)
    (hb : Supports B f.L f.b) (he : Supports B f.R f.b)
    (hy : f.takes y) (hp : p ∈ f.triangleAt h y) (hn : p ≠ f.b)
    (hz : (fanInSpace f h p).2 = 0) :
    ∃ t, f.interval t ∧ located B (Polygon.body f.s f.ℓ) h t p := by
  rcases f.classify hh hy hb he (f.ordinary hh hw) hp hn with hr | result
  · have hs : p-f.b ∈ rib (tip h f.L f.initial) := by
      simpa only [Fan.attached,add_sub_cancel_left] using rib_eq.mpr hr.1
    obtain ⟨s,hs,eq⟩ := hs
    have ht := (onPlane_height hh).mp hz
    rw [eq,proj_smul] at ht
    exact False.elim (by
      simp only [tip_normal] at ht
      have hsz : s = 0 := (mul_eq_zero.mp ht).resolve_right (H_pos hh _).ne'
      rw [hsz,zero_smul] at eq
      exact hn (sub_eq_zero.mp eq))
  · exact result

/-- In particular a fan crossing the table misses every point of the
base other than its own pivot. -/
theorem fan_table_off_base (hh : 0 < h) (hw : f.R-f.L ≤ π/2)
    (hb : Supports B f.L f.b) (he : Supports B f.R f.b)
    (hy : f.takes y) (hp : p ∈ f.triangleAt h y)
    (hz : (fanInSpace f h p).2 = 0) (hq : (fanInSpace f h p).1 ∈ B) : p = f.b := by
  by_contra hn
  obtain ⟨t,_,ht⟩ := fan_table_label hh hw hb he hy hp hn hz
  have eq : (fanInSpace f h p).1 = p := congrArg Prod.fst (onPlane_on_table hh hz)
  exact ht.outside hh (eq ▸ hq)

theorem fan_table_clear_label (hh : 0 < h) (hw : f.R-f.L ≤ π/2)
    (hb : Supports B f.L f.b) (he : Supports B f.R f.b)
    (hy : f.takes y) (hp : p ∈ f.triangleAt h y) (hn : p ≠ f.b)
    (hz : (fanInSpace f h p).2 = 0)
    (hq : located B (Polygon.body f.s f.ℓ) h t (fanInSpace f h p).1)
    (ht : ∀ v, f.interval v → normal v ≠ normal t) :
    False := by
  obtain ⟨v,hv,hl⟩ := fan_table_label hh hw hb he hy hp hn hz
  have eq : (fanInSpace f h p).1 = p := congrArg Prod.fst (onPlane_on_table hh hz)
  exact ht v hv (hl.unique hh (eq ▸ hq))

/-- Below the table, the moving point lies strictly past the
current fan pivot in the tangential direction of the bottom face.
This also holds at the instant the point passes through the table. -/
theorem below_tangent {L x g : ℝ} {b p : Point}
    (hh : 0 < h) (hl : L ≤ x) (hx : x-L ≤ π/2)
    (hlo : x-π/2 < θ) (hhi : θ < L+π)
    (hp : Polar θ (p-b)) (hz : (onPlane h g x b p).2 ≤ 0) :
    0 < tangent L ((onPlane h g x b p).1-b) := by
  have hu : proj x (p-b) ≤ 0 := by
    by_contra! he
    exact hz.not_gt (mul_pos (div_pos hh (H_pos hh g)) he)
  have hθ : L < θ := by
    by_contra! h
    exact hu.not_gt (hp.positive hlo (by linarith [pi_pos]))
  have ht := hp.left hθ hhi
  have hsin : 0 ≤ sin (x-L) := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hl)
    (by linarith [pi_pos])
  have hg : g / H h g ≤ 1 := (div_le_one (H_pos hh g)).mpr (H_bounds hh g).2.le
  have hge := mul_le_mul_of_nonpos_right hg hu
  have hm := mul_le_mul_of_nonneg_right hge hsin
  change 0 < tangent L (b + _ - b)
  rw [add_sub_cancel_left,tangent_frame]
  have he := congrArg (tangent L) (point_frame x (p-b))
  rw [tangent_frame] at he
  linarith

/-- Above the table, a point on the travel side of the hinged rib
strictly misses the predecessor plane, as soon as the moving plane
has a different normal. The hypotheses give the signed rib-order
test and the support inequality for its upper endpoint. -/
theorem above_predecessor {L x g z : ℝ} {a b p : Point}
    (hh : 0 < h) (hl : L < x) (hx : x-L < π)
    (ha : proj x (a-b) = g) (hb : proj L (a-b) ≤ z)
    (hz : 0 < (onPlane h g x b p).2)
    (ht : proj x (p-b) / H h g * tangent x (a-b) < tangent x (p-b)) :
    proj L ((onPlane h g x b p).1-b) < (onPlane h g x b p).2 / h * z := by
  have hf : (onPlane h g x b p).2 / h = proj x (p-b) / H h g := by
    change (h / H h g * proj x (p-b)) / h = _
    field_simp
  have hf' : 0 < proj x (p-b) / H h g := hf ▸ div_pos hz hh
  have hn : sin (L-x) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have ht' := mul_lt_mul_of_neg_right ht hn
  have hb' := mul_le_mul_of_nonneg_left hb hf'.le
  rw [proj_rotate L x,ha] at hb'
  change proj L (b + _ - b) < _
  rw [add_sub_cancel_left,frame_proj,hf]
  calc
    _ < (proj x (p-b) / H h g) * (g * cos (L-x) + tangent x (a-b)*sin (L-x)) := by
      linear_combination (norm := ring_nf) ht'
      norm_num
    _ ≤ _ := hb'

theorem polar_rib_order {s t x : ℝ} {p q : Point}
    (hp : Polar s p) (hq : Polar t q) (ho : s < t) (hw : t-s < π) :
    proj x q * tangent x p < proj x p * tangent x q := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,rfl⟩ := hq
  simp only [proj_frame,tangent_polar]
  have hsin := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ho) hw
  rw [show t-s = (t-x)-(s-x) by ring,sin_sub] at hsin
  nlinarith only [mul_pos (mul_pos hu hv) hsin]

/-- In a short fan, any point of the moving face at or below the
table, other than the pivot, is past the near endpoint of the
bottom edge in the forward tangential direction. -/
theorem fan_below_tangent {L : ℝ} (hh : 0 < h) (hL : L ≤ f.L)
    (hw : f.R-L ≤ π/2)
    (hy : f.takes y) (hp : p ∈ f.triangleAt h y) (hn : p ≠ f.b)
    (hz : (fanInSpace f h p).2 ≤ 0) :
    0 < tangent L ((fanInSpace f h p).1-f.b) := by
  let G := f.in_sector hh hy
  obtain ⟨θ,hθ,hpolar⟩ := G.polar ((f.triangle_iff hh hy).mp hp) (sub_ne_zero.mpr hn)
  have hl := (test_range h 0 f.L f.initial).1.trans_le hθ.1
  have hr := hθ.2.trans (test_range h 0 f.R f.final).2
  exact below_tangent hh hL (by linarith [f.order]) hl (by linarith) hpolar hz

/-- Above the table, the free side of the moving triangle is
strictly outside the original bottom plane. The first rib is
excluded because the sweep rotates around that rib. -/
theorem fan_above_predecessor {L z : ℝ} (hh : 0 < h) (hL : L < f.L) (hw : f.R-L ≤ π/2)
    (hb : proj L f.initial ≤ z) (hy : f.takes y) (hp : p ∈ f.triangleAt h y)
    (hn : p-f.b ∉ rib (tip h f.L f.initial))
    (hz : 0 < (fanInSpace f h p).2) :
    proj L ((fanInSpace f h p).1-f.b) < (fanInSpace f h p).2 / h * z := by
  let G := f.in_sector hh hy
  have htri := (f.triangle_iff hh hy).mp hp
  have hne : p-f.b ≠ 0 := fun eq => hn ⟨0,by simp,by rw [eq,zero_smul]⟩
  obtain ⟨θ,hθ,hpolar⟩ := G.polar htri hne
  have htip := initial_polar hh f.L f.initial
  have hs : test h 0 f.L f.initial < θ := by
    refine lt_of_le_of_ne hθ.1 ?_
    intro he
    obtain ⟨eq,hrib⟩ := G.near_rib htri (he.symm ▸ hpolar)
    exact hn (f.initial_contact hh hy ⟨eq.symm,hrib⟩).1
  have hu : 0 < proj f.L (p-f.b) := by
    by_contra! he
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (div_pos hh (H_pos hh _)).le he)) hz
  have hnear := hpolar.near
    (by linarith [hθ.1,(test_range h 0 f.L f.initial).1,pi_pos])
    (by linarith [hθ.2,(test_range h 0 f.R f.final).2,hw,hL,pi_pos]) hu
  have ht := polar_rib_order (x := f.L) htip hpolar hs
    (by linarith [hnear.2,(test_range h 0 f.L f.initial).1])
  rw [tip_normal,tip_tangent] at ht
  have ht' : proj f.L (p-f.b) / H h (proj f.L f.initial) * tangent f.L f.initial <
      tangent f.L (p-f.b) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (H_pos hh _)]
    simpa only [mul_comm (tangent f.L (p-f.b))] using ht
  have he : f.b + f.initial - f.b = f.initial := add_sub_cancel_left ..
  refine above_predecessor (a := f.b+f.initial) hh hL (by linarith [f.order,pi_pos]) ?_ ?_ hz ?_
  · rw [he]
  · rwa [he]
  · rwa [he]

/-- The opposite flat fan is in the predecessor plane and stays
on its own side of the pivot at or below the table. An inward
triangle misses that patch except possibly on its fixed rib. -/
theorem fan_clears_predecessor_patch {L g₀ : ℝ} {K : Set Space}
    (hh : 0 < h) (hL : L < f.L) (hw : f.R-L ≤ π/2)
    (hb : proj L f.initial ≤ g₀) (hy : f.takes y) (hp : p ∈ f.triangleAt h y)
    (hn : p-f.b ∉ rib (tip h f.L f.initial))
    (hplane : ∀ q ∈ K, proj L (q.1-f.b) = q.2/h*g₀)
    (hside : ∀ q ∈ K, q.2 ≤ 0 → tangent L (q.1-f.b) ≤ 0) :
    fanInSpace f h p ∉ K := by
  intro he
  rcases le_or_gt (fanInSpace f h p).2 0 with hz | hz
  · have hne : p ≠ f.b := fun e => hn ⟨0,by simp,by rw [e,sub_self,zero_smul]⟩
    exact (hside _ he hz).not_gt (fan_below_tangent hh hL.le hw hy hp hne hz)
  · have h := fan_above_predecessor hh hL hw hb hy hp hn hz
    rw [hplane _ he] at h
    exact (lt_irrefl _) h

end Prismatoid.Bloom

end

/-! ## PrismatoidFlatten -/

/-!
Affine maps from the physical support walls to the plane.
The native map uses height as the interpolation coefficient.
Turning the wall inside a fan adds only a planar rotation.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Development

variable {B A : Set Point} {x y z h k : ℝ} {a b : Point} {p q : Space}

def nativeMap (B A : Set Point) (h x : ℝ) (p : Space) : Point :=
  p.1 + frame x ((p.2 / h)*offset h (score B A x)) 0

theorem native_aff (B A : Set Point) (h x : ℝ) : Aff (nativeMap B A h x) := by
  intro p q u v _
  ext <;> simp [nativeMap,frame] <;> ring

theorem native_zero (B A : Set Point) (h x : ℝ) (b : Point) :
    nativeMap B A h x (lift 0 b) = b := by
  ext <;> simp [nativeMap,frame,lift]

theorem native_high (B A : Set Point) (hh : 0 < h) (x : ℝ) (a : Point) :
    nativeMap B A h x (lift h a) = top B A h x a := by
  simp [nativeMap,lift,div_self hh.ne',top]

theorem native_end (B A : Set Point) (h : ℝ) :
    nativeMap B A h (2*π) = nativeMap B A h 0 := by
  funext p
  rw [nativeMap,score_end,frame_end]
  rfl

theorem native_image (B A : Set Point) (hh : 0 < h) (x : ℝ) :
    nativeMap B A h x '' wall B A h x = face B A h x := by
  rw [wall,hull,(native_aff _ _ _ _).join,layer,layer,image_image,image_image]
  simp only [native_zero,native_high B A hh]
  change convexJoin ℝ (id '' exposed B x) _ = _
  rw [image_id]
  rfl

theorem sq_shift (a : Point) (x u : ℝ) :
    FanMotion.sq (a + frame x u 0) = FanMotion.sq a + 2*u*proj x a + u^2 := by
  unfold FanMotion.sq proj
  simp only [Prod.fst_add,Prod.snd_add,frame]
  linarith only [congrArg (fun t => u^2*t) (sin_sq_add_cos_sq x)]

theorem native_rigid (B A : Set Point) (hh : 0 < h) (x : ℝ) :
    Rigid (nativeMap B A h x) (wall B A h x) := by
  intro p hp q hq
  let g := score B A x
  let u := offset h g
  let r := p.2/h-q.2/h
  have he : u^2+2*u*g = h^2 := by unfold u offset; linarith only [H_sq h g]
  have hz : r*h = p.2-q.2 := by unfold r; rw [sub_mul,div_mul_cancel₀ _ hh.ne',div_mul_cancel₀ _ hh.ne']
  have hd : proj x (p.1-q.1) = r*g := by
    rw [proj_sub,wall_plane hh hp,wall_plane hh hq,add_sub_add_left_eq_sub,← sub_mul]
  have ha : nativeMap B A h x p - nativeMap B A h x q = p.1-q.1 + frame x (r*u) 0 := by
    rw [nativeMap,nativeMap,add_sub_add_comm]
    congr 1
    change frame x (p.2/h*u) 0 - frame x (q.2/h*u) 0 = _
    ext <;> simp [frame,r] <;> ring
  rw [ha,sq_shift,hd,square,Prod.fst_sub,Prod.snd_sub,← hz]
  linarith only [congrArg (fun t => r^2*t) he]

def twist (b : Point) (x y : ℝ) (a : Point) : Point :=
  b + frame y (proj x (a-b)) (tangent x (a-b))

theorem twist_aff (b : Point) (x y : ℝ) : Aff (twist b x y) := by
  intro p q u v he
  rw [show v = 1-u by linarith]
  ext <;> simp [twist,frame,tangent,proj] <;> ring

theorem twist_sq (b : Point) (x y : ℝ) (p q : Point) :
    FanMotion.sq (twist b x y p - twist b x y q) = FanMotion.sq (p-q) := by
  have ht : twist b x y p - twist b x y q =
      frame y (proj x (p-q)) (tangent x (p-q)) := by
    rw [twist,twist,add_sub_add_left_eq_sub,proj_sub,tangent_sub,proj_sub,tangent_sub,
      proj_sub,tangent_sub]
    ext <;> simp [frame] <;> ring
  rw [ht,sq_frame,← sq_frame x,point_frame]

theorem twist_center (b : Point) (x y : ℝ) : twist b x y b = b := by
  ext <;> simp [twist,tangent,proj,frame]

theorem turn_top (hb : Supports B x b) (ha : Supports A x a) (hh : 0 < h)
    (C : Set Point) (L : ℝ) :
    twist b x (angleAt h C L x) (top B A h x a) = b + place h C L x (a-b) := by
  rw [twist,Native.top_eq hb ha,add_sub_cancel_left,tip_normal,tip_tangent,place_frame hh]

theorem fst_aff : Aff (Prod.fst : Space → Point) := fun _ _ _ _ _ => rfl

theorem fst_rigid (A : Set Point) (z : ℝ) :
    Rigid Prod.fst (layer A z) := by
  rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩
  simp [square,lift]

theorem fst_image (A : Set Point) (z : ℝ) : Prod.fst '' layer A z = A := by
  rw [layer,image_image]
  exact image_id _

theorem lid_aff (σ v : ℝ) : Aff (reflect σ v ∘ (Prod.fst : Space → Point)) :=
  Aff.comp (fun _ _ _ _ he => Reflection.affine _ _ _ _ he) fst_aff

theorem lid_rigid (A : Set Point) (z σ v : ℝ) :
    Rigid (reflect σ v ∘ Prod.fst) (layer A z) := by
  intro p hp q hq
  rw [Function.comp_apply,Function.comp_apply,Reflection.reflected_sq]
  exact fst_rigid A z p hp q hq

end Prismatoid.Solid

end

/-! ## PrismatoidBloomTravel -/

/-!
The flat tail of a fan can be developed from an intermediate
support direction without changing any lengths or its contact
pairs. The coordinates agree with the original facet at the
instant when its plane joins the flat tail.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors Coordinates Development ArcTest
open FanChain FanMotion Native

variable {B : Set Point} (f : Fan) {h x y : ℝ}

/-- Restrict a fan to the segment of normals from the moving plane
to the triangle under consideration, including that last triangle. -/
def restart (x y : ℝ) (hl : f.L ≤ x) (he : x < y) (hr : y ≤ f.R) : Fan :=
  { f with
    L := x
    R := y
    takeLast := true
    start := f.start.trans hl
    stop := hr.trans f.stop
    order := he
    width := by linarith [f.width] }

theorem restart_takes (hl : f.L ≤ x) (he : x < y) (hr : y ≤ f.R) (hy : y ∈ f.s) :
    (restart f x y hl he hr).takes y :=
  ⟨hy,he,Or.inr ⟨rfl,rfl⟩⟩

/-- Develop triangle `y` in the horizontal frame based at `x`.
All these developments use the same planar rigid motion on the
already flat part. -/
def planeDevelopment (B : Set Point) (h x y : ℝ) (p : Space) : Point :=
  twist f.b y (angleAt h f.upper x y) (nativeMap B (Polygon.body f.s f.ℓ) h y p)

/-- Place that development in the current physical support plane. -/
def traveling (B : Set Point) (h x y : ℝ) (p : Space) : Space :=
  onPlane h (support f.upper x) x f.b (planeDevelopment f B h x y p)

theorem traveling_rigid (hh : 0 < h) (p q : Space)
    (hp : p ∈ wall B (Polygon.body f.s f.ℓ) h y)
    (hq : q ∈ wall B (Polygon.body f.s f.ℓ) h y) :
    square (traveling f B h x y p - traveling f B h x y q) = square (p-q) := by
  rw [traveling,traveling,onPlane_isometry hh,planeDevelopment,planeDevelopment,twist_sq]
  exact native_rigid _ _ hh _ p hp q hq

theorem angleAt_continuous_start (hh : 0 < h) (A : Set Point) (hc : IsCompact A) (y : ℝ) :
    Continuous (fun x => angleAt h A x y) := by
  have hg := support_continuous hc
  have hr := (rate_cont hh).comp hg
  have integrable (a b : ℝ) : IntervalIntegrable (fun x => rate h (support A x))
      MeasureTheory.volume a b := hr.intervalIntegrable _ _
  have hc' : Continuous (fun x => turn h (support A) 0 x) :=
    intervalIntegral.continuous_primitive integrable _
  have he (x : ℝ) : angleAt h A x y =
      x + (turn h (support A) 0 y - turn h (support A) 0 x) := by
    unfold angleAt
    linarith [turn_add hh hg 0 x y]
  simp only [he]
  exact continuous_id.add (continuous_const.sub hc')

theorem traveling_continuous (B : Set Point) (hh : 0 < h) (y : ℝ) :
    Continuous (fun z : ℝ × Space => traveling f B h z.1 y z.2) := by
  have hn : Continuous (nativeMap B (Polygon.body f.s f.ℓ) h y) := by
    unfold nativeMap frame
    fun_prop
  have ha : Continuous (fun z : ℝ × Space => angleAt h f.upper z.1 y) :=
    (angleAt_continuous_start hh _ f.compact y).comp continuous_fst
  have hp : Continuous (fun z : ℝ × Space => planeDevelopment f B h z.1 y z.2) := by
    unfold planeDevelopment twist frame tangent proj
    fun_prop
  let placeInSupport := fun z : ℝ × Point => onPlane h (support f.upper z.1) z.1 f.b z.2
  have hf : Continuous placeInSupport := onPlane_continuous hh (support_continuous f.compact) f.b
  let loc := fun z : ℝ × Space => (z.1,planeDevelopment f B h z.1 y z.2)
  have hc : Continuous loc := continuous_fst.prodMk hp
  change Continuous (placeInSupport ∘ loc)
  exact hf.comp hc

theorem native_inverse {A B : Set Point} {b : Point} {p : Space}
    (hh : 0 < h) (hb : Supports B x b) (hp : p ∈ wall B A h x) :
    onPlane h (score B A x) x b (nativeMap B A h x p) = p := by
  let g := score B A x
  let k := p.2/h
  have hg : H h g ≠ 0 := (H_pos hh g).ne'
  have he : proj x (p.1-b) = k*g := by
    rw [proj_sub,wall_plane hh hp,support_eq hb]
    ring
  have hu : proj x (nativeMap B A h x p-b) = k * H h g := by
    rw [proj_sub,nativeMap,proj_plus,frame_proj,sub_self,cos_zero,sin_zero]
    rw [proj_sub] at he
    simp only [mul_zero,mul_one,add_zero]
    change proj x p.1 + k * offset h g - proj x b = _
    unfold offset
    linarith only [he]
  have hv : tangent x (nativeMap B A h x p-b) = tangent x (p.1-b) := by
    rw [tangent_sub,nativeMap,tangent_plus,tangent_frame,sub_self,sin_zero,cos_zero]
    simp only [mul_zero,zero_mul,add_zero,tangent_sub]
  change (b + frame x (g / H h g * _) _, h / H h g * _) = p
  rw [hu,hv]
  have h1 : g / H h g * (k * H h g) = k*g := by field_simp
  have h2 : h / H h g * (k * H h g) = p.2 := by
    unfold k
    field_simp
  rw [h1,h2,← he,point_frame,add_sub_cancel]

theorem support_relative (hb : Supports B x f.b) :
    support f.upper x = score B (Polygon.body f.s f.ℓ) x := by
  obtain ⟨a,ha⟩ := support_exists (Polygon.compact f.s f.ℓ)
    ⟨_,Polygon.before_mem f.s f.ℓ 0⟩ x
  unfold Fan.upper
  rw [support_eq (rel_support f.b ha),score_eq hb ha,difference,proj_sub]

theorem traveling_native {p : Space} (hh : 0 < h) (hb : Supports B y f.b)
    (hp : p ∈ wall B (Polygon.body f.s f.ℓ) h y) :
    traveling f B h y y p = p := by
  rw [traveling,planeDevelopment,start_angle,twist,point_frame,add_sub_cancel,
    support_relative f hb]
  exact native_inverse hh hb hp

theorem planeDevelopment_image (hh : 0 < h) (hl : f.L ≤ x) (he : x < y)
    (hy : f.takes y) (hb : exposed B y = {f.b}) :
    planeDevelopment f B h x y '' wall B (Polygon.body f.s f.ℓ) h y =
      (restart f x y hl he (f.within hy)).triangleAt h y := by
  let r := restart f x y hl he (f.within hy)
  have hy' : r.takes y := restart_takes f hl he (f.within hy) hy.1
  have hs : Supports B y f.b := show f.b ∈ exposed B y by rw [hb]; exact mem_singleton _
  have e : exposed (Polygon.body f.s f.ℓ) y =
      segment ℝ (Polygon.before f.s f.ℓ y) (Assembly.afterVertex f.s f.ℓ y) :=
    Set.ext fun _ => f.cap.face (Reversal.full f.cap hy.1)
  have hf : Aff (planeDevelopment f B h x y) :=
    (twist_aff _ _ _).comp (native_aff _ _ _ _)
  have hm (z : Point) (hz : Supports (Polygon.body f.s f.ℓ) y z) :
      planeDevelopment f B h x y (lift h z) = f.b + place h f.upper x y (z-f.b) := by
    rw [planeDevelopment,native_high _ _ hh,turn_top hs hz hh]
  have ha : Supports (Polygon.body f.s f.ℓ) y (Polygon.before f.s f.ℓ y) :=
    show _ ∈ exposed _ _ by rw [e]; exact left_mem_segment _ _ _
  have hz : Supports (Polygon.body f.s f.ℓ) y (Assembly.afterVertex f.s f.ℓ y) :=
    show _ ∈ exposed _ _ by rw [e]; exact right_mem_segment _ _ _
  rw [wall,hull,hf.join,hb,e,layer,layer,image_singleton,(lift_aff _).segment,
    image_singleton,hf.segment,hm _ ha,hm _ hz]
  rw [show planeDevelopment f B h x y (lift 0 f.b) = f.b by
    rw [planeDevelopment,native_zero,twist_center]]
  rw [convexJoin_singleton_segment]
  change triangle r.b (r.b + r.first h y) (r.b + r.last h y) = r.triangleAt h y
  rw [← r.sum_first hh he le_rfl,← r.sum_last hh hy',add_sub_cancel,add_sub_cancel]
  exact tri_cycle.symm

theorem traveling_table_label {p : Space} (hh : 0 < h) (hl : f.L ≤ x) (he : x < y)
    (hy : f.takes y) (hw : y-f.L ≤ π/2)
    (hx : Supports B x f.b) (hb : exposed B y = {f.b})
    (hp : p ∈ wall B (Polygon.body f.s f.ℓ) h y)
    (hz : (traveling f B h x y p).2 = 0)
    (hn : (traveling f B h x y p).1 ≠ f.b) :
    ∃ t ∈ Ioc x y, located B (Polygon.body f.s f.ℓ) h t (traveling f B h x y p).1 := by
  let r := restart f x y hl he (f.within hy)
  let q := planeDevelopment f B h x y p
  have hu : support f.upper x = proj r.L r.initial := by
    change support r.upper r.L = proj r.L r.initial
    exact support_eq r.initial_support.1
  have hmap : traveling f B h x y p = fanInSpace r h q := by
    rw [traveling,hu]
    rfl
  have hq : q ∈ r.triangleAt h y := by
    change q ∈ (restart f x y hl he (f.within hy)).triangleAt h y
    rw [← planeDevelopment_image f hh hl he hy hb]
    exact mem_image_of_mem _ hp
  have eq : (traveling f B h x y p).1 = q := by
    rw [hmap]
    have hz' : (fanInSpace r h q).2 = 0 := hmap ▸ hz
    exact congrArg Prod.fst (onPlane_on_table hh hz')
  have hb' : Supports B y f.b := show f.b ∈ exposed B y by rw [hb]; exact mem_singleton _
  have hw' : r.R-r.L ≤ π/2 := show y-x ≤ π/2 by linarith
  obtain ⟨t,ht,loc⟩ := fan_table_label hh hw' hx hb'
    (restart_takes f hl he (f.within hy) hy.1) hq (eq ▸ hn) (hmap ▸ hz)
  exact ⟨t,⟨ht.1,ht.2.elim LT.lt.le (fun he' => he'.1.le)⟩,eq.symm ▸ loc⟩

theorem twist_delta (b p : Point) (x y : ℝ) :
    twist b x y p = b + frame (y-x) (p-b).1 (p-b).2 := by
  unfold twist tangent proj frame
  rw [cos_sub,sin_sub,cos_add_pi_div_two,sin_add_pi_div_two]
  ext <;> simp <;> ring

theorem twist_trans (b p : Point) (x y z : ℝ) :
    twist b y z (twist b x y p) = twist b x z p := by
  rw [twist_delta b _ y z,twist_delta b p x y,add_sub_cancel_left,twist_delta,
    show z-x = (z-y)+(y-x) by ring]
  ext <;> simp only [frame,Prod.fst_add,Prod.snd_add,cos_add,sin_add] <;> ring

theorem twist_injective (b : Point) (x y : ℝ) : Function.Injective (twist b x y) := by
  intro p q he
  have e := congrArg (twist b y x) he
  simp only [twist_trans] at e
  simpa only [twist,point_frame,add_sub_cancel] using e

/-- Re-rooting a fan changes its planar placement by one rotation
for every face of the flat tail. -/
theorem planeDevelopment_rebase (B : Set Point) (hh : 0 < h) (p : Space) :
    planeDevelopment f B h x y p = twist f.b (angleAt h f.upper f.L x) x
      (planeDevelopment f B h f.L y p) := by
  have he : angleAt h f.upper x y =
      angleAt h f.upper f.L y - angleAt h f.upper f.L x + x := by
    unfold angleAt
    linarith [turn_add hh (support_continuous f.compact) f.L x y]
  unfold planeDevelopment
  rw [he,twist_delta f.b _ (angleAt h f.upper f.L x) x,
    twist_delta f.b _ y (angleAt h f.upper f.L y),add_sub_cancel_left,twist_delta,
    show angleAt h f.upper f.L y - angleAt h f.upper f.L x + x - y =
      (x-angleAt h f.upper f.L x)+(angleAt h f.upper f.L y-y) by ring]
  ext <;> simp [frame,cos_add,sin_add] <;> ring

theorem onPlane_injective (hh : 0 < h) (g x : ℝ) (b : Point) :
    Function.Injective (onPlane h g x b) := by
  intro p q he
  have e := onPlane_isometry (b := b) (x := x) (g := g) (p := p) (q := q) hh
  rw [he,sub_self,square,show FanMotion.sq (0 : Space).1 = 0 by simp [FanMotion.sq]] at e
  have e' : FanMotion.sq (p-q) = 0 := by simpa using e.symm
  exact sub_eq_zero.mp (sq_zero.mp e')

/-- The flat pieces of a moving fan preserve exactly their planar
contact relation during the whole rotation. -/
theorem traveling_contacts (hh : 0 < h) (z : ℝ) (p q : Space) :
    traveling f B h x y p = traveling f B h x z q ↔
      planeDevelopment f B h f.L y p = planeDevelopment f B h f.L z q := by
  unfold traveling
  rw [(onPlane_injective hh _ _ _).eq_iff,planeDevelopment_rebase f (x := x) (y := y) B hh,
    planeDevelopment_rebase f (x := x) (y := z) B hh,(twist_injective _ _ _).eq_iff]

theorem traveling_fix_rib {a : Point} {p : Space} (hh : 0 < h) (hl : x ≤ y)
    (hw : y-x < π) (hb : Supports B y f.b)
    (hx : Supports (Polygon.body f.s f.ℓ) x a)
    (hy : Supports (Polygon.body f.s f.ℓ) y a)
    (hp : p ∈ segment ℝ (lift 0 f.b) (lift h a)) :
    traveling f B h x y p = p := by
  have hg := rel_support f.b hx
  have hy' := rel_support f.b hy
  have he : place h f.upper x y (a-f.b) = tip h x (a-f.b) := by
    rcases hl.eq_or_lt with e | e
    · subst y
      exact start_place hh _ _ _
    · exact (fixed_place hh f.compact x hg hy' e hw).symm.trans (start_place hh _ _ _)
  have hsupport : support f.upper x = proj x (a-f.b) := support_eq hg
  have hlo : traveling f B h x y (lift 0 f.b) = lift 0 f.b := by
    rw [traveling,planeDevelopment,native_zero,twist_center,onPlane_pivot]
  have hhi : traveling f B h x y (lift h a) = lift h a := by
    have hw' : tip h x (a-f.b) = frame x (H h (proj x (a-f.b))) (tangent x (a-f.b)) := by
      rw [← tip_normal h x (a-f.b),← tip_tangent h x (a-f.b),point_frame]
    rw [traveling,planeDevelopment,native_high _ _ hh,turn_top hb hy hh,he,hw',hsupport]
    exact onPlane_rib hh rfl
  have ha : Aff (traveling f B h x y) :=
    (onPlane_affine _ _ _ _).comp ((twist_aff _ _ _).comp (native_aff _ _ _ _))
  obtain ⟨u,v,_,_,huv,rfl⟩ := hp
  rw [ha _ _ _ _ huv,hlo,hhi]

theorem support_wall_characterization {A B : Set Point} {a b : Point} {q : Space}
    (hh : 0 < h) (ha : Supports A x a) (hb : Supports B x b)
    (hq : q ∈ hull B A h) :
    proj x (q.1-b) = proj x (a-b)*(q.2/h) ↔ q ∈ wall B A h x := by
  refine ⟨?_,fun hp => ?_⟩
  · obtain ⟨b',hb',a',ha',u,v,hu,hv,he,rfl⟩ := mem_hull.mp hq
    rw [height_coord _ _ hh,proj_sub,proj_sub]
    change proj x (u • b' + v • a') - proj x b = _ → _
    rw [proj_linear]
    intro hp
    have hl : u*(proj x b - proj x b') + v*(proj x a - proj x a') = 0 := by
      linear_combination -hp + proj x b * he
    have ht := mul_nonneg hu (sub_nonneg.mpr (hb.2 _ hb'))
    have ht' := mul_nonneg hv (sub_nonneg.mpr (ha.2 _ ha'))
    have eqb : u = 0 ∨ proj x b = proj x b' :=
      (mul_eq_zero.mp (by linarith [hl,ht'] : u*(proj x b - proj x b') = 0)).imp_right sub_eq_zero.mp
    have eqa : v = 0 ∨ proj x a = proj x a' :=
      (mul_eq_zero.mp (by linarith [hl,ht] : v*(proj x a - proj x a') = 0)).imp_right sub_eq_zero.mp
    let bt := if u = 0 then b else b'
    let atop := if v = 0 then a else a'
    have hb'' : Supports B x bt := by
      by_cases eu : u = 0
      · simpa only [bt,ite_eq_left eu] using hb
      · refine ⟨by simpa only [bt,ite_eq_right eu] using hb',?_⟩
        intro w hw
        simpa only [bt,ite_eq_right eu,← eqb.resolve_left eu] using hb.2 w hw
    have ha'' : Supports A x atop := by
      by_cases ev : v = 0
      · simpa only [atop,ite_eq_left ev] using ha
      · refine ⟨by simpa only [atop,ite_eq_right ev] using ha',?_⟩
        intro w hw
        simpa only [atop,ite_eq_right ev,← eqa.resolve_left ev] using ha.2 w hw
    have hbt : u • lift 0 bt = u • lift 0 b' := by
      by_cases eu : u = 0 <;> simp [bt,eu]
    have hat : v • lift h atop = v • lift h a' := by
      by_cases ev : v = 0 <;> simp [atop,ev]
    exact mem_wall.mpr ⟨bt,atop,hb'',ha'',u,v,hu,hv,he,congrArg₂ (· + ·) hbt hat⟩
  · rw [proj_sub,wall_plane hh hp,support_eq hb,score_eq hb ha,difference,proj_sub]
    ring

/-- A point of a moving tail that is also on the original solid
lies on the exposed section of its instantaneous support plane. -/
theorem traveling_in_wall {p : Space} (hh : 0 < h) {a : Point}
    (hb : Supports B x f.b) (ha : Supports (Polygon.body f.s f.ℓ) x a)
    (hp : traveling f B h x y p ∈ hull B (Polygon.body f.s f.ℓ) h) :
    traveling f B h x y p ∈ wall B (Polygon.body f.s f.ℓ) h x := by
  have hg : support f.upper x = proj x (a-f.b) := by
    unfold Fan.upper
    exact support_eq (rel_support _ ha)
  apply (support_wall_characterization hh ha hb hp).mp
  rw [traveling,hg]
  exact onPlane_equation hh

theorem traveling_hull_contact {p : Space} (hh : 0 < h) {a : Point}
    (hb : exposed B x = {f.b}) (ha : exposed (Polygon.body f.s f.ℓ) x = {a})
    (hp : traveling f B h x y p ∈ hull B (Polygon.body f.s f.ℓ) h) :
    traveling f B h x y p ∈ segment ℝ (lift 0 f.b) (lift h a) := by
  have hb' : Supports B x f.b := show f.b ∈ exposed B x by rw [hb]; exact mem_singleton _
  have ha' : Supports (Polygon.body f.s f.ℓ) x a :=
    show a ∈ exposed _ _ by rw [ha]; exact mem_singleton _
  have hwall := traveling_in_wall f hh hb' ha' hp
  rw [wall,hull,hb,ha,layer,layer,image_singleton,image_singleton,convexJoin_singletons] at hwall
  exact hwall

end Prismatoid.Bloom

end

/-! ## PrismatoidBloomSwing -/

/-!
Swing a flat petal from its supporting wall to the plane of the
base. A normalized interpolation of the two perpendicular
directions gives the ordinary short rotation about the base edge.
In the open step every contact with the solid or the table lies
on the axis.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors Coordinates Development ArcTest
open FanMotion Native

variable {A B : Set Point} {a b p : Point} {q : Space} {x h g t : ℝ}

theorem hull_nonnegative (hh : 0 < h) (hq : q ∈ hull B A h) : 0 ≤ q.2 := by
  obtain ⟨b,a,hb,ha,u,v,hu,hv,he,rfl⟩ := mem_hull.mp hq
  change 0 ≤ u*0+v*h
  positivity

theorem hull_support_bound (hh : 0 < h) (hb : Supports B x b)
    (ha : Supports A x a) (hq : q ∈ hull B A h) :
    proj x (q.1-b) ≤ proj x (a-b)*(q.2/h) := by
  obtain ⟨b',hb',a',ha',u,v,hu,hv,he,rfl⟩ := mem_hull.mp hq
  rw [height_coord _ _ hh,proj_sub,proj_sub]
  change proj x (u • b' + v • a') - proj x b ≤ _
  rw [proj_linear]
  have h₁ := mul_le_mul_of_nonneg_left (hb.2 b' hb') hu
  have h₂ := mul_le_mul_of_nonneg_left (ha.2 a' ha') hv
  linear_combination h₁+h₂+proj x b*he

def swing (h g x t : ℝ) (b p : Point) : Space :=
  onPlane ((1-t)*h) ((1-t)*g+t) x b p

theorem swing_zero : swing h g x 0 b p = onPlane h g x b p := by
  simp [swing]

theorem swing_one : swing h g x 1 b p = Solid.lift 0 p := by
  have he : H 0 1 = 1 := by norm_num [H]
  simp only [swing,sub_self,zero_mul,zero_add,onPlane,he,div_one,one_mul,
    point_frame,add_sub_cancel,lift]

theorem swing_continuous (hh : 0 < h) :
    Continuous (fun z : ℝ × Point => swing h g x z.1 b z.2) := by
  have hp (t : ℝ) : 0 < H ((1-t)*h) ((1-t)*g+t) := by
    unfold H
    apply Real.sqrt_pos.mpr
    by_cases ht : t = 1
    · simp [ht]
    · have hv : (1-t)*h ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) hh.ne'
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv) (sq_nonneg _)
  have hH : Continuous (fun z : ℝ × Point => H ((1-z.1)*h) ((1-z.1)*g+z.1)) := by
    unfold H
    fun_prop
  have hg' : Continuous (fun z : ℝ × Point =>
      ((1-z.1)*g+z.1) / H ((1-z.1)*h) ((1-z.1)*g+z.1)) := by
    apply Continuous.div _ hH (fun z => (hp z.1).ne')
    fun_prop
  have hh' : Continuous (fun z : ℝ × Point =>
      ((1-z.1)*h) / H ((1-z.1)*h) ((1-z.1)*g+z.1)) := by
    apply Continuous.div _ hH (fun z => (hp z.1).ne')
    fun_prop
  have hu : Continuous (fun z : ℝ × Point => proj x (z.2-b)) := by
    unfold proj
    fun_prop
  have hv : Continuous (fun z : ℝ × Point => tangent x (z.2-b)) := by
    unfold tangent proj
    fun_prop
  have hu' := hg'.mul hu
  have hf : Continuous (fun z : ℝ × Point =>
      frame x (((1-z.1)*g+z.1) / H ((1-z.1)*h) ((1-z.1)*g+z.1) * proj x (z.2-b))
        (tangent x (z.2-b))) := by
    unfold frame
    fun_prop
  exact (continuous_const.add hf).prodMk (hh'.mul hu)

theorem swing_rigid (hh : 0 < h) (ht : t ∈ Icc (0 : ℝ) 1) (p p' : Point) :
    square (swing h g x t b p - swing h g x t b p') = FanMotion.sq (p-p') := by
  rcases ht.2.eq_or_lt with eq | hp
  · subst t
    simp [swing_one,square,lift]
  · exact onPlane_isometry (mul_pos (sub_pos.mpr hp) hh)

theorem swing_axis_constant (hu : proj x (p-b) = 0) (t : ℝ) :
    swing h g x t b p = lift 0 p := by
  have he : frame x 0 (tangent x (p-b)) = p-b := hu ▸ point_frame x (p-b)
  simp [swing,onPlane,hu,he,lift]

theorem swing_table_contact (hh : 0 < h) (ht : t < 1)
    (hz : (swing h g x t b p).2 = 0) : proj x (p-b) = 0 :=
  (onPlane_height (mul_pos (sub_pos.mpr ht) hh)).mp hz

theorem swing_hull_contact (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hb : Supports B x b) (ha : Supports A x a) (hg : g = proj x (a-b))
    (hp : swing h g x t b p ∈ hull B A h) : proj x (p-b) = 0 := by
  let s := (1-t)*h
  let c := (1-t)*g+t
  let u := proj x (p-b)
  have hs : 0 < s := mul_pos (sub_pos.mpr ht.2) hh
  have hu : 0 ≤ u := by
    by_contra! he
    exact (hull_nonnegative hh hp).not_gt (mul_neg_of_pos_of_neg (div_pos hs (H_pos hs c)) he)
  have e := hull_support_bound hh hb ha hp
  rw [← hg] at e
  change proj x (b + frame x (c / H s c * u) (tangent x (p-b)) - b) ≤
    g * (s / H s c * u / h) at e
  simp only [add_sub_cancel_left,frame_proj,sub_self,cos_zero,sin_zero,mul_one,
    mul_zero,add_zero] at e
  have er := mul_le_mul_of_nonneg_right e (H_pos hs c).le
  have hn : H s c ≠ 0 := (H_pos hs c).ne'
  have hr : c / H s c * u * H s c = c*u := by field_simp
  have hr' : g * (s / H s c * u / h) * H s c = g*(1-t)*u := by
    have he : s = (1-t)*h := rfl
    field_simp
    rw [he]
    ring
  rw [hr,hr'] at er
  change u = 0
  by_contra hne
  have hu' := lt_of_le_of_ne hu (Ne.symm hne)
  unfold c at er
  nlinarith only [er,mul_pos ht.1 hu']

theorem native_relative_projection (hh : 0 < h) (hb : Supports B x b)
    (hq : q ∈ wall B A h x) :
    proj x (nativeMap B A h x q-b) = (q.2/h) * H h (score B A x) := by
  rw [proj_sub,nativeMap,proj_plus,proj_frame,sub_self,cos_zero,mul_one,
    wall_plane hh hq,support_eq hb,offset]
  ring

/-- Original points of a wall on the base edge stay at exactly
their original positions for the entire swing. -/
theorem native_swing_fixed (hh : 0 < h) (hb : Supports B x b)
    (hq : q ∈ wall B A h x) (hz : q.2 = 0) (t : ℝ) :
    swing h (score B A x) x t b (nativeMap B A h x q) = q := by
  have he : proj x (nativeMap B A h x q-b) = 0 := by
    rw [native_relative_projection hh hb hq,hz,zero_div,zero_mul]
  rw [swing_axis_constant he]
  obtain ⟨w,z⟩ := q
  change z = 0 at hz
  subst z
  rw [show (w,0) = lift 0 w from rfl,native_zero]

/-- If the swing meets the table before landing, the original
point was already on the base edge. -/
theorem native_swing_not_land (hh : 0 < h) (ht : t < 1) (hb : Supports B x b)
    (hq : q ∈ wall B A h x)
    (hz : (swing h (score B A x) x t b (nativeMap B A h x q)).2 = 0) :
    q.2 = 0 := by
  have he := swing_table_contact hh ht hz
  rw [native_relative_projection hh hb hq] at he
  have h0 := (mul_eq_zero.mp he).resolve_right (H_pos hh _).ne'
  exact (div_eq_zero_iff.mp h0).resolve_right hh.ne'

theorem native_swing_original_contact (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hb : Supports B x b) (ha : Supports A x a) (hq : q ∈ wall B A h x)
    (hz : swing h (score B A x) x t b (nativeMap B A h x q) ∈ hull B A h) :
    q.2 = 0 := by
  have he := swing_hull_contact hh ht hb ha (by rw [score_eq hb ha,difference,proj_sub]) hz
  rw [native_relative_projection hh hb hq] at he
  have h0 := (mul_eq_zero.mp he).resolve_right (H_pos hh _).ne'
  exact (div_eq_zero_iff.mp h0).resolve_right hh.ne'

theorem native_swing_over_base (hh : 0 < h) (hb : Supports B x b) (hq : q ∈ wall B A h x)
    (hp : nativeMap B A h x q ∈ B) : q.2 = 0 := by
  have hm := mem_image_of_mem (nativeMap B A h x) hq
  rw [native_image B A hh] at hm
  have hs := Native.base_contact hh hm hp
  have he : proj x (nativeMap B A h x q-b) = 0 := by
    rw [proj_sub,(hs.2 _ hb.1).antisymm (hb.2 _ hs.1),sub_self]
  rw [native_relative_projection hh hb hq] at he
  have h0 := (mul_eq_zero.mp he).resolve_right (H_pos hh _).ne'
  exact (div_eq_zero_iff.mp h0).resolve_right hh.ne'

end Prismatoid.Bloom

end

/-! ## PrismatoidBloomStar -/

/-!
A complete motion when each lateral patch is a single native
face and there is no polygonal lid. This is the arrangement of
the base and side triangles of a pyramid.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals ArcTest Native

variable {n : ℕ} {B A : Set Point} {h : ℝ}

/-- A separate unit interpolation interval for each face. -/
def clock (i : Fin n) (t : ℝ) := min 1 (max 0 ((n : ℝ)*t-(i.val : ℝ)))

theorem clock_range (i : Fin n) (t : ℝ) : clock i t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clock_continuous (i : Fin n) : Continuous (clock i) := by
  unfold clock
  fun_prop

theorem clock_initial (i : Fin n) : clock i 0 = 0 := by
  have hi : 0 ≤ (i.val : ℝ) := by positivity
  simp [clock,hi,zero_le_one]

theorem clock_final (i : Fin n) : clock i 1 = 1 := by
  have e : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  unfold clock
  apply min_eq_left
  exact le_max_of_le_right (by linarith)

theorem clock_monotone (i : Fin n) : Monotone (clock i) := by
  intro s t ht
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right
    (mul_le_mul_of_nonneg_left ht (by positivity)) _))

theorem clock_open {i : Fin n} {t : ℝ} (ht : clock i t ∈ Ioo (0 : ℝ) 1) :
    (i.val : ℝ) < (n : ℝ)*t ∧ (n : ℝ)*t < (i.val : ℝ)+1 := by
  have he : clock i t = (n : ℝ)*t-(i.val : ℝ) := by
    unfold clock at ht ⊢
    rcases le_or_gt 1 (max 0 ((n : ℝ)*t-(i.val : ℝ))) with e | e
    · rw [min_eq_left e] at ht
      exact ((lt_irrefl _ ht.2).elim)
    · rw [min_eq_right e.le] at ht ⊢
      apply max_eq_right
      rcases le_or_gt 0 ((n : ℝ)*t-(i.val : ℝ)) with e | e
      · exact e
      · exact ((not_lt_of_ge (max_eq_left e.le).le) ht.1).elim
  rw [he] at ht
  constructor <;> linarith [ht.1,ht.2]

theorem clock_one_at_a_time {i j : Fin n} {t : ℝ} (hne : i ≠ j)
    (hi : clock i t ∈ Ioo (0 : ℝ) 1) (hj : clock j t ∈ Ioo (0 : ℝ) 1) : False := by
  obtain ⟨hi₁,hi₂⟩ := clock_open hi
  obtain ⟨hj₁,hj₂⟩ := clock_open hj
  have hn : i.val ≠ j.val := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hn with hn | hn
  · have e : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast hn
    exact hj₁.not_ge (hi₂.le.trans e)
  · have e : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast hn
    exact hi₁.not_ge (hj₂.le.trans e)

variable (B A h)

def starFaces (x : Fin n → ℝ) : Option (Fin n) → Set Space
  | none => layer B 0
  | some i => wall B A h (x i)

def starDevelopment (x : Fin n → ℝ) : Option (Fin n) → Space → Space
  | none => id
  | some i => lift 0 ∘ nativeMap B A h (x i)

def starPlacement (x : Fin n → ℝ) (b : Fin n → Point) (t : ℝ) :
    Option (Fin n) → Space → Space
  | none => id
  | some i => swing h (score B A (x i)) (x i) (clock i t) (b i) ∘ nativeMap B A h (x i)

variable {B A h} {x : Fin n → ℝ} {b a : Fin n → Point}

def starAdmissible (P : Option (Fin n) → Set Space) (F : Option (Fin n) → Space → Space) : Prop :=
  (∀ i, ∀ p ∈ P i, ∀ q ∈ P i, square (F i p - F i q) = square (p-q)) ∧
  (∀ i : Fin n, ∀ p ∈ P none ∩ P (some i), F none p = F (some i) p)

theorem hull_on_base (hh : 0 < h) {p : Space} (hp : p ∈ hull B A h) (hz : p.2 = 0) :
    p.1 ∈ B := by
  obtain ⟨b',hb',a',ha',u,v,hu,hv,hev,rfl⟩ := mem_hull.mp hp
  have e := height_coord (u := u) (v := v) b' a' hh
  rw [hz,zero_div] at e
  simp [← e,show u = 1 by linarith,lift,hb']

theorem star_wall_rigid (hh : 0 < h) (t : ℝ) (i : Fin n)
    {p q : Space} (hp : p ∈ wall B A h (x i)) (hq : q ∈ wall B A h (x i)) :
    square (starPlacement B A h x b t (some i) p - starPlacement B A h x b t (some i) q)
      = square (p-q) := by
  simp only [starPlacement,Function.comp_apply]
  rw [swing_rigid hh (clock_range i t)]
  exact native_rigid _ _ hh _ p hp q hq

theorem star_wall_zero (hh : 0 < h) (i : Fin n) (hb : Supports B (x i) (b i))
    {p : Space} (hp : p ∈ wall B A h (x i)) {t : ℝ} (ht : clock i t = 0) :
    starPlacement B A h x b t (some i) p = p := by
  simp only [starPlacement,Function.comp_apply,ht,swing_zero]
  exact native_inverse hh hb hp

theorem star_wall_one (i : Fin n) (p : Space) {t : ℝ} (ht : clock i t = 1) :
    starPlacement B A h x b t (some i) p = lift 0 (nativeMap B A h (x i) p) := by
  simp only [starPlacement,Function.comp_apply,ht,swing_one]

theorem star_wall_fixed (hh : 0 < h) (i : Fin n) (hb : Supports B (x i) (b i))
    {p : Space} (hp : p ∈ wall B A h (x i)) (hz : p.2 = 0) (t : ℝ) :
    starPlacement B A h x b t (some i) p = p :=
  native_swing_fixed hh hb hp hz _

theorem star_meets_base (hh : 0 < h) (i : Fin n) (hb : Supports B (x i) (b i))
    {p : Space} (hp : p ∈ wall B A h (x i)) {t : ℝ}
    (he : starPlacement B A h x b t (some i) p ∈ layer B 0) : p.2 = 0 := by
  rcases (clock_range i t).2.eq_or_lt with e | e
  · rw [star_wall_one i p e] at he
    exact native_swing_over_base hh hb hp (layer_mem.mp he).1
  · exact native_swing_not_land hh e hb hp (layer_mem.mp he).2

theorem star_meets_original (hh : 0 < h) (i : Fin n) (hb : Supports B (x i) (b i))
    (ha : Supports A (x i) (a i)) {p : Space} (hp : p ∈ wall B A h (x i)) {t : ℝ}
    (ht : 0 < clock i t)
    (he : starPlacement B A h x b t (some i) p ∈ hull B A h) : p.2 = 0 := by
  rcases (clock_range i t).2.eq_or_lt with e | e
  · rw [star_wall_one i p e] at he
    exact native_swing_over_base hh hb hp (hull_on_base hh he rfl)
  · exact native_swing_original_contact hh ⟨ht,e⟩ hb ha hp he

theorem star_landed_contact (hh : 0 < h) {i j : Fin n} {t : ℝ} {p q : Space}
    (hb : ∀ i, Supports B (x i) (b i)) (hd : normal (x i) ≠ normal (x j))
    (hp : p ∈ wall B A h (x i)) (hq : q ∈ wall B A h (x j))
    (hj : clock j t = 1)
    (he : starPlacement B A h x b t (some i) p = starPlacement B A h x b t (some j) q) :
    p.2 = 0 ∧ q.2 = 0 := by
  rw [star_wall_one j q hj] at he
  have hz : (starPlacement B A h x b t (some i) p).2 = 0 := congrArg Prod.snd he
  rcases (clock_range i t).2.eq_or_lt with e | e
  · have ei := star_wall_one (B := B) (A := A) (h := h) (x := x) (b := b) i p e
    have ef := congrArg Prod.fst (ei.symm.trans he)
    have hi' := mem_image_of_mem (nativeMap B A h (x i)) hp
    have hj' := mem_image_of_mem (nativeMap B A h (x j)) hq
    rw [native_image B A hh] at hi' hj'
    change nativeMap B A h (x i) p = nativeMap B A h (x j) q at ef
    rw [← ef] at hj'
    have hbase := (Native.separate hh hi' hj' hd).1.1
    exact ⟨native_swing_over_base hh (hb i) hp hbase,
      native_swing_over_base hh (hb j) hq (ef ▸ hbase)⟩
  · have hp' := native_swing_not_land hh e (hb i) hp hz
    rw [star_wall_fixed hh i (hb i) hp hp' t] at he
    have hbase := (wall_base hh hp hp').1
    have ef : p.1 = nativeMap B A h (x j) q := congrArg Prod.fst he
    exact ⟨hp',native_swing_over_base hh (hb j) hq (ef ▸ hbase)⟩

theorem star_wall_contacts (hh : 0 < h) (hb : ∀ i, Supports B (x i) (b i))
    (ha : ∀ i, Supports A (x i) (a i)) (hd : Function.Injective (normal ∘ x))
    {i j : Fin n} {p q : Space} (hp : p ∈ wall B A h (x i)) (hq : q ∈ wall B A h (x j))
    {s t : ℝ} (hst : s ≤ t)
    (he : starPlacement B A h x b t (some i) p = starPlacement B A h x b t (some j) q) :
    starPlacement B A h x b s (some i) p = starPlacement B A h x b s (some j) q := by
  by_cases eq : i = j
  · subst j
    have hr := star_wall_rigid hh (b := b) t i hp hq
    rw [he,sub_self,show square 0 = 0 by simp [square,FanMotion.sq]] at hr
    rw [sub_eq_zero.mp (square_zero.mp hr.symm)]
  have finish (hp' : p.2 = 0) (hq' : q.2 = 0) :
      starPlacement B A h x b s (some i) p = starPlacement B A h x b s (some j) q := by
    rw [star_wall_fixed hh i (hb i) hp hp' s,star_wall_fixed hh j (hb j) hq hq' s]
    simpa only [star_wall_fixed hh i (hb i) hp hp' t,star_wall_fixed hh j (hb j) hq hq' t] using he
  rcases (clock_range i t).1.eq_or_lt with ei | hi
  · rcases (clock_range j t).1.eq_or_lt with ej | hj
    · have esi := le_antisymm ((clock_monotone i hst).trans_eq ei.symm) (clock_range i s).1
      have esj := le_antisymm ((clock_monotone j hst).trans_eq ej.symm) (clock_range j s).1
      rw [star_wall_zero hh i (hb i) hp esi,star_wall_zero hh j (hb j) hq esj]
      simpa only [star_wall_zero hh i (hb i) hp ei.symm,star_wall_zero hh j (hb j) hq ej.symm] using he
    · have he' := he
      rw [star_wall_zero hh i (hb i) hp ei.symm] at he'
      have hz := star_meets_original hh j (hb j) (ha j) hq hj (he' ▸ in_hull hp)
      rw [star_wall_fixed hh j (hb j) hq hz t] at he'
      exact finish (he'.symm ▸ hz) hz
  · rcases (clock_range j t).1.eq_or_lt with ej | hj
    · have he' := he
      rw [star_wall_zero hh j (hb j) hq ej.symm] at he'
      have hz := star_meets_original hh i (hb i) (ha i) hp hi (he'.symm ▸ in_hull hq)
      rw [star_wall_fixed hh i (hb i) hp hz t] at he'
      exact finish hz (he' ▸ hz)
    · rcases (clock_range j t).2.eq_or_lt with ej | hj'
      · obtain ⟨hP,hQ⟩ := star_landed_contact hh hb (fun e => eq (hd e)) hp hq ej he
        exact finish hP hQ
      · rcases (clock_range i t).2.eq_or_lt with ei | hi'
        · obtain ⟨hQ,hP⟩ := star_landed_contact hh hb (fun e => eq (hd e.symm)) hq hp ei he.symm
          exact finish hP hQ
        · exact (clock_one_at_a_time eq ⟨hi,hi'⟩ ⟨hj,hj'⟩).elim

/-- Open the native side faces one at a time while the entire
base stays fixed. Coincidences at a positive rotation can occur
only in the fixed base edge of a moving face. -/
def star_motion (hh : 0 < h) (hb : ∀ i, Supports B (x i) (b i))
    (ha : ∀ i, Supports A (x i) (a i)) (hd : Function.Injective (normal ∘ x)) :
    MotionBetween (starFaces B A h x) (starAdmissible (starFaces B A h x))
      (fun _ => id) (starDevelopment B A h x) where
  position := starPlacement B A h x b
  continuous i := by
    cases i with
    | none => exact continuous_snd.continuousOn
    | some j =>
      apply Continuous.continuousOn
      have c : Continuous (nativeMap B A h (x j)) := by unfold nativeMap frame; fun_prop
      exact (swing_continuous (g := score B A (x j)) (x := x j) (b := b j) hh).comp
        (((clock_continuous j).comp continuous_fst).prodMk (c.comp continuous_snd))
  allowed t _ := by
    constructor
    · rintro (_ | j) p hp q hq
      · rfl
      · exact star_wall_rigid hh t j hp hq
    · intro j p hp
      exact (star_wall_fixed hh j (hb j) hp.2 (layer_mem.mp hp.1).2 t).symm
  start i p hp := by
    cases i with
    | none => rfl
    | some j => exact star_wall_zero hh j (hb j) hp (clock_initial j)
  finish i p _ := by
    cases i with
    | none => rfl
    | some j => exact star_wall_one j p (clock_final j)
  contacts := by
    intro s hs t ht hst
    rintro (_ | i) (_ | j) p hp q hq he
    · exact he
    · change p = starPlacement B A h x b t (some j) q at he
      have h0 := star_meets_base hh j (hb j) hq (he ▸ hp)
      change p = starPlacement B A h x b s (some j) q
      rw [star_wall_fixed hh j (hb j) hq h0 s]
      simpa only [star_wall_fixed hh j (hb j) hq h0 t] using he
    · change starPlacement B A h x b t (some i) p = q at he
      have h0 := star_meets_base hh i (hb i) hp (he.symm ▸ hq)
      change starPlacement B A h x b s (some i) p = q
      rw [star_wall_fixed hh i (hb i) hp h0 s]
      simpa only [star_wall_fixed hh i (hb i) hp h0 t] using he
    · exact star_wall_contacts hh hb ha hd hp hq hst he

end Prismatoid.Bloom

end

/-! ## PrismatoidGraphRank -/

/-!
Dimension in terms of affine spans, including images of the planar pieces.
-/

noncomputable section

namespace Prismatoid.Geometry

open Set Spec

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set Spec.Space}

theorem dimension_image (f : E →ᵃ[ℝ] Spec.Space) (hf : Function.Injective f) (U : Set E) :
    affineDimension (f '' U) = Module.finrank ℝ (vectorSpan ℝ U) := by
  rw [affineDimension,direction_affineSpan,← f.map_vectorSpan]
  exact (Submodule.equivMapOfInjective _ (f.linear_injective_iff.mpr hf) _).symm.finrank_eq

theorem dimension_motion (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (S : Set Spec.Space) :
    affineDimension (g '' S) = affineDimension S := by
  exact (dimension_image g.toAffineEquiv.toAffineMap g.injective S).trans
    (by rw [affineDimension,direction_affineSpan])

theorem dimension_sub (h : S ⊆ T) : affineDimension S ≤ affineDimension T := by
  rw [affineDimension,affineDimension,direction_affineSpan,direction_affineSpan]
  exact Submodule.finrank_mono (vectorSpan_mono ℝ h)

theorem dimension_segment {x y : Spec.Space} (hn : x ≠ y) :
    affineDimension (segment ℝ x y) = 1 := by
  rw [affineDimension,← convexHull_pair,affineSpan_convexHull,direction_affineSpan,
    vectorSpan_pair,vsub_eq_sub,finrank_span_singleton (sub_ne_zero.mpr hn)]

theorem dimension_small (h : S.Subsingleton) : affineDimension S = 0 := by
  rw [affineDimension,direction_affineSpan,vectorSpan_of_subsingleton _ h]
  exact finrank_bot ℝ _

theorem not_thin (hd : affineDimension S = 2) :
    ¬∃ p q : Spec.Space, S ⊆ segment ℝ p q := by
  rintro ⟨x,y,h⟩
  have hl := dimension_sub h
  rw [hd] at hl
  by_cases he : x = y
  · rw [he,segment_same,dimension_small (subsingleton_singleton)] at hl
    exact (by decide : ¬2 ≤ (0 : ℕ)) hl
  · rw [dimension_segment he] at hl
    exact (by decide : ¬2 ≤ (1 : ℕ)) hl

theorem full_rank {U : Set E} (hi : (interior U).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ U) = Module.finrank ℝ E := by
  have ht : affineSpan ℝ U = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (hi.mono (interior_mono (subset_convexHull ℝ U)))
  rw [← direction_affineSpan,ht,AffineSubspace.direction_top]
  exact finrank_top _ _

theorem dimension_plane {P : Set Spec.Plane} (hi : (interior P).Nonempty)
    (g : Spec.Plane →ᵃⁱ[ℝ] Spec.Space) : affineDimension (g '' P) = 2 :=
  (dimension_image g.toAffineMap g.injective P).trans
    ((full_rank hi).trans finrank_euclideanSpace_fin)

theorem dimension_body {K : Set Spec.Space} (hi : (interior K).Nonempty) :
    affineDimension K = 3 := by
  rw [affineDimension,direction_affineSpan,full_rank hi,finrank_euclideanSpace_fin]

theorem rank_plane {U : Set Spec.Plane} (hc : Convex ℝ U)
    (hd : Module.finrank ℝ (vectorSpan ℝ U) = 2) : (interior U).Nonempty := by
  rw [hc.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial]
  exact Submodule.eq_top_of_finrank_eq (hd.trans finrank_euclideanSpace_fin.symm)

end Prismatoid.Geometry

end

/-! ## PrismatoidSupporting -/

/-!
Relate whole supporting sections with a normal vector to exposed
facets. Rigid motions take all exposed faces to exposed faces.
-/

noncomputable section

namespace Prismatoid.Geometry

open Set Spec

variable {K S : Set Spec.Space}

theorem undo (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (S : Set Spec.Space) : g.symm '' (g '' S) = S := by
  rw [image_image]
  simp

theorem shift (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (S : Set Spec.Space) (p : Spec.Space) :
    g p ∈ g '' S ↔ p ∈ S :=
  Set.ext_iff.mp (preimage_image_eq S g.injective) p

theorem shift_segment (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (p q : Spec.Space) :
    g '' segment ℝ p q = segment ℝ (g p) (g q) :=
  image_segment ℝ g.toAffineEquiv.toAffineMap p q

theorem shift_exposed (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (he : IsExposed ℝ K S) :
    IsExposed ℝ (g '' K) (g '' S) := by
  intro hs
  obtain ⟨f,hf⟩ := he (image_nonempty.mp hs)
  let l := g.symm.toAffineEquiv.toAffineMap
  let u := f.comp l.linear.toContinuousLinearMap
  have hu (p : Spec.Space) : u (g p) = f p - f (g.symm 0) := by
    have e : l.linear (g p) = p - g.symm 0 := by
      have h := l.linear_apply_vsub (g p) 0
      rw [vsub_eq_sub,sub_zero,vsub_eq_sub] at h
      change l.linear (g p) = g.symm (g p) - g.symm 0 at h
      rwa [g.symm_apply_apply] at h
    change f (l.linear (g p)) = _
    rw [e,map_sub]
  refine ⟨u,?_⟩
  ext p
  obtain ⟨p,rfl⟩ := g.surjective p
  rw [shift,hf,mem_ofPred_eq,mem_ofPred_eq,shift]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [hu,hu,sub_le_sub_iff_right]
    exact h q hq
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun q hq => ?_⟩
    have e := h _ (mem_image_of_mem g hq)
    rwa [hu,hu,sub_le_sub_iff_right] at e

theorem shift_facet (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (hf : Facet K S) :
    Facet (g '' K) (g '' S) := by
  refine ⟨shift_exposed g hf.1,mt (image_eq_image g.injective).mp hf.2.1,?_⟩
  rintro ⟨p,q,h⟩
  have e := image_mono (f := g.symm) h
  rw [undo,shift_segment] at e
  exact hf.2.2 ⟨_,_,e⟩

theorem shift_facet_iff (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    Facet (g '' K) (g '' S) ↔ Facet K S := by
  refine ⟨fun h => ?_,shift_facet g⟩
  have h' := shift_facet g.symm h
  rwa [undo,undo] at h'

theorem of_support (h : SupportingFace K S) (hi : (interior K).Nonempty) :
    Facet K S := by
  obtain ⟨hd,v,c,_,hl,rfl⟩ := h
  refine ⟨?_,fun e => ?_,not_thin hd⟩
  · rintro ⟨p,hp,hc⟩
    refine ⟨innerSL ℝ v,?_⟩
    ext x
    change (x ∈ K ∧ inner ℝ v x = c) ↔ x ∈ K ∧ ∀ y ∈ K, inner ℝ v y ≤ inner ℝ v x
    exact ⟨fun h => ⟨h.1,fun y hy => (hl _ hy).trans_eq h.2.symm⟩,
      fun h => ⟨h.1,le_antisymm (hl _ h.1) (hc.symm.trans_le (h.2 _ hp))⟩⟩
  · rw [e,dimension_body hi] at hd
    contradiction

theorem to_support (h : Facet K S) (hd : affineDimension S = 2) :
    SupportingFace K S := by
  have hs : S.Nonempty := by
    by_contra he
    exact h.2.2 ⟨0,0,fun p hp => (he ⟨p,hp⟩).elim⟩
  obtain ⟨u,hu⟩ := h.1 hs
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ Spec.Space).surjective u
  have eq (x : Spec.Space) : x ∈ S ↔ x ∈ K ∧ ∀ y ∈ K, inner ℝ v y ≤ inner ℝ v x := by
    rw [hu]
    rfl
  obtain ⟨p,hp⟩ := hs
  obtain ⟨hp,hl⟩ := (eq _).mp hp
  refine ⟨hd,v,inner ℝ v p,?_,hl,?_⟩
  · rintro rfl
    exact h.2.1 (Set.ext fun x => by simp [eq])
  · ext x
    rw [eq,mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1,le_antisymm (hl _ h.1) (h.2 _ hp)⟩,
      fun h => ⟨h.1,fun y hy => (hl _ hy).trans_eq h.2.symm⟩⟩

end Prismatoid.Geometry

end

/-! ## PrismatoidSpatialFan -/

/-!
Transport the original three-dimensional walls into the travel
frame of the fan and back. This includes the two end vertices of
the original top edge, with their order in that frame.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Assembly

variable {c : Chart} {w : Plan c} (u : Wing w) {h x : ℝ} {a b : Point} {p : Space}

def over (p : Space) : Space := (u.atPoint p.1,p.2)

theorem over_lift (z : ℝ) (a : Point) : u.over (Solid.lift z a) = Solid.lift z (u.atPoint a) := rfl

theorem over_twice (p : Space) : u.over (u.over p) = p := by simp [over,point_twice]

theorem at_aff : Aff u.atPoint := by
  intro a b y z he
  unfold atPoint
  cases u.revSide
  · rfl
  · exact Reversal.affine _ _ _ he

theorem at_sq (a b : Point) :
    FanMotion.sq (u.atPoint a-u.atPoint b) = FanMotion.sq (a-b) := by
  unfold atPoint
  cases u.revSide
  · rfl
  · exact mirror_sq _ _ _

theorem over_aff : Aff u.over := by
  intro a b y z he
  exact Prod.ext (u.at_aff a.1 b.1 y z he) rfl

theorem over_sq (p q : Space) : square (u.over p - u.over q) = square (p-q) := by
  simp only [square,over,Prod.fst_sub,Prod.snd_sub,u.at_sq]

theorem over_support (A : Set Point) :
    Supports (u.atPoint '' A) x a ↔ Supports A (u.angle x) (u.atPoint a) := by
  unfold atPoint angle
  cases u.revSide
  · change Supports (id '' A) x a ↔ Supports A x a
    rw [image_id]
  · simpa only [back_back,twice,ite_true,Chart.swap] using
      (Reversal.supports (k := c.k) (A := A) (x := back x) (a := mirror c.k a))

theorem over_wall (h x : ℝ) :
    u.over '' wall c.B c.A h (u.angle x) = wall u.chart.B u.chart.A h x := by
  rw [u.chart_B,u.chart_A]
  ext p
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨b,a,hb,ha,hs⟩ := mem_wall.mp hp
    refine mem_wall.mpr ⟨u.atPoint b,u.atPoint a,?_,?_,?_⟩
    · rwa [u.over_support,point_twice]
    · rwa [u.over_support,point_twice]
    · rw [← over_lift,← over_lift,← u.over_aff.segment]
      exact mem_image_of_mem _ hs
  · intro hp
    obtain ⟨b,a,hb,ha,hs⟩ := mem_wall.mp hp
    refine ⟨u.over p,mem_wall.mpr ⟨u.atPoint b,u.atPoint a,(u.over_support _).mp hb,
      (u.over_support _).mp ha,?_⟩,u.over_twice p⟩
    rw [← over_lift,← over_lift,← u.over_aff.segment]
    exact mem_image_of_mem _ hs

theorem local_wall : p ∈ wall c.B c.A h (u.angle x) ↔ u.over p ∈ wall u.chart.B u.chart.A h x := by
  rw [← u.over_wall]
  constructor
  · exact mem_image_of_mem _
  · rintro ⟨q,hq,he⟩
    simpa only [over_twice] using (show u.over (u.over p) ∈ wall c.B c.A h (u.angle x) by
      rw [← he,over_twice]; exact hq)

theorem over_top (hb : Supports u.chart.B x b) (ha : Supports u.chart.A x a) (h : ℝ) :
    u.atPoint (top u.chart.B u.chart.A h x a) =
      top c.B c.A h (u.angle x) (u.atPoint a) := by
  rw [u.chart_B] at hb ⊢
  rw [u.chart_A] at ha ⊢
  unfold angle atPoint at *
  cases e : u.revSide
  · rw [e] at *
    change top (id '' c.B) (id '' c.A) h x a = top c.B c.A h x a
    rw [image_id,image_id]
  · rw [e] at hb ha
    change Supports (mirror c.k '' c.B) x b at hb
    change Supports (mirror c.k '' c.A) x a at ha
    simpa only [Reversal.image_twice,ite_true,Chart.swap] using (Reversal.top_eq c.k h hb ha).symm

def fanMap (h x : ℝ) :=
  twist u.fan.b x (u.fan.γ h x) ∘ nativeMap u.chart.B u.chart.A h x

def worldMap (h x : ℝ) := u.atPoint ∘ u.fanMap h x ∘ u.over

theorem fan_aff (h x : ℝ) : Aff (u.fanMap h x) :=
  (twist_aff _ _ _).comp (native_aff _ _ _ _)

theorem world_aff (h x : ℝ) : Aff (u.worldMap h x) :=
  u.at_aff.comp ((u.fan_aff h x).comp u.over_aff)

theorem world_rigid (hh : 0 < h) (x : ℝ) :
    Rigid (u.worldMap h x) (wall c.B c.A h (u.angle x)) := by
  intro p hp q hq
  simp only [worldMap,fanMap,Function.comp_apply,at_sq,twist_sq]
  rw [native_rigid _ _ hh x _ (u.local_wall.mp hp) _ (u.local_wall.mp hq),over_sq]

theorem fan_pivot (h x : ℝ) : u.fanMap h x (Solid.lift 0 u.fan.b) = u.fan.b := by
  rw [fanMap,Function.comp_apply,native_zero,twist_center]

theorem world_pivot (h x : ℝ) : u.worldMap h x (Solid.lift 0 u.o.b) = u.o.b := by
  change u.atPoint (u.fanMap h x (Solid.lift 0 u.fan.b)) = _
  rw [u.fan_pivot]
  exact u.point_twice _

def startVertex (x : ℝ) := before u.fan.s u.fan.ℓ x
def endVertex (x : ℝ) := afterVertex u.fan.s u.fan.ℓ x

theorem pivot_only (hx : u.fan.takes x) (b : Point) : Supports u.chart.B x b ↔ b = u.fan.b :=
  u.pivot.inside _ (u.travel_at hx) _

theorem segment_top (hx : u.fan.takes x) :
    exposed u.chart.A x = segment ℝ (u.startVertex x) (u.endVertex x) :=
  Set.ext fun _ => u.fan.cap.face (Reversal.full u.fan.cap hx.1)

theorem fan_high (hh : 0 < h) (hx : u.fan.takes x) (ha : Supports u.chart.A x a) :
    u.fanMap h x (Solid.lift h a) = u.fan.b + place h u.fan.upper u.fan.L x (a-u.fan.b) := by
  rw [fanMap,Function.comp_apply,native_high _ _ hh,Fan.γ,ite_eq_right (not_le.mpr hx.2.1)]
  exact turn_top ((u.pivot_only hx _).mpr rfl) ha hh _ _

theorem fan_start (hh : 0 < h) (hx : u.fan.takes x) :
    u.fanMap h x (Solid.lift h (u.startVertex x)) = u.fan.edgePoint h x := by
  have ha : u.startVertex x ∈ exposed u.chart.A x := by
    rw [u.segment_top hx]
    exact left_mem_segment _ _ _
  rw [u.fan_high hh hx ha]
  change u.fan.b + u.fan.first h x = _
  rw [← u.fan.sum_first hh hx.2.1 (u.fan.within hx),add_sub_cancel]

theorem fan_end (hh : 0 < h) (hx : u.fan.takes x) :
    u.fanMap h x (Solid.lift h (u.endVertex x)) =
      u.fan.edgePoint h x + frame (u.fan.γ h x) 0 (u.fan.ℓ x) := by
  have ha : u.endVertex x ∈ exposed u.chart.A x := by
    rw [u.segment_top hx]
    exact right_mem_segment _ _ _
  rw [u.fan_high hh hx ha]
  change u.fan.b + u.fan.last h x = _
  rw [← u.fan.sum_last hh hx,add_sub_cancel]

theorem world_start (hh : 0 < h) (hx : u.fan.takes x) :
    u.worldMap h x (Solid.lift h (u.atPoint (u.startVertex x))) = u.leftEnd h x := by
  simp only [worldMap,Function.comp_apply,over_lift,point_twice,u.fan_start hh hx,leftEnd]

theorem world_end (hh : 0 < h) (hx : u.fan.takes x) :
    u.worldMap h x (Solid.lift h (u.atPoint (u.endVertex x))) = u.rightEnd h x := by
  simp only [worldMap,Function.comp_apply,over_lift,point_twice,u.fan_end hh hx,rightEnd]

theorem fan_image (hh : 0 < h) (hx : u.fan.takes x) :
    u.fanMap h x '' wall u.chart.B u.chart.A h x = u.fan.triangleAt h x := by
  have hb : exposed u.chart.B x = {u.fan.b} := Set.ext (u.pivot_only hx)
  rw [wall,hull,(u.fan_aff h x).join,hb,u.segment_top hx,layer,layer,image_singleton,
    (lift_aff _).segment,image_singleton,(u.fan_aff h x).segment,u.fan_pivot,
    u.fan_start hh hx,u.fan_end hh hx,convexJoin_singleton_segment]
  exact (tri_cycle).symm

theorem world_image (hh : 0 < h) (hx : u.fan.takes x) :
    u.worldMap h x '' wall c.B c.A h (u.angle x) = u.panel h x := by
  rw [worldMap,image_comp,image_comp,u.over_wall,u.fan_image hh hx]
  rfl

end Prismatoid.Wing

end

/-! ## PrismatoidPose -/

/-!
Give each label a single physical source face and a single affine
motion. For every valid label this motion is an isometry of that
face onto the planar tile in the nonintersection proof.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

namespace Chart

variable (c : Chart) {x : ℝ}

def angleOf (n : Point) := Classical.epsilon (fun x => x ∈ c.t ∧ normal x = n)

theorem angle_of (hx : x ∈ c.t) :
    c.angleOf (normal x) ∈ c.t ∧ normal (c.angleOf (normal x)) = normal x :=
  Classical.epsilon_spec (p := fun y => y ∈ c.t ∧ normal y = normal x) ⟨x,hx,rfl⟩

def source (h : ℝ) (i : FaceId) : Set Space :=
  match i with
  | .base => layer c.B 0
  | .lid => layer c.A h
  | .bottom n => wall c.B c.A h (c.angleOf n)
  | .upper x => wall c.B c.A h x

theorem source_bottom (h : ℝ) (hx : x ∈ c.t) :
    c.source h (.bottom (normal x)) = wall c.B c.A h x := by
  obtain ⟨hy,he⟩ := c.angle_of hx
  rw [source]
  rcases Plan.bottom_labels hy hx he with e | ⟨e,e'⟩ | ⟨e,e'⟩
  · rw [e]
  · rw [e,e',wall_end]
  · rw [e,e',wall_end]

end Chart

namespace Plan

variable {c : Chart} (w : Plan c) {x y h : ℝ} {i j : FaceId} {S T : Patch}

def placeMap (h : ℝ) (i : FaceId) : Space → Point := by
  classical
  exact match i with
  | .base => Prod.fst
  | .lid => reflect (w.σ h) (c.v h) ∘ Prod.fst
  | .bottom n => nativeMap c.B c.A h (c.angleOf n)
  | .upper x =>
    if hx : ∃ u : Wing w, u.fan.takes (u.angle x) then
      hx.choose.worldMap h (hx.choose.angle x)
    else Prod.fst

theorem place_bottom (h : ℝ) (hx : x ∈ c.t) :
    w.placeMap h (.bottom (normal x)) = nativeMap c.B c.A h x := by
  obtain ⟨hy,he⟩ := c.angle_of hx
  rw [placeMap]
  rcases bottom_labels hy hx he with e | ⟨e,e'⟩ | ⟨e,e'⟩
  · rw [e]
  · rw [e,e',native_end]
  · rw [e,e',native_end]

theorem place_upper (h : ℝ) (u : Wing w) (hx : u.fan.takes x) :
    w.placeMap h (.upper (u.angle x)) = u.worldMap h x := by
  have h' : u.fan.takes (u.angle (u.angle x)) := by rwa [Wing.angle_twice]
  have ex : ∃ v : Wing w, v.fan.takes (v.angle (u.angle x)) := ⟨u,h'⟩
  obtain ⟨hm,hn⟩ := u.upper_triangle hx
  have eu : ex.choose = u := (Wing.covered w hm hn).unique ex.choose_spec h'
  rw [placeMap,dite_eq_left ex,eu,Wing.angle_twice]

theorem place_base (h : ℝ) : w.placeMap h .base = Prod.fst := rfl

theorem place_lid (h : ℝ) :
    w.placeMap h .lid = reflect (w.σ h) (c.v h) ∘ Prod.fst := rfl

theorem Tile.develop {w : Plan c} (ht : w.Tile i S) (hh : 0 < h) :
    Aff (w.placeMap h i) ∧ Rigid (w.placeMap h i) (c.source h i) ∧
    w.placeMap h i '' c.source h i = S h := by
  cases ht with
  | base => exact ⟨fst_aff,fst_rigid _ _,fst_image _ _⟩
  | lid =>
    refine ⟨lid_aff _ _,lid_rigid _ _ _ _,?_⟩
    rw [w.place_lid,Chart.source,image_comp,fst_image]
    exact (Reflection.lid_image _ _ _ _).symm
  | side i S ht =>
    cases ht with
    | home x hx =>
      rw [w.place_bottom h hx,c.source_bottom h hx]
      exact ⟨native_aff _ _ _ _,native_rigid _ _ hh _,native_image _ _ hh _⟩
    | fan u x hx =>
      rw [w.place_upper h u hx]
      exact ⟨u.world_aff _ _,u.world_rigid hh _,u.world_image hh hx⟩

theorem develops (hh : 0 < h) (hi : c.valid i) :
    Aff (w.placeMap h i) ∧ Rigid (w.placeMap h i) (c.source h i) ∧
    ∃ S, w.Tile i S ∧ w.placeMap h i '' c.source h i = S h := by
  obtain ⟨S,ht,_⟩ := (w.coverage i).mp hi
  obtain ⟨ha,hr,he⟩ := ht.develop hh
  exact ⟨ha,hr,S,ht,he⟩

theorem contact (hh : 0 < h) (hi : c.valid i) (hj : c.valid j)
    {p q : Space} (hp : p ∈ c.source h i) (hq : q ∈ c.source h j)
    (he : w.placeMap h i p = w.placeMap h j q) :
    w.Joined h (w.placeMap h i p) i j := by
  obtain ⟨_,_,S,hs,hs'⟩ := w.develops hh hi
  obtain ⟨_,_,T,ht,ht'⟩ := w.develops hh hj
  apply hs.meet ht hh
  · rw [← hs']
    exact mem_image_of_mem _ hp
  · rw [← ht',he]
    exact mem_image_of_mem _ hq

end Plan

end Prismatoid

end

/-! ## PrismatoidJunction -/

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

end

/-! ## PrismatoidSpatialRib -/

/-!
The retained 3D ribs in a fan. The argument uses the endpoints of
the original edges, including for a fan at the end of a trapezoid.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Assembly

variable {c : Chart} {w : Plan c} (u : Wing w) {h x y : ℝ}

theorem at_left : u.angle u.fan.L = u.anchor := u.angle_twice _

theorem common_wall (hh : 0 < h) (hy : u.fan.takes y)
    (hl : u.fan.L ≤ x) (ho : x < y) (hg : ∀ i ∈ u.fan.s, i < y → i ≤ x) :
    wall c.B c.A h (u.angle y) ∩ wall c.B c.A h (u.angle x) =
      segment ℝ (Solid.lift 0 u.o.b) (Solid.lift h (u.atPoint (u.startVertex y))) := by
  have ht := u.travel_at hy
  have hw := u.fan.within hy
  have hw' : y-x < π := by linarith [u.fan.width]
  have hb : Supports u.chart.B x u.fan.b :=
    u.pivot.all _ ⟨hl,ho.le.trans ht.2.le⟩
  have ha : Supports u.chart.A x (u.startVertex y) := by
    rw [startVertex,← after_eq_before ho hg]
    exact (u.fan.cap.outgoing ⟨u.fan.start.trans hl,ho.trans_le (hw.trans u.fan.stop)⟩).1
  have hb' := (u.pivot_only hy _).mpr rfl
  have ha' : u.startVertex y ∈ exposed u.chart.A y := by
    rw [u.segment_top hy]; exact left_mem_segment _ _ _
  ext p
  rw [mem_inter_iff,u.local_wall,u.local_wall,← mem_inter_iff,
    common_rib hh ho hw' hb ha hb' ha']
  have hm := u.over_aff.segment (Solid.lift 0 u.fan.b) (Solid.lift h (u.startVertex y))
  rw [over_lift,over_lift,show u.fan.b = u.atPoint u.o.b from rfl,point_twice] at hm
  rw [← hm]
  constructor
  · intro hp; exact ⟨u.over p,hp,u.over_twice p⟩
  · rintro ⟨q,hq,rfl⟩
    rwa [over_twice]

theorem anchor_high (hh : 0 < h) (hx : u.fan.takes x) (hf : u.firstAt x) :
    nativeMap c.B c.A h u.anchor (Solid.lift h (u.atPoint (u.startVertex x))) = u.leftEnd h x := by
  have ha : Supports u.chart.A u.fan.L (u.endVertex u.fan.L) :=
    (u.fan.cap.outgoing ⟨u.fan.start,u.fan.order.trans_le u.fan.stop⟩).1
  have he : u.startVertex x = u.endVertex u.fan.L :=
    (after_eq_before hx.2.1 hf).symm
  have ht := u.over_top u.first.1 ha h
  rw [u.at_left] at ht
  rw [native_high _ _ hh,he,← ht,leftEnd,u.fan.attached_place hh hx hf]
  exact congrArg _ (Native.attached (f := u.fan) u.first.1 h)

theorem first_seam (hh : 0 < h) (hx : u.fan.takes x) (hf : u.firstAt x) :
    Seam (c.source h (.upper (u.angle x))) (c.source h (.bottom (normal u.anchor)))
      (w.placeMap h (.upper (u.angle x))) (w.placeMap h (.bottom (normal u.anchor))) (u.enters x h) := by
  rw [c.source_bottom h u.anchor_mem,w.place_bottom h u.anchor_mem,w.place_upper h u hx]
  have hi := u.common_wall hh hx le_rfl hx.2.1 hf
  rw [u.at_left] at hi
  refine seam_rib hh hi (u.world_aff _ _) (native_aff _ _ _ _) ?_ ?_ ?_
  · rw [u.world_pivot,native_zero]
  · rw [u.world_start hh hx,u.anchor_high hh hx hf]
  · rw [u.world_pivot,u.world_start hh hx]; rfl

theorem next_seam (hh : 0 < h) (f : u.Follows y x) :
    Seam (c.source h (.upper (u.angle y))) (c.source h (.upper (u.angle x)))
      (w.placeMap h (.upper (u.angle y))) (w.placeMap h (.upper (u.angle x))) (u.enters y h) := by
  rw [w.place_upper h u f.prev,w.place_upper h u f.next]
  have hi := u.common_wall hh f.next f.prev.2.1.le f.order f.gap
  refine seam_rib hh hi (u.world_aff _ _) (u.world_aff _ _) ?_ ?_ ?_
  · rw [u.world_pivot,u.world_pivot]
  · rw [u.world_start hh f.next]
    have he : u.startVertex y = u.endVertex x := (after_eq_before f.order f.gap).symm
    rw [he,u.world_end hh f.prev,f.edge hh]
  · rw [u.world_pivot,u.world_start hh f.next]; rfl

end Prismatoid.Wing

end

/-! ## PrismatoidSeams -/

/-!
All retained edges, including all edges of the base and the single
edge of the lid. Agreement is pointwise on the entire 3D edge, so
interchanging its endpoints on one face would fail this test.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Assembly

variable {c : Chart} {w : Plan c} {x h : ℝ} {i j : FaceId} {S : Patch}

theorem base_seam (w : Plan c) (hh : 0 < h) (hx : x ∈ c.t) :
    Seam (c.source h (.bottom (normal x))) (c.source h .base)
      (w.placeMap h (.bottom (normal x))) (w.placeMap h .base) (c.foot x h) := by
  obtain ⟨a,ha⟩ := support_exists (Polygon.compact c.s c.ℓ) ⟨0,c.start_A.1⟩ x
  change Supports c.A x a at ha
  rw [c.source_bottom h hx,w.place_bottom h hx,w.place_base,Chart.source,Seam,lower_edge hh ha]
  have he : EqOn (nativeMap c.B c.A h x) Prod.fst (layer (exposed c.B x) 0) := by
    rintro _ ⟨b,_,rfl⟩
    exact native_zero _ _ _ _ _
  refine ⟨exposed_edge c.base.convex (c.base.edge _ hx) _,he,?_⟩
  rw [Set.EqOn.image_eq he,fst_image]
  rfl

theorem socket_source (w : Plan c) (h : ℝ) :
    c.source h w.socket = wall c.B c.A h w.hingeAngle := by
  rw [socket,hingeAngle,Fan.lifted]
  split
  · rfl
  · rename_i hn
    have he := le_antisymm (le_of_not_gt hn) w.eta_range.1
    rw [c.source_bottom h c.base.list.start,he,add_zero,wall_end]

theorem socket_edge (w : Plan c) (hh : 0 < h) :
    c.source h .lid ∩ c.source h w.socket = layer (exposed c.A w.hingeAngle) h := by
  obtain ⟨b,hb⟩ := support_exists c.base.compact c.base.exists_pt w.hingeAngle
  rw [w.socket_source,Chart.source,higher_edge hh hb]

theorem socket_segment (w : Plan c) (h : ℝ) :
    layer (exposed c.A w.hingeAngle) h =
      segment ℝ (Solid.lift h (before c.s c.ℓ w.hingeAngle))
        (Solid.lift h (afterVertex c.s c.ℓ w.hingeAngle)) := by
  have he : exposed c.A w.hingeAngle =
      segment ℝ (before c.s c.ℓ w.hingeAngle) (afterVertex c.s c.ℓ w.hingeAngle) :=
    Set.ext (fun _ => c.cap.face w.hinge_range)
  rw [he,layer,(lift_aff h).segment]

theorem socket_agree (w : Plan c) (hh : 0 < h) :
    EqOn (w.placeMap h .lid) (w.placeMap h w.socket) (layer (exposed c.A w.hingeAngle) h) := by
  rcases w.eta_range.1.eq_or_lt with e | e
  · have he : w.hingeAngle = 2*π := by simp [hingeAngle,Fan.lifted,← e]
    rw [he,socket,ite_eq_right e.not_lt,w.place_bottom h c.base.list.start,w.place_lid]
    rintro _ ⟨a,ha,rfl⟩
    rw [native_high _ _ hh]
    change reflect (w.σ h) (c.v h) a = _
    rw [w.shared_reflect h e.symm (supports_end.mp ha)]
    simp [top,Chart.v,rootOffset,frame]
  obtain ⟨u,hu⟩ := w.leading_wing e
  have ht := u.leads_takes hu
  have he : w.hingeAngle = w.η := ite_eq_left e
  have hm := w.place_upper h u ht
  obtain ⟨hf,hg⟩ := u.leading_frame hu
  rw [hg,id_eq] at hm
  rw [w.socket_segment h,he,socket,ite_eq_left e,hm,w.place_lid]
  apply (lid_aff _ _).eq_on (u.world_aff _ _)
  · have hs := u.world_start hh ht
    rw [Wing.leftEnd,Wing.startVertex,show u.fan.s = c.s from congrArg Chart.s (u.same_frame hu.2).1,
      show u.fan.ℓ = c.ℓ from congrArg Chart.ℓ (u.same_frame hu.2).1,hf,id_eq,id_eq,
      u.hinge_start hh hu] at hs
    rw [hs]
    change reflect _ _ (before c.s c.ℓ w.η) = _
    rw [(w.unshared e).from_origin]
    simp [reflect]
  · have hs := u.world_end hh ht
    rw [Wing.rightEnd,Wing.endVertex,show u.fan.s = c.s from congrArg Chart.s (u.same_frame hu.2).1,
      show u.fan.ℓ = c.ℓ from congrArg Chart.ℓ (u.same_frame hu.2).1,hf,id_eq,id_eq,
      u.hinge_start hh hu,u.hinge_angle hh hu] at hs
    rw [hs]
    change reflect _ _ (afterVertex c.s c.ℓ w.η) = _
    rw [step (w.unshared e).upper,(w.unshared e).from_origin,Reflection.reflects_tangent,
      w.sigma_eq,add_sub_cancel_left]
    simp [reflect]

/-- The image and agreement remain true for a lid of zero area.
The edge condition is required only when the lid is a facet. -/
theorem Retain.incidence (e : w.Retain i j S) (hh : 0 < h) :
    (i ≠ .lid ∨ Full c.A → EdgeSegment (c.source h i ∩ c.source h j)) ∧
    EqOn (w.placeMap h i) (w.placeMap h j) (c.source h i ∩ c.source h j) ∧
    w.placeMap h i '' (c.source h i ∩ c.source h j) = S h := by
  suffices Seam (c.source h i) (c.source h j) (w.placeMap h i) (w.placeMap h j) (S h) ∨
      (i = .lid ∧ j = w.socket ∧ S = w.hingeAt) by
    rcases this with hh' | ⟨rfl,rfl,rfl⟩
    · exact ⟨fun _ => hh'.1,hh'.2⟩
    rw [w.socket_edge hh]
    refine ⟨fun hx => exposed_edge (Polygon.convex _ _)
      (cycle_edge c.cap (w.hinge_mem (hx.resolve_left (not_not.mpr rfl)))) _,
      w.socket_agree hh,?_⟩
    rw [w.socket_segment h,w.place_lid,(lid_aff _ _).segment]
    rfl
  cases e with
  | bottom x hx => exact Or.inl (w.base_seam hh hx)
  | start u x hx hf => exact Or.inl (u.first_seam hh hx hf)
  | next u x y hf => exact Or.inl (u.next_seam hh hf)
  | cap => exact Or.inr ⟨rfl,rfl,rfl⟩

end Prismatoid.Plan

end

/-! ## PrismatoidEmbedded -/

/-!
Definition of an embedded development using only the original 3D
faces, a parent relation and the placement functions. At any fixed
point of the polyhedron, take the equivalence relation generated by
uncut edges containing that point. Equal planar images must be
exactly these identifications. This tests every boundary point too.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

namespace Solid

variable {I : Type*}

def Linked (V : I → Set Space) (R : I → I → Prop) (p : Space) : I → I → Prop :=
  Relation.EqvGen (fun i j => R j i ∧ p ∈ V i ∩ V j)

structure Tree (valid : I → Prop) (R : I → I → Prop) (root : I) : Prop where
  finite : Set.Finite {i | valid i}
  root_valid : valid root
  endpoints : ∀ ⦃j i⦄, R j i → valid j ∧ valid i
  root_free : ∀ j, ¬R j root
  unique_parent : ∀ ⦃i⦄, valid i → i ≠ root → ∃! j, R j i
  reaches : ∀ ⦃i⦄, valid i → Relation.ReflTransGen R root i
  wellFounded : WellFounded R

structure Embedded (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop)
    (F : I → Space → Point) : Prop where
  rigid : ∀ ⦃i⦄, valid i → Aff (F i) ∧ Rigid (F i) (V i)
  uncut : ∀ ⦃j i⦄, R j i → EdgeSegment (V i ∩ V j) ∧ EqOn (F i) (F j) (V i ∩ V j)
  exact_contact : ∀ ⦃i j⦄, valid i → valid j → ∀ ⦃p q⦄, p ∈ V i → q ∈ V j →
    (F i p = F j q ↔ p = q ∧ Linked V R p i j)

theorem linked_agree {V : I → Set Space} {R : I → I → Prop} {F : I → Space → Point}
    (hu : ∀ ⦃j i⦄, R j i → EqOn (F i) (F j) (V i ∩ V j))
    {p : Space} {i j : I} (hl : Linked V R p i j) : F i p = F j p := by
  induction hl with
  | rel i j e => exact hu e.1 e.2
  | refl => rfl
  | symm _ _ _ e => exact e.symm
  | trans _ _ _ _ _ e e' => exact e.trans e'

end Solid

namespace Plan

variable {c : Chart} {w : Plan c} {x h : ℝ} {i j : FaceId} {z : Point} {p q : Space}

theorem tree (w : Plan c) : Tree c.valid w.parent .base := by
  refine ⟨valid_finite c,trivial,?_,w.root_no_parent,fun _ => w.unique_parent,
    fun _ => w.reaches,w.wellFounded⟩
  rintro _ _ ⟨_,h⟩
  exact h.valid.symm

def preimageAt (w : Plan c) (h : ℝ) (z : Point) (p : Space) (i : FaceId) :=
  p ∈ c.source h i ∧ w.placeMap h i p = z

theorem Joined.lift (hjoin : w.Joined h z i j) (hh : 0 < h) (p : Space) :
    (w.preimageAt h z p i ↔ w.preimageAt h z p j) ∧
    (w.preimageAt h z p i → Linked (c.source h) w.parent p i j) := by
  induction hjoin with
  | same i => exact ⟨Iff.rfl,fun _ => .refl i⟩
  | @hinge i j S e hz =>
    obtain ⟨_,he,hi⟩ := e.incidence hh
    obtain ⟨q,hq,hq'⟩ := (show z ∈ w.placeMap h i '' (c.source h i ∩ c.source h j) by rwa [hi])
    have hj : w.placeMap h j q = z := (he hq).symm.trans hq'
    have a : w.preimageAt h z p i ↔ p = q := by
      refine ⟨fun h => (w.develops hh e.valid.1).2.1.inj h.1 hq.1 (h.2.trans hq'.symm),?_⟩
      rintro rfl
      exact ⟨hq.1,hq'⟩
    have b : w.preimageAt h z p j ↔ p = q := by
      refine ⟨fun h => (w.develops hh e.valid.2).2.1.inj h.1 hq.2 (h.2.trans hj.symm),?_⟩
      rintro rfl
      exact ⟨hq.2,hj⟩
    refine ⟨a.trans b.symm,fun hp => ?_⟩
    rw [a.mp hp]
    exact .rel _ _ ⟨⟨_,e⟩,hq⟩
  | symm _ ih => exact ⟨ih.1.symm,fun hp => .symm _ _ (ih.2 (ih.1.mpr hp))⟩
  | trans _ _ r s => exact ⟨r.1.trans s.1,fun hp => .trans _ _ _ (r.2 hp) (s.2 (r.1.mp hp))⟩

theorem exact_identification (hh : 0 < h) (hi : c.valid i) (hj : c.valid j)
    (hp : p ∈ c.source h i) (hq : q ∈ c.source h j)
    (he : w.placeMap h i p = w.placeMap h j q) :
    p = q ∧ Linked (c.source h) w.parent p i j := by
  obtain ⟨a,b⟩ := (w.contact hh hi hj hp hq he).lift hh p
  have hp' := a.mp ⟨hp,rfl⟩
  exact ⟨(w.develops hh hj).2.1.inj hp'.1 hq (hp'.2.trans he),b ⟨hp,rfl⟩⟩

theorem embedded (w : Plan c) (hh : 0 < h) (ha : Full c.A) :
    Embedded c.valid (c.source h) w.parent (w.placeMap h) := by
  have hu : ∀ ⦃j i⦄, w.parent j i → EdgeSegment (c.source h i ∩ c.source h j) ∧
      EqOn (w.placeMap h i) (w.placeMap h j) (c.source h i ∩ c.source h j) := by
    rintro j i ⟨_,e⟩
    exact ⟨(e.incidence hh).1 (Or.inr ha),(e.incidence hh).2.1⟩
  refine ⟨fun i hi => ⟨(w.develops hh hi).1,(w.develops hh hi).2.1⟩,hu,?_⟩
  intro i j hi hj p q hp hq
  constructor
  · exact exact_identification hh hi hj hp hq
  · rintro ⟨rfl,hl⟩
    exact linked_agree (V := c.source h) (F := w.placeMap h) (R := w.parent)
      (fun _ _ e => (hu e).2) hl

end Plan

end Prismatoid

end

/-! ## PrismatoidDirections -/

/-!
Conversion between Cartesian vectors and angular supports.
Support equality in one complete turn determines the polygon.
A set with nonempty interior has positive width in every direction.
-/

noncomputable section

namespace Prismatoid.Directions

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Topology

variable {B A : Set Point} {x y : ℝ} {a b : Point}

def dot (a b : Point) := a.1*b.1 + a.2*b.2

theorem dot_proj (x r : ℝ) (a : Point) : dot (frame x r 0) a = r * proj x a := by
  simp [dot,frame,proj]
  ring

theorem polar_exists (ha : a ≠ 0) : ∃ x ∈ Ioc 0 (2*π), Polar x a := by
  let z : ℂ := ⟨a.1,a.2⟩
  have hz : z ≠ 0 := by
    intro he
    exact ha (Prod.ext (congrArg Complex.re he) (congrArg Complex.im he))
  have he : a = frame z.arg ‖z‖ 0 := by
    ext <;> simp only [frame,zero_mul,sub_zero,add_zero,Complex.norm_mul_cos_arg,
      Complex.norm_mul_sin_arg] <;> rfl
  rcases lt_or_ge 0 z.arg with h | h
  · exact ⟨z.arg,⟨h,by linarith [Complex.arg_le_pi z,pi_pos]⟩,‖z‖,norm_pos_iff.mpr hz,he⟩
  · refine ⟨z.arg+2*π,⟨by linarith [Complex.neg_pi_lt_arg z,pi_pos],by linarith⟩,
      ‖z‖,norm_pos_iff.mpr hz,?_⟩
    simpa only [frame,cos_add_two_pi,sin_add_two_pi] using he

theorem polar_unique (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π))
    (ha : Polar x a) (hb : Polar y a) : x = y :=
  ha.unique hb (by linarith [hy.2,hx.1]) (by linarith [hy.1,hx.2])

theorem same_projection (a b : Point) : ∃ x : ℝ, proj x a = proj x b := by
  by_cases he : a = b
  · exact ⟨0,he ▸ rfl⟩
  obtain ⟨x,_,hp⟩ := polar_exists (sub_ne_zero.mpr he)
  have hh := hp.radial.2
  rw [tangent_sub] at hh
  exact ⟨x+π/2,sub_eq_zero.mp hh⟩

theorem dual_form (f : StrongDual ℝ Point) :
    ∃ n : Point, ∀ a, f a = dot n a := by
  refine ⟨(f (1,0),f (0,1)),fun a => ?_⟩
  have he : a.1 • ((1,0) : Point) + a.2 • ((0,1) : Point) = a := by ext <;> simp
  calc
    f a = f (a.1 • ((1,0) : Point) + a.2 • ((0,1) : Point)) := congrArg _ he.symm
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul,dot,mul_comm]

theorem support_subset (hb : Convex ℝ B) (hc : IsClosed B)
    (he : ∀ x ∈ Ioc 0 (2*π), ∃ b ∈ B, ∀ a ∈ A, proj x a ≤ proj x b) : A ⊆ B := by
  intro a ha
  by_contra hn
  obtain ⟨f,t,hf,ht⟩ := geometric_hahn_banach_closed_point hb hc hn
  obtain ⟨n,hn⟩ := dual_form f
  have hu : n ≠ 0 := by
    intro hz
    obtain ⟨b,hb,_⟩ := he (2*π) ⟨two_pi_pos,le_rfl⟩
    have hl := (hf b hb).trans ht
    simp [hn,hz,dot] at hl
  obtain ⟨x,hx,r,hr,rfl⟩ := polar_exists hu
  obtain ⟨b,hb,hm⟩ := he x hx
  have hw := (hf b hb).trans ht
  rw [hn,hn,dot_proj,dot_proj] at hw
  exact (mul_le_mul_of_nonneg_left (hm a ha) hr.le).not_gt hw

theorem equal_supports (ha : Convex ℝ A) (ha' : IsClosed A) (hb : Convex ℝ B) (hb' : IsClosed B)
    (he : ∀ x ∈ Ioc 0 (2*π), ∃ a, Supports A x a ∧ Supports B x a) : A = B := by
  apply Set.Subset.antisymm
  · apply support_subset hb hb'
    intro x hx
    obtain ⟨a,h₁,h₂⟩ := he x hx
    exact ⟨a,h₂.1,h₁.2⟩
  · apply support_subset ha ha'
    intro x hx
    obtain ⟨a,h₁,h₂⟩ := he x hx
    exact ⟨a,h₁.1,h₂.2⟩

theorem full_of_interior (ha : (interior A).Nonempty) : Full A := by
  intro x
  obtain ⟨a,ha⟩ := ha
  let f (t : ℝ) := a + frame x t 0
  have hc : Continuous f := by unfold f frame; fun_prop
  have he : f 0 = a := by ext <;> simp [f,frame]
  have hm : f ⁻¹' A ∈ nhds (0 : ℝ) := hc.continuousAt.preimage_mem_nhds
    (by rw [he]; exact mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨t,ht,hp⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (show f ⁻¹' A ∈ nhdsWithin (0 : ℝ) (Ioi 0) from nhdsWithin_le_nhds hm)
      self_mem_nhdsWithin)
  refine ⟨a,interior_subset ha,f t,ht,?_⟩
  change 0 < t at hp
  unfold f
  rw [proj_plus,proj_frame,sub_self,cos_zero,mul_one]
  exact lt_add_of_pos_right _ hp

end Prismatoid.Directions

end

/-! ## PrismatoidFootprint -/

/-!
A footprint can be presented as the convex hull of any finite set
of points. It need not be sorted, minimal, or in general position.
This file recovers the two extreme supporting vertices at each angle.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Directions

/-- A finite, nonempty convex hull. This includes points and segments. -/
structure CapSet (A : Set Point) : Prop where
  finite : ∃ f : Finset Point, A = convexHull ℝ (f : Set Point)
  nonempty : A.Nonempty

/-- A polygon with positive width in every direction. -/
structure Footprint (A : Set Point) : Prop extends CapSet A where
  full : Full A

theorem Footprint.of_interior (f : Finset Point)
    (h : (interior (convexHull ℝ (f : Set Point))).Nonempty) :
    Footprint (convexHull ℝ (f : Set Point)) :=
  ⟨⟨⟨_,rfl⟩,h.mono interior_subset⟩,full_of_interior h⟩

namespace CapSet

variable {A B : Set Point} {f : Finset Point} {x y r : ℝ} {a b : Point}

theorem compact (P : CapSet A) : IsCompact A := by
  obtain ⟨f,he⟩ := P.finite
  rw [he]
  exact (Finset.finite_toSet _).isCompact_convexHull _

theorem convex (P : CapSet A) : Convex ℝ A := by
  obtain ⟨f,he⟩ := P.finite
  rw [he]
  exact convex_convexHull _ _

theorem generator (P : CapSet A) (hf : A = convexHull ℝ (f : Set Point)) : f.Nonempty := by
  by_contra hn
  have h := P.nonempty
  rw [hf,Finset.not_nonempty_iff_eq_empty.mp hn,Finset.coe_empty,convexHull_empty] at h
  exact not_nonempty_empty h

/-- At equality in a support bound only generators attaining the bound contribute. -/
theorem boundary_hull (ha : a ∈ convexHull ℝ A) (hu : ∀ b ∈ A, proj x b ≤ r)
    (he : proj x a = r) : a ∈ convexHull ℝ {b ∈ A | proj x b = r} := by
  let T := {b ∈ A | proj x b = r}
  suffices convexHull ℝ A ⊆ {b | proj x b ≤ r ∧ (proj x b = r → b ∈ convexHull ℝ T)} from
    (this ha).2 he
  apply convexHull_min
  · exact fun _ hb => ⟨hu _ hb,fun e => subset_convexHull ℝ T ⟨hb,e⟩⟩
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ u v hu hv e
  change proj x (u • p + v • q) ≤ r ∧ (proj x (u • p + v • q) = r → _)
  rw [proj_linear]
  have hr : u*r+v*r = r := by rw [← add_mul,e,one_mul]
  have h₁ := mul_le_mul_of_nonneg_left hp hu
  have h₂ := mul_le_mul_of_nonneg_left hq hv
  refine ⟨by linarith only [hr,h₁,h₂],fun ha => ?_⟩
  rcases hu.eq_or_lt with h | h
  · rw [← h,show v = 1 by linarith,zero_smul,one_smul,zero_add]
    rw [← h,show v = 1 by linarith,zero_mul,one_mul,zero_add] at ha
    exact hq' ha
  rcases hv.eq_or_lt with k | k
  · rw [← k,show u = 1 by linarith,zero_smul,one_smul,add_zero]
    rw [← k,show u = 1 by linarith,zero_mul,one_mul,add_zero] at ha
    exact hp' ha
  apply convex_convexHull ℝ T (hp' _) (hq' _) hu hv e
  · exact mul_left_cancel₀ h.ne' (by linarith only [ha,hr,h₁,h₂] : u*proj x p = u*r)
  · exact mul_left_cancel₀ k.ne' (by linarith only [ha,hr,h₁,h₂] : v*proj x q = v*r)

theorem ends (P : CapSet A) (hf : A = convexHull ℝ (f : Set Point)) (x : ℝ) :
    (∃ a ∈ f, Incoming A x a) ∧ (∃ b ∈ f, Outgoing A x b) := by
  obtain ⟨m,hm,hmax⟩ := f.exists_max_image (proj x) (P.generator hf)
  let g := f.filter (fun p => proj x p = proj x m)
  have hne : g.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  have hs (p : Point) (hp : p ∈ g) : Supports A x p := by
    obtain ⟨hp,e⟩ := Finset.mem_filter.mp hp
    rw [hf]
    exact ⟨subset_convexHull ℝ _ hp,fun _ hq => e.symm ▸ hull_le hq hmax⟩
  have hb (p : Point) (hp : Supports A x p) : p ∈ convexHull ℝ (g : Set Point) := by
    have hm' := hs m (Finset.mem_filter.mpr ⟨hm,rfl⟩)
    have he := (hm'.2 _ hp.1).antisymm (hp.2 _ hm'.1)
    have hg : (g : Set Point) = {p ∈ (f : Set Point) | proj x p = proj x m} := by
      ext a; simp [g]
    rw [hg]
    exact boundary_hull (hf ▸ hp.1) hmax he
  obtain ⟨a,ha,hmin⟩ := g.exists_min_image (tangent x) hne
  obtain ⟨b,hb',hmax'⟩ := g.exists_max_image (tangent x) hne
  exact ⟨⟨a,(Finset.mem_filter.mp ha).1,hs a ha,fun _ hp => hull_ge (hb _ hp) hmin⟩,
    ⟨b,(Finset.mem_filter.mp hb').1,hs b hb',fun _ hp => hull_le (hb _ hp) hmax'⟩⟩

theorem in_exists (P : CapSet A) (x : ℝ) : ∃ a, Incoming A x a := by
  obtain ⟨_,hf⟩ := P.finite
  obtain ⟨a,_,h⟩ := (P.ends hf x).1
  exact ⟨a,h⟩

theorem out_exists (P : CapSet A) (x : ℝ) : ∃ a, Outgoing A x a := by
  obtain ⟨_,hf⟩ := P.finite
  obtain ⟨a,_,h⟩ := (P.ends hf x).2
  exact ⟨a,h⟩

def leftV (P : CapSet A) (x : ℝ) := (P.in_exists x).choose
def rightV (P : CapSet A) (x : ℝ) := (P.out_exists x).choose
def len (P : CapSet A) (x : ℝ) := tangent x (P.rightV x) - tangent x (P.leftV x)

theorem left_in (P : CapSet A) (x : ℝ) : Incoming A x (P.leftV x) :=
  (P.in_exists x).choose_spec

theorem right_out (P : CapSet A) (x : ℝ) : Outgoing A x (P.rightV x) :=
  (P.out_exists x).choose_spec

theorem vertices (P : CapSet A) (hf : A = convexHull ℝ (f : Set Point)) (x : ℝ) :
    P.leftV x ∈ f ∧ P.rightV x ∈ f := by
  obtain ⟨⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩ := P.ends hf x
  rw [same_incoming (P.left_in x) h₁,same_outgoing (P.right_out x) h₂]
  exact ⟨ha,hb⟩

theorem exposed_eq (P : CapSet A) (x : ℝ) :
    exposed A x = segment ℝ (P.leftV x) (P.rightV x) :=
  Set.ext fun _ => exposed_segment P.convex (P.left_in x) (P.right_out x)

theorem positive (P : CapSet A) : 0 < P.len x ↔ Edge A x := by
  rw [len,sub_pos]
  constructor
  · exact fun h => ⟨_,_,P.left_in x,P.right_out x,h⟩
  · rintro ⟨_,_,hl,hr,ht⟩
    rwa [same_incoming (P.left_in x) hl,same_outgoing (P.right_out x) hr]

theorem step (P : CapSet A) (x : ℝ) :
    P.rightV x = P.leftV x + frame x 0 (P.len x) := by
  have h₁ := (P.left_in x).1
  have h₂ := (P.right_out x).1
  have he := (h₁.2 _ h₂.1).antisymm (h₂.2 _ h₁.1)
  apply point_equal (x := x)
  · rw [proj_edge,he]
  · rw [tang_edge,len]
    ring

theorem only (P : CapSet A) (hn : ¬Edge A x) :
    ∀ p, Supports A x p ↔ p = P.leftV x := by
  have he : P.len x = 0 := le_antisymm (le_of_not_gt (mt P.positive.mp hn))
    (sub_nonneg.mpr ((P.left_in x).2 _ (P.right_out x).1))
  have h : P.rightV x = P.leftV x := by
    rw [P.step x,he]
    ext <;> simp [frame]
  intro p
  change p ∈ exposed A x ↔ _
  rw [P.exposed_eq,h,segment_same,mem_singleton_iff]

end CapSet

end Prismatoid

end

/-! ## PrismatoidEdgeList -/

/-!
The finitely many edge normals and the vertices between them.
A supporting vertex is constant across an open interval with no edge
normal. This follows from connectedness and a finite closed cover.
-/

noncomputable section

namespace Prismatoid.CapSet

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Directions

variable {A : Set Point} {x y L R : ℝ} {a b : Point}

theorem polar_edge (P : CapSet A) (he : Edge A x) :
    Polar x ((P.rightV x).2-(P.leftV x).2,(P.leftV x).1-(P.rightV x).1) := by
  refine ⟨_,P.positive.mpr he,?_⟩
  rw [P.step]
  ext <;> simp [frame]

theorem finite_edges (P : CapSet A) :
    Set.Finite {x ∈ Ioc 0 (2*π) | Edge A x} := by
  obtain ⟨f,hf⟩ := P.finite
  let g (x : ℝ) := (P.leftV x,P.rightV x)
  apply Set.Finite.of_injOn (f := g) (t := (f : Set Point) ×ˢ (f : Set Point))
    (fun x _ => P.vertices hf x) _ (f.finite_toSet.prod f.finite_toSet)
  rintro x ⟨hx,h⟩ y ⟨hy,k⟩ he
  have hp := P.polar_edge h
  have h₁ : P.leftV x = P.leftV y := congrArg Prod.fst he
  have h₂ : P.rightV x = P.rightV y := congrArg Prod.snd he
  rw [h₁,h₂] at hp
  exact polar_unique hx hy hp (P.polar_edge k)

def edges (P : CapSet A) := P.finite_edges.toFinset

theorem mem_edges (P : CapSet A) : x ∈ P.edges ↔ x ∈ Ioc 0 (2*π) ∧ Edge A x := by
  rw [edges,Set.Finite.mem_toFinset]
  rfl

theorem edge_range (P : CapSet A) (hx : x ∈ P.edges) : x ∈ Ioc 0 (2*π) :=
  (P.mem_edges.mp hx).1

theorem edge_at (P : CapSet A) (hx : x ∈ P.edges) : Edge A x :=
  (P.mem_edges.mp hx).2

theorem support_closed (A : Set Point) (a : Point) : IsClosed {x | Supports A x a} := by
  by_cases ha : a ∈ A
  · have he : {x | Supports A x a} = ⋂ b ∈ A, {x | proj x b ≤ proj x a} := by
      ext; simp [Supports,ha]
    rw [he]
    apply isClosed_iInter
    intro b
    apply isClosed_iInter
    intro _
    apply isClosed_le <;> unfold proj <;> fun_prop
  · simp [Supports,ha]

theorem same_through (P : CapSet A) (ho : L < R) (hn : ∀ x ∈ Ioo L R, ¬Edge A x) :
    ∃ a, ∀ x ∈ Icc L R, Supports A x a := by
  obtain ⟨f,hf⟩ := P.finite
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr ho
  let a := P.leftV x
  let F (b : Point) := {x | Supports A x b}
  let D := ⋃ b ∈ f.erase a, F b
  have hd : IsClosed D := isClosed_biUnion_finset (fun b _ => support_closed _ b)
  have hs : Ioo L R ⊆ F a ∪ D := by
    intro y _
    have hh := (P.left_in y).1
    by_cases he : P.leftV y = a
    · exact Or.inl (he ▸ hh)
    · exact Or.inr (mem_iUnion₂.mpr ⟨P.leftV y,Finset.mem_erase.mpr
        ⟨he,(P.vertices hf y).1⟩,hh⟩)
  have hm : Ioo L R ⊆ F a := by
    intro y hy
    by_contra he
    obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo (F a) D
      (support_closed _ _) hd hs ⟨x,hx,(P.left_in x).1⟩ ⟨y,hy,(hs hy).resolve_left he⟩
    obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp hb
    have hu := P.only (hn _ hz)
    exact (Finset.mem_erase.mp hb).1 (((hu b).mp h).trans ((hu a).mp ha).symm)
  have hh := closure_minimal hm (support_closed _ _)
  rw [closure_Ioo ho.ne] at hh
  exact ⟨a,fun _ h => hh h⟩

theorem outgoing_of_pair (hl : Supports A L a) (hr : Supports A R a)
    (ho : L < R) (hw : R-L < π) : Outgoing A L a := by
  refine ⟨hl,fun b hb => ?_⟩
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ho) hw
  have he := (hl.2 _ hb.1).antisymm (hb.2 _ hl.1)
  have ht := hr.2 _ hb.1
  rw [proj_rotate R L b,proj_rotate R L a,he,add_le_add_iff_left] at ht
  exact le_of_mul_le_mul_right ht hp

theorem incoming_of_pair (hl : Supports A L a) (hr : Supports A R a)
    (ho : L < R) (hw : R-L < π) : Incoming A R a := by
  refine ⟨hr,fun b hb => ?_⟩
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ho) hw
  have he := (hr.2 _ hb.1).antisymm (hb.2 _ hr.1)
  have ht := hl.2 _ hb.1
  rw [proj_rotate L R b,proj_rotate L R a,he,add_le_add_iff_left,← neg_sub R L,
    sin_neg,mul_neg,mul_neg,neg_le_neg_iff] at ht
  exact le_of_mul_le_mul_right ht hp

theorem adjacent (P : CapSet A) (hL : 0 ≤ L) (ho : L < R) (hR : R ≤ 2*π)
    (hg : ∀ i ∈ P.edges, i < R → i ≤ L) : P.rightV L = P.leftV R := by
  have hn : ∀ i ∈ Ioo L R, ¬Edge A i := by
    intro i hi he
    exact hi.1.not_ge (hg _ (P.mem_edges.mpr
      ⟨⟨hL.trans_lt hi.1,hi.2.le.trans hR⟩,he⟩) hi.2)
  obtain ⟨a,ha⟩ := P.same_through ho hn
  have hl := ha L ⟨le_rfl,ho.le⟩
  have hr := ha R ⟨ho.le,le_rfl⟩
  -- Opposite normals can be consecutive when the cap is a segment.
  -- Use interior comparison directions near the two endpoints.
  let x := min R (L+π/2)
  let y := max L (R-π/2)
  have hx : L < x := lt_min ho (by linarith [pi_pos])
  have hy : y < R := max_lt ho (by linarith [pi_pos])
  have hx' := ha x ⟨hx.le,min_le_left _ _⟩
  have hy' := ha y ⟨le_max_left _ _,hy.le⟩
  have tx : x-L < π := by linarith [show x ≤ L+π/2 from min_le_right _ _,pi_pos]
  have ty : R-y < π := by linarith [show R-π/2 ≤ y from le_max_right _ _,pi_pos]
  exact (same_outgoing (P.right_out L) (outgoing_of_pair hl hx' hx tx)).trans
    (same_incoming (incoming_of_pair hy' hr hy ty) (P.left_in R))

end Prismatoid.CapSet

namespace Prismatoid.Footprint

open Set Real Events
variable {A : Set Point}

theorem edges_nonempty (P : Footprint A) : P.edges.Nonempty := by
  by_contra hn
  obtain ⟨a,h⟩ := P.same_through two_pi_pos (fun i hi he =>
    hn ⟨i,P.mem_edges.mpr ⟨⟨hi.1,hi.2.le⟩,he⟩⟩)
  linarith [P.full.width two_pi_pos.le h,pi_pos]

end Prismatoid.Footprint

end

/-! ## PrismatoidRecover -/

/-!
Reconstruct the cyclic polygon from its exposed edges. The running
sum before a normal equals the incoming vertex relative to the
outgoing vertex at zero. Closing the cycle and recovering the
original convex hull are consequences, not input assumptions.
-/

noncomputable section

namespace Prismatoid.CapSet

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions Assembly

variable {A : Set Point} {x y : ℝ} (P : CapSet A)

theorem seam : P.rightV (2*π) = P.rightV 0 :=
  same_outgoing (outgoing_end.mp (P.right_out _)) (P.right_out _)

theorem sum_between (hx : 0 ≤ x) (ho : x < y) (hy : y ≤ 2*π) :
    before P.edges P.len y - afterVertex P.edges P.len x = P.leftV y - P.rightV x := by
  apply interval_induction P.edges (fun r t =>
    before P.edges P.len t - afterVertex P.edges P.len r = P.leftV t - P.rightV r) _ _ hx ho hy
  · intro i j hl ho hr hg
    rw [P.adjacent hl ho hr hg,after_eq_before ho hg,sub_self,sub_self]
  · intro i j k _ _ _ _ hj h₁ h₂
    rw [Polygon.step hj,P.step j] at h₂
    calc
      _ = before P.edges P.len k - (before P.edges P.len j + frame j 0 (P.len j)) +
          frame j 0 (P.len j) + (before P.edges P.len j - afterVertex P.edges P.len i) := by abel
      _ = _ := by rw [h₁,h₂]; abel

theorem vertex_sum (hx : x ∈ Ioc 0 (2*π)) :
    before P.edges P.len x = P.leftV x - P.rightV 0 := by
  have he : afterVertex P.edges P.len 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (not_le.mpr (P.edge_range hi).1)
  simpa only [he,sub_zero] using P.sum_between le_rfl hx.1 hx.2

theorem sum_zero : ∑ x ∈ P.edges, frame x 0 (P.len x) = 0 := by
  have he : afterVertex P.edges P.len (2*π) = ∑ x ∈ P.edges, frame x 0 (P.len x) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_left (P.edge_range hi).2
  rw [← he]
  have hp := P.vertex_sum (show 2*π ∈ Ioc 0 (2*π) from ⟨two_pi_pos,le_rfl⟩)
  by_cases hn : 2*π ∈ P.edges
  · rw [Polygon.step hn,hp,← P.seam,P.step (2*π)]
    abel
  · have hk : ¬Edge A (2*π) := fun h => hn (P.mem_edges.mpr ⟨⟨two_pi_pos,le_rfl⟩,h⟩)
    rw [no_step hn,hp,← P.seam,(P.only hk _).mp (P.right_out _).1,sub_self]

theorem cycle : Cycle P.edges P.len := by
  have ht (i : ℝ) (hi : i ∈ P.edges) := P.positive.mpr (P.edge_at hi)
  refine ⟨⟨fun i hi => (ht i hi).le,fun i hi =>
    ⟨(P.edge_range hi).1.le,(P.edge_range hi).2⟩,?_,?_⟩,
    fun i hi => ⟨(P.edge_range hi).1,ht i hi⟩⟩
  · simpa [Prod.fst_sum,frame,Finset.sum_neg_distrib] using congrArg Prod.fst P.sum_zero
  · simpa [Prod.snd_sum,frame] using congrArg Prod.snd P.sum_zero

theorem recovered : body P.edges P.len = relative A (P.rightV 0) := by
  apply equal_supports (Polygon.convex _ _) (Polygon.compact _ _).isClosed
    (rel_convex P.convex _) (rel_compact P.compact _).isClosed
  intro x hx
  refine ⟨_,(P.cycle.incoming hx).1,?_⟩
  rw [P.vertex_sum hx]
  exact rel_support _ (P.left_in x).1

end Prismatoid.CapSet

namespace Prismatoid.Footprint

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions Assembly

variable {A : Set Point} (P : Footprint A)

theorem recovered_full : Full (body P.edges P.len) := by
  rw [P.recovered]
  exact P.full.relative _

theorem as_base (he : 2*π ∈ P.edges) (a : Point) : Base (relative A a) (closed P.edges) := by
  have h := Base.of_cycle P.cycle P.recovered_full he (a - P.rightV 0)
  rw [P.recovered] at h
  have hs : relative (relative A (P.rightV 0)) (a - P.rightV 0) = relative A a := by
    ext p
    change P.rightV 0 + (a - P.rightV 0 + p) ∈ A ↔ a+p ∈ A
    rw [← add_assoc,add_sub_cancel]
  rwa [hs] at h

end Prismatoid.Footprint

end

/-! ## PrismatoidCircular -/

/-!
An angular change of origin on (0,2π]. The cyclic adjacency and
mark tests are independent of the location of the seam.
-/

noncomputable section

namespace Prismatoid.Circular

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions

variable {s t : Finset ℝ} {x y z a : ℝ}

def wrap (a x : ℝ) := if x ≤ a then x-a+2*π else x-a

def oneTurn (s : Finset ℝ) := ∀ i ∈ s, i ∈ Ioc 0 (2*π)

def middle (x z y : ℝ) := (x < z ∧ z < y) ∨ (z < y ∧ y < x) ∨ (y < x ∧ x < z)

theorem wrap_range (ha : a ∈ Icc 0 (2*π)) (hx : x ∈ Ioc 0 (2*π)) :
    wrap a x ∈ Ioc 0 (2*π) := by
  unfold wrap
  split <;> constructor <;> linarith [ha.1,ha.2,hx.1,hx.2]

theorem wrap_back (ha : a ∈ Icc 0 (2*π)) (hx : x ∈ Ioc 0 (2*π)) :
    wrap (back a) (wrap a x) = x := by
  unfold wrap back
  split_ifs <;> linarith [ha.1,ha.2,hx.1,hx.2]

theorem wrap_inj (ha : a ∈ Icc 0 (2*π)) (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π))
    (he : wrap a x = wrap a y) : x = y := by
  simpa only [wrap_back ha hx,wrap_back ha hy] using congrArg (wrap (back a)) he

theorem wrap_root (a : ℝ) : wrap a a = 2*π := by simp [wrap]

theorem wrap_proj (a x : ℝ) (p : Point) : proj (wrap a x) p = proj (x-a) p := by
  unfold wrap
  split <;> simp [proj]

theorem middle_rotate {x y z : ℝ} (h : middle x y z) : middle y z x :=
  h.elim (fun e => Or.inr (Or.inr e)) (fun e => e.elim
    (fun k => Or.inl k) (fun k => Or.inr (Or.inl k)))

theorem rotate_chain (hx : x ∈ Ioc 0 (2*π)) (hz : z ∈ Ioc 0 (2*π))
    (h : x < y ∧ y < z) : middle (wrap a x) (wrap a y) (wrap a z) := by
  unfold wrap
  by_cases h₀ : z ≤ a
  · rw [ite_eq_left h₀,ite_eq_left (h.2.le.trans h₀),ite_eq_left ((h.1.trans h.2).le.trans h₀)]
    exact Or.inl ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [ite_eq_right h₀]
  by_cases h₁ : y ≤ a
  · rw [ite_eq_left h₁,ite_eq_left (h.1.le.trans h₁)]
    exact Or.inr (Or.inr ⟨by linarith [hx.1,hz.2],by linarith [h.1]⟩)
  rw [ite_eq_right h₁]
  split
  · exact Or.inr (Or.inl ⟨by linarith [h.2],by linarith [hx.1,hz.2]⟩)
  · exact Or.inl ⟨by linarith [h.1],by linarith [h.2]⟩

theorem wrap_middle (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π))
    (hz : z ∈ Ioc 0 (2*π)) (h : middle x y z) : middle (wrap a x) (wrap a y) (wrap a z) := by
  rcases h with h | h | h
  · exact rotate_chain hx hz h
  · exact middle_rotate (middle_rotate (rotate_chain hy hx h))
  · exact middle_rotate (rotate_chain hz hy h)

theorem middle_iff (ha : a ∈ Icc 0 (2*π)) (hx : x ∈ Ioc 0 (2*π))
    (hy : y ∈ Ioc 0 (2*π)) (hz : z ∈ Ioc 0 (2*π)) :
    middle (wrap a x) (wrap a y) (wrap a z) ↔ middle x y z := by
  refine ⟨fun h => ?_,wrap_middle hx hy hz⟩
  have h' := wrap_middle (a := back a) (wrap_range ha hx) (wrap_range ha hy) (wrap_range ha hz) h
  rwa [wrap_back ha hx,wrap_back ha hy,wrap_back ha hz] at h'

def clear (s : Finset ℝ) (x y : ℝ) := ∀ z ∈ s, ¬middle x z y

theorem clear_up (ho : x < y) : clear s x y ↔ ∀ z ∈ s, ¬Marks.between x y z := by
  unfold clear middle Marks.between
  constructor <;> intro h z hz <;> specialize h z hz <;> grind

theorem clear_down (ho : x < y) :
    clear s y x ↔ ∀ z ∈ s, z ≠ x → z ≠ y → Marks.between x y z := by
  unfold clear middle Marks.between
  constructor <;> intro h z hz <;> specialize h z hz <;> grind

theorem circular_neighbor (hne : x ≠ y) :
    Marks.neighbor s t x y ↔ clear (s ∪ t) x y ∨ clear (s ∪ t) y x := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [clear_up h,clear_down h]; rfl
  · rw [clear_up h,clear_down h,or_comm]
    unfold Marks.neighbor Marks.between
    simp only [or_comm (a := y < _ ∧ _ < x)]
    refine or_congr_right ?_
    exact ⟨fun w i hi h₁ h₂ => w i hi h₂ h₁,fun w i hi h₁ h₂ => w i hi h₂ h₁⟩

theorem wrap_clear (ha : a ∈ Icc 0 (2*π)) (hs : oneTurn s)
    (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π)) :
    clear (s.image (wrap a)) (wrap a x) (wrap a y) ↔ clear s x y := by
  constructor
  · intro h z hz hm
    exact h _ (Finset.mem_image_of_mem _ hz) (wrap_middle hx (hs z hz) hy hm)
  · intro h z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact fun hm => h u hu ((middle_iff ha hx (hs u hu) hy).mp hm)

theorem wrap_neighbor (ha : a ∈ Icc 0 (2*π)) (hs : oneTurn s) (ht : oneTurn t)
    (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π)) (hne : x ≠ y) :
    Marks.neighbor (s.image (wrap a)) (t.image (wrap a)) (wrap a x) (wrap a y) ↔
      Marks.neighbor s t x y := by
  have hu : oneTurn (s ∪ t) := fun i hi => (Finset.mem_union.mp hi).elim (hs i) (ht i)
  rw [circular_neighbor (mt (wrap_inj ha hx hy) hne),circular_neighbor hne,← Finset.image_union,
    wrap_clear ha hu hx hy,wrap_clear ha hu hy hx]

theorem wrap_mem (ha : a ∈ Icc 0 (2*π)) (hs : oneTurn s) (hx : x ∈ Ioc 0 (2*π)) :
    wrap a x ∈ s.image (wrap a) ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact wrap_inj ha (hs _ hi) hx he ▸ hi
  · exact Finset.mem_image_of_mem _

theorem mark_iff (ha : a ∈ Icc 0 (2*π)) (hs : oneTurn s) (ht : oneTurn t)
    (hx : x ∈ Ioc 0 (2*π)) :
    Marks.marked (s.image (wrap a)) (t.image (wrap a)) (wrap a x) ↔ Marks.marked s t x := by
  rw [Marks.marked,Marks.marked,wrap_mem ha hs hx,wrap_mem ha ht hx]
  refine and_congr_right fun hi => or_congr_right ?_
  constructor
  · rintro ⟨z,hz,hn,he⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [wrap_mem ha hs (ht _ hy)] at hn
    exact ⟨y,hy,hn,(wrap_neighbor ha hs ht hx (ht _ hy) (fun h => hn (h ▸ hi))).mp he⟩
  · rintro ⟨y,hy,hn,he⟩
    exact ⟨_,Finset.mem_image_of_mem _ hy,mt (wrap_mem ha hs (ht _ hy)).mp hn,
      (wrap_neighbor ha hs ht hx (ht _ hy) (fun h => hn (h ▸ hi))).mpr he⟩

end Prismatoid.Circular

end

/-! ## PrismatoidSeamMark -/

/-!
Passing from genuine half-open lists to closed charts. An artificial
endpoint can only mark itself. Conversely, a true marked root has a
shared edge or an adjacent upper triangle in one of the two frames.
-/

noncomputable section

namespace Prismatoid.Circular

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {s t : Finset ℝ} {x y : ℝ} {c : Chart}

theorem subset_closed (s : Finset ℝ) : s ⊆ closed s := by
  intro i hi
  simp [closed,hi]

theorem in_turn (hx : x ∈ closed s) (hh : 0 < x) (he : 2*π ∈ s) : x ∈ s := by
  simp only [closed,Finset.mem_insert] at hx
  rcases hx with hx | hx | hx
  · exact (hh.ne' hx).elim
  · exact hx.symm ▸ he
  · exact hx

theorem real_mark (hx : x ∈ Ioo 0 (2*π)) (hm : Marks.marked (closed s) (closed t) x) :
    Marks.marked s t x := by
  refine ⟨(in_closed hx).mp hm.1,?_⟩
  rcases hm.2 with hm | ⟨y,hy,hn,he⟩
  · exact Or.inl ((in_closed hx).mp hm)
  have ht : y ∈ t := by
    simp only [closed,Finset.mem_insert] at hy hn
    tauto
  have hu : s ∪ t ⊆ closed s ∪ closed t := Finset.union_subset_union (subset_closed _) (subset_closed _)
  refine Or.inr ⟨y,ht,fun h => hn (subset_closed _ h),?_⟩
  rcases he with he | he
  · exact Or.inl fun z hz => he _ (hu hz)
  · exact Or.inr fun z hz => he _ (hu hz)

theorem root_of_mark (c : Chart) (ht : c.t = closed s)
    (hm : Marks.marked s c.s (2*π)) : c.MarkedRoot := by
  by_cases hu : 2*π ∈ c.s
  · exact Or.inl hu
  obtain ⟨y,hy,hn,he⟩ := hm.2.resolve_left hu
  have h₀ := Reversal.full c.cap hy
  have h₁ : y < 2*π := h₀.2.lt_of_ne (fun h => hn (h.symm ▸ hm.1))
  right
  rcases he with he | he
  · right
    have low (i : ℝ) (hi : i ∈ s ∪ c.s) (h : i < 2*π) : i ≤ y :=
      le_of_not_gt fun h' => he _ hi (Or.inr ⟨h',h⟩)
    refine ⟨back y,mt (in_rev_end c.cap).mp hu,
      (in_rev_mid c.cap ⟨h₀.1,h₁⟩).mpr hy,?_,?_⟩
    · intro i hi
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (show i ∈ rev c.s from hi)
      have hn' : z ≠ 2*π := fun e => hu (e ▸ hz)
      rw [turnBack,ite_eq_right hn']
      exact back_le.mpr (low _ (Finset.mem_union_right _ hz)
        ((Reversal.full c.cap hz).2.lt_of_ne hn'))
    · intro i hi
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (show i ∈ reverse c.t from hi)
      intro h
      apply back_lt.mpr
      rcases (c.base.list.range _ hz).1.eq_or_lt with e | e
      · rw [← e]; exact h₀.1
      rw [ht] at hz
      have hz' := in_turn hz e hm.1
      exact (low _ (Finset.mem_union_left _ hz') (sub_pos.mp h)).lt_of_ne (fun h => hn (h ▸ hz'))
  · left
    have high (i : ℝ) (hi : i ∈ s ∪ c.s) (h : i ≠ y) : y < i := by
      by_cases h' : i = 2*π
      · exact h'.symm ▸ h₁
      rcases he i hi h' h with ⟨h₂,h₃⟩ | h₂
      · exact (h₁.not_ge (h₂.trans h₃).le).elim
      · exact h₂.1
    refine ⟨y,hu,hy,?_,?_⟩
    · intro i hi
      rcases eq_or_ne i y with e | e
      · exact e.ge
      · exact (high _ (Finset.mem_union_right _ hi) e).le
    · intro i hi h
      rw [ht] at hi
      have hi' := in_turn hi h hm.1
      exact high _ (Finset.mem_union_left _ hi') (fun e => hn (e ▸ hi'))

end Prismatoid.Circular

end

/-! ## PrismatoidMotion -/

/-!
Changes of coordinates in the horizontal plane, extended to space
by leaving the height fixed. The motions may reverse orientation.
No analytic assumption on the inverse is needed.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

namespace Solid

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  {f : E → F} {g : F → E}

theorem Aff.convex_image (hf : Aff f) {A : Set E} (h : Convex ℝ A) :
    Convex ℝ (f '' A) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv he
  exact ⟨_,h ha hb hu hv he,hf _ _ _ _ he⟩

theorem Aff.convex_preimage (hf : Aff f) {A : Set F} (h : Convex ℝ A) :
    Convex ℝ (f ⁻¹' A) := by
  intro a ha b hb u v hu hv he
  rw [mem_preimage,hf _ _ _ _ he]
  exact h ha hb hu hv he

theorem Aff.convex_hull (hf : Aff f) (A : Set E) :
    f '' convexHull ℝ A = convexHull ℝ (f '' A) := by
  apply Set.Subset.antisymm
  · apply image_subset_iff.mpr
    apply convexHull_min _ (hf.convex_preimage (convex_convexHull _ _))
    exact fun p hp => subset_convexHull ℝ _ (mem_image_of_mem _ hp)
  · exact convexHull_min (image_mono (subset_convexHull _ _))
      (hf.convex_image (convex_convexHull _ _))

theorem Aff.inverse (hf : Aff f) (hl : Function.LeftInverse g f)
    (hr : Function.RightInverse g f) : Aff g := by
  intro a b u v he
  apply hl.injective
  rw [hf _ _ _ _ he,hr _,hr _,hr _]

end Solid

structure Motion where
  f : Point → Point
  onto : Function.Surjective f
  aff : Aff f
  rigid : ∀ a b, FanMotion.sq (f a-f b) = FanMotion.sq (a-b)

namespace Motion

variable (m : Motion) {h x y : ℝ} {B A : Set Point}

theorem inj : Function.Injective m.f := by
  intro a b he
  apply sub_eq_zero.mp
  rw [← sq_zero,← m.rigid,he,sub_self,sq_zero]

def comp (n : Motion) : Motion where
  f := m.f ∘ n.f
  onto := m.onto.comp n.onto
  aff := m.aff.comp n.aff
  rigid := by
    intro a b
    rw [Function.comp_apply,Function.comp_apply,m.rigid,n.rigid]

def shift (o : Point) : Motion where
  f a := a - o
  onto := fun b => ⟨b+o,add_sub_cancel_right _ _⟩
  aff := by
    intro p q u v he
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
  rigid := fun _ _ => by rw [sub_sub_sub_cancel_right]

def reverseY (k : ℝ) : Motion where
  f := mirror k
  onto := fun b => ⟨mirror k b,twice _ _⟩
  aff := fun _ _ _ _ he => Reversal.affine _ _ _ he
  rigid := mirror_sq k

def spin (a : ℝ) : Motion where
  f p := (proj a p,tangent a p)
  onto := by
    intro b
    exact ⟨frame a b.1 b.2,by simp [frame_proj,tangent_frame]⟩
  aff := by
    intro p q u v _
    exact Prod.ext (proj_linear _ _ _ _ _) (tangent_linear _ _ _ _ _)
  rigid := by
    intro p q
    change (proj a p-proj a q)^2+(tangent a p-tangent a q)^2 = _
    rw [← proj_sub,← tangent_sub,← sq_frame a,point_frame]

theorem shift_image (A : Set Point) (o : Point) : (shift o).f '' A = relative A o :=
  (relative_eq _ _).symm

def over (p : Space) : Space := (m.f p.1,p.2)

theorem over_lift (h : ℝ) (a : Point) : m.over (Solid.lift h a) = Solid.lift h (m.f a) := rfl

theorem over_aff : Aff m.over := fun p q u v e => Prod.ext (m.aff p.1 q.1 u v e) rfl

theorem over_sq (p q : Space) : square (m.over p-m.over q) = square (p-q) := by
  simp only [square,over,Prod.fst_sub,Prod.snd_sub,m.rigid]

theorem over_inj : Function.Injective m.over :=
  fun _ _ he => Prod.ext (m.inj (congrArg Prod.fst he)) (by have h := congrArg Prod.snd he; exact h)

theorem over_onto : Function.Surjective m.over := by
  intro p
  obtain ⟨a,ha⟩ := m.onto p.1
  exact ⟨(a,p.2),Prod.ext ha rfl⟩

theorem layer_image (A : Set Point) (h : ℝ) : m.over '' layer A h = layer (m.f '' A) h := by
  rw [layer,layer,image_image,image_image]; rfl

theorem hull_image (B A : Set Point) (h : ℝ) :
    m.over '' hull B A h = hull (m.f '' B) (m.f '' A) h := by
  rw [hull,hull,m.over_aff.join,m.layer_image,m.layer_image]

theorem hull_preimage (B A : Set Point) (h : ℝ) :
    m.over ⁻¹' hull (m.f '' B) (m.f '' A) h = hull B A h := by
  rw [← m.hull_image,preimage_image_eq _ m.over_inj]

theorem layer_preimage (A : Set Point) (h : ℝ) :
    m.over ⁻¹' layer (m.f '' A) h = layer A h := by
  rw [← m.layer_image,preimage_image_eq _ m.over_inj]

end Motion

end Prismatoid

end

/-! ## PrismatoidRotation -/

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

end

/-! ## PrismatoidNormalize -/

/-!
Maximize the bottom advantage among the genuine marked normals,
align that normal and translate the outgoing upper vertex to zero.
The resulting plan and change of coordinates are independent of h.
-/

noncomputable section

namespace Prismatoid.Footprint

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Motion Circular

variable {B A : Set Point} {x a : ℝ} {P : Footprint B} {Q : Footprint A}

structure Best (P : Footprint B) (Q : Footprint A) (a : ℝ) : Prop where
  mark : Marks.marked P.edges Q.edges a
  min : ∀ x, Marks.marked P.edges Q.edges x → score B A a ≤ score B A x

theorem best_exists (P : Footprint B) (Q : Footprint A) : ∃ a, Best P Q a := by
  obtain ⟨a,ha,hm⟩ := Marks.maximum_mark P.edges_nonempty Q.edges_nonempty
    (fun x => -score B A x)
  exact ⟨a,ha,fun x hx => neg_le_neg_iff.mp (hm x hx)⟩

theorem turn (P : Footprint A) : oneTurn P.edges := fun _ => P.edge_range

theorem Best.spun (h : Best P Q a) : Best (P.spun a) (Q.spun a) (2*π) := by
  have hr := P.edge_range h.mark.1
  have ha : a ∈ Icc 0 (2*π) := ⟨hr.1.le,hr.2⟩
  have hm := (mark_iff ha P.turn Q.turn hr).mpr h.mark
  rw [wrap_root,← P.spun_edges ha,← Q.spun_edges ha] at hm
  refine ⟨hm,?_⟩
  intro x hx
  rw [P.spun_edges ha,Q.spun_edges ha] at hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx.1
  rw [← wrap_root a,P.spun_score Q.toCapSet,P.spun_score Q.toCapSet]
  exact h.min y ((mark_iff ha P.turn Q.turn (P.edge_range hy)).mp hx)

theorem Best.bound (h : Best P Q (2*π)) (hx : Marks.marked (closed P.edges) (closed Q.edges) x) :
    score (relative B (Q.rightV 0)) (body Q.edges Q.len) 0 ≤
      score (relative B (Q.rightV 0)) (body Q.edges Q.len) x := by
  rw [Q.recovered,P.relative_score Q.toCapSet,P.relative_score Q.toCapSet]
  obtain ⟨hl,hr⟩ := (closed_ok P.cycle).range _ hx.1
  rcases hl.eq_or_lt with e | e
  · rw [e]
  rcases hr.eq_or_lt with f | f
  · rw [f,score_end]
  rw [← score_end B A]
  exact h.min _ (real_mark ⟨e,f⟩ hx)

def Best.chart (h : Best P Q (2*π)) : Chart where
  B := relative B (Q.rightV 0)
  t := closed P.edges
  base := P.as_base h.mark.1 _
  s := Q.edges
  ℓ := Q.len
  cap := Q.cycle
  guard := Or.inl Q.recovered_full
  best := fun _ => h.bound

theorem Best.marked_root (h : Best P Q (2*π)) : h.chart.MarkedRoot :=
  root_of_mark _ rfl h.mark

theorem Best.realize (h : Best P Q a) :
    ∃ (m : Motion) (c : Chart), m.f '' B = c.B ∧ m.f '' A = c.A ∧ Full c.A ∧ c.MarkedRoot := by
  let t := (Motion.shift ((Q.spun a).rightV 0)).comp (spin a)
  refine ⟨t,h.spun.chart,?_,?_,(Q.spun a).recovered_full,h.spun.marked_root⟩
  · change ((Motion.shift ((Q.spun a).rightV 0)).f ∘ (spin a).f) '' B = _
    rw [image_comp,shift_image]
    rfl
  · change ((Motion.shift ((Q.spun a).rightV 0)).f ∘ (spin a).f) '' A = _
    rw [image_comp,shift_image,← (Q.spun a).recovered]
    rfl

theorem normalize (P : Footprint B) (Q : Footprint A) :
    ∃ (m : Motion) (c : Chart), m.f '' B = c.B ∧ m.f '' A = c.A ∧ Full c.A ∧ Nonempty (Plan c) := by
  obtain ⟨_,h⟩ := P.best_exists Q
  obtain ⟨m,c,hb,ha,hf,hm⟩ := h.realize
  rcases c.plan hm hf with w | w
  · exact ⟨m,c,hb,ha,hf,w⟩
  · refine ⟨(reverseY c.k).comp m,c.flip,?_,?_,c.mirrored hf,w⟩
    · change ((reverseY c.k).f ∘ m.f) '' B = _
      rw [image_comp,hb,c.flip_B]
      rfl
    · change ((reverseY c.k).f ∘ m.f) '' A = _
      rw [image_comp,ha,c.flip_A]
      rfl

end Prismatoid.Footprint

end

/-! ## PrismatoidPeak -/

/-!
A facet is a proper exposed face not contained in a segment.
We maximize an arbitrary affine functional on the convex join by
comparing its maxima on the two generating sets.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions

variable {f : Space → ℝ} {S T K : Set Space} {p q a b : Space} {x y : ℝ}

def peak (K : Set Space) (f : Space → ℝ) :=
  {p ∈ K | ∀ q ∈ K, f q ≤ f p}

def Thin (S : Set Space) := ∃ p q : Space, S ⊆ segment ℝ p q

def Facet (K S : Set Space) := ¬Thin S ∧ S ≠ K ∧ ∃ f, Aff f ∧ S = peak K f

theorem peak_subset (K : Set Space) (f : Space → ℝ) : peak K f ⊆ K := fun _ h => h.1

theorem peak_iff (hp : p ∈ peak S f) : q ∈ peak S f ↔ q ∈ S ∧ f q = f p := by
  constructor
  · exact fun hq => ⟨hq.1,(hp.2 _ hq.1).antisymm (hq.2 _ hp.1)⟩
  · exact fun hq => ⟨hq.1,fun _ h => (hp.2 _ h).trans_eq hq.2.symm⟩

theorem peak_value (hp : p ∈ peak S f) (hq : q ∈ peak S f) : f p = f q :=
  (peak_iff hq).mp hp |>.2

theorem segment_bound (hf : Aff f) (ha : f a ≤ x) (hb : f b ≤ x)
    (hp : p ∈ segment ℝ a b) : f p ≤ x := by
  obtain ⟨u,v,hu,hv,e,rfl⟩ := hp
  rw [hf _ _ _ _ e,smul_eq_mul,smul_eq_mul]
  linarith only [congrArg (fun t => t*x) e,mul_le_mul_of_nonneg_left ha hu,
    mul_le_mul_of_nonneg_left hb hv]

theorem peak_join (hf : Aff f) (ha : a ∈ peak S f) (hb : b ∈ peak T f) (hle : f b ≤ f a) :
    a ∈ peak (convexJoin ℝ S T) f := by
  refine ⟨subset_convexJoin_left ⟨b,hb.1⟩ ha.1,?_⟩
  intro p hp
  obtain ⟨c,hc,d,hd,he⟩ := mem_convexJoin.mp hp
  exact segment_bound hf (ha.2 _ hc) ((hb.2 _ hd).trans hle) he

theorem peak_strict (hf : Aff f) (ha : a ∈ peak S f) (hb : b ∈ peak T f) (hlt : f b < f a) :
    peak (convexJoin ℝ S T) f = peak S f := by
  ext p
  rw [peak_iff (peak_join hf ha hb hlt.le),peak_iff ha]
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨?_,he⟩
    obtain ⟨c,hc,d,hd,u,v,hu,hv,e,rfl⟩ := mem_convexJoin.mp hp
    rcases hv.eq_or_lt with k | k
    · rw [← k,show u = 1 by linarith,zero_smul,one_smul,add_zero]
      exact hc
    · rw [hf _ _ _ _ e,smul_eq_mul,smul_eq_mul] at he
      linarith only [he,congrArg (fun t => t*f a) e,
        mul_le_mul_of_nonneg_left (ha.2 _ hc) hu,
        mul_lt_mul_of_pos_left ((hb.2 _ hd).trans_lt hlt) k]
  · exact fun h => ⟨subset_convexJoin_left ⟨b,hb.1⟩ h.1,h.2⟩

theorem peak_tie (hf : Aff f) (ha : a ∈ peak S f) (hb : b ∈ peak T f) (ht : f a = f b) :
    peak (convexJoin ℝ S T) f = convexJoin ℝ (peak S f) (peak T f) := by
  ext p
  rw [peak_iff (peak_join hf ha hb ht.ge)]
  constructor
  · rintro ⟨hp,he⟩
    obtain ⟨c,hc,d,hd,u,v,hu,hv,e,rfl⟩ := mem_convexJoin.mp hp
    rcases hu.eq_or_lt with k | k
    · rw [← k,show v = 1 by linarith,zero_smul,one_smul,zero_add] at he ⊢
      exact subset_convexJoin_right ⟨a,ha⟩ ((peak_iff hb).mpr ⟨hd,he.trans ht⟩)
    rcases hv.eq_or_lt with l | l
    · rw [← l,show u = 1 by linarith,zero_smul,one_smul,add_zero] at he ⊢
      exact subset_convexJoin_left ⟨b,hb⟩ ((peak_iff ha).mpr ⟨hc,he⟩)
    rw [hf _ _ _ _ e,smul_eq_mul,smul_eq_mul] at he
    have hu' := mul_le_mul_of_nonneg_left (ha.2 _ hc) hu
    have hv' := mul_le_mul_of_nonneg_left ((hb.2 _ hd).trans_eq ht.symm) hv
    have hx : u*f a + v*f a = f a := by rw [← add_mul,e,one_mul]
    have h₁ : f c = f a := mul_left_cancel₀ k.ne'
      (by linarith only [hu',hv',he,hx] : u*f c = u*f a)
    have h₂ : f d = f a := mul_left_cancel₀ l.ne'
      (by linarith only [hu',hv',he,hx] : v*f d = v*f a)
    exact mem_convexJoin.mpr ⟨c,(peak_iff ha).mpr ⟨hc,h₁⟩,d,
      (peak_iff hb).mpr ⟨hd,h₂.trans ht⟩,u,v,hu,hv,e,rfl⟩
  · intro hp
    obtain ⟨c,hc,d,hd,hs⟩ := mem_convexJoin.mp hp
    refine ⟨mem_convexJoin.mpr ⟨_,hc.1,_,hd.1,hs⟩,?_⟩
    obtain ⟨u,v,_,_,e,rfl⟩ := hs
    rw [hf _ _ _ _ e,peak_value hc ha,peak_value hd hb,← ht,← add_smul,e,one_smul]

theorem Aff.additive (hf : Aff f) (p q : Space) : f (p+q) = f p + f q - f 0 := by
  have h := hf p q (1/2) (1/2) (by norm_num)
  rw [← smul_add] at h
  have ht := hf (p+q) 0 (1/2) (1/2) (by norm_num)
  rw [smul_zero,add_zero,h] at ht
  simp only [smul_eq_mul] at ht
  linarith

theorem Aff.scaling (hf : Aff f) (p : Space) (t : ℝ) :
    f (t • p) = t*f p + (1-t)*f 0 := by
  simpa only [smul_zero,add_zero,smul_eq_mul] using hf p 0 t (1-t) (by ring)

theorem Aff.layers (hf : Aff f) :
    ∃ (n : Point) (k c : ℝ), ∀ (p : Point) (z : ℝ), f (lift z p) = dot n p + k*z + c := by
  let a : Space := ((1,0),0)
  let b : Space := ((0,1),0)
  let d : Space := ((0,0),1)
  refine ⟨(f a-f 0,f b-f 0),f d-f 0,f 0,?_⟩
  intro p z
  have he : lift z p = p.1 • a + p.2 • b + z • d := by ext <;> simp [lift,a,b,d]
  rw [he,hf.additive,hf.additive,hf.scaling,hf.scaling,hf.scaling]
  simp only [dot]
  ring

end Prismatoid.Solid

end

/-! ## PrismatoidDimension -/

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

end

/-! ## PrismatoidClassify -/

/-!
Classify all supporting planes of the hull. The functional may be
constant on the horizontal planes. Otherwise both layers expose
their maxima at the same unit normal.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions

variable {B A : Set Point} {f : Space → ℝ} {x h z r : ℝ} {a b : Point}
  {g : ℝ → ℝ} {S : Set Space}

theorem constant_peak (hf : ∀ p z, f (lift z p) = g z) (A : Set Point) (z : ℝ) :
    peak (layer A z) f = layer A z := by
  apply Set.Subset.antisymm (peak_subset _ _)
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨⟨a,ha,rfl⟩,?_⟩
  rintro _ ⟨b,_,rfl⟩
  rw [hf,hf]

theorem planar_peak (hf : ∀ p z, f (lift z p) = r*proj x p + g z) (hr : 0 < r)
    (A : Set Point) (z : ℝ) : peak (layer A z) f = layer (exposed A x) z := by
  ext p
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,he⟩
    refine ⟨a,⟨ha,?_⟩,rfl⟩
    intro b hb
    have h := he (lift z b) ⟨b,hb,rfl⟩
    rwa [hf,hf,add_le_add_iff_right,mul_le_mul_iff_right₀ hr] at h
  · rintro ⟨a,ha,rfl⟩
    refine ⟨⟨a,ha.1,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    rw [hf,hf,add_le_add_iff_right,mul_le_mul_iff_right₀ hr]
    exact ha.2 _ hb

theorem peak_cap_cases (hf : Aff f) (he : ∀ p z, f (lift z p) = g z)
    (hb : B.Nonempty) (ha : A.Nonempty) (h : ℝ) :
    peak (hull B A h) f = layer B 0 ∨ peak (hull B A h) f = layer A h ∨
      peak (hull B A h) f = hull B A h := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨a,ha⟩ := ha
  have hb' : lift 0 b ∈ peak (layer B 0) f := by rw [constant_peak he]; exact ⟨_,hb,rfl⟩
  have ha' : lift h a ∈ peak (layer A h) f := by rw [constant_peak he]; exact ⟨_,ha,rfl⟩
  unfold hull
  rcases lt_trichotomy (f (lift h a)) (f (lift 0 b)) with ht | ht | ht
  · exact Or.inl ((peak_strict hf hb' ha' ht).trans (constant_peak he _ _))
  · right; right
    rw [peak_tie hf hb' ha' ht.symm,constant_peak he,constant_peak he]
  · right; left
    rw [convexJoin_comm,peak_strict hf ha' hb' ht,constant_peak he]

theorem peak_side_cases (hf : Aff f) (he : ∀ p z, f (lift z p) = r*proj x p + g z)
    (hr : 0 < r) (hb : Supports B x b) (ha : Supports A x a) (h : ℝ) :
    peak (hull B A h) f = layer (exposed B x) 0 ∨
      peak (hull B A h) f = wall B A h x ∨ peak (hull B A h) f = layer (exposed A x) h := by
  have hb' : lift 0 b ∈ peak (layer B 0) f := by rw [planar_peak he hr]; exact ⟨_,hb,rfl⟩
  have ha' : lift h a ∈ peak (layer A h) f := by rw [planar_peak he hr]; exact ⟨_,ha,rfl⟩
  unfold hull
  rcases lt_trichotomy (f (lift h a)) (f (lift 0 b)) with ht | ht | ht
  · exact Or.inl ((peak_strict hf hb' ha' ht).trans (planar_peak he hr _ _))
  · right; left
    rw [peak_tie hf hb' ha' ht.symm,planar_peak he hr,planar_peak he hr]
    rfl
  · right; right
    rw [convexJoin_comm,peak_strict hf ha' hb' ht,planar_peak he hr]

def directions (A : Set Point) := ∀ x ∈ Ioc 0 (2*π),
  ∃ a b, Incoming A x a ∧ Outgoing A x b

theorem facet_cases (hb : directions B) (ha : directions A) (hc : Convex ℝ B) (hd : Convex ℝ A)
    (hS : Facet (hull B A h) S) :
    S = layer B 0 ∨ S = layer A h ∨ ∃ x ∈ Ioc 0 (2*π), S = wall B A h x := by
  obtain ⟨ht,hp,f,hf,rfl⟩ := hS
  obtain ⟨n,k,c,he⟩ := hf.layers
  let g (z : ℝ) := k*z+c
  by_cases hn : n = 0
  · have h₀ : ∀ p z, f (lift z p) = g z := fun p z => by simp [he,hn,dot,g]
    obtain ⟨_,_,hb,_⟩ := hb _ ⟨two_pi_pos,le_rfl⟩
    obtain ⟨_,_,ha,_⟩ := ha _ ⟨two_pi_pos,le_rfl⟩
    rcases peak_cap_cases hf h₀ ⟨_,hb.1.1⟩ ⟨_,ha.1.1⟩ h with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    exact (hp he).elim
  obtain ⟨x,hx,r,hr,rfl⟩ := polar_exists hn
  have h₁ : ∀ p z, f (lift z p) = r*proj x p + g z := by
    intro p z
    rw [he,dot_proj,add_assoc]
  obtain ⟨b,b',hb,hb'⟩ := hb x hx
  obtain ⟨a,a',ha,ha'⟩ := ha x hx
  rcases peak_side_cases hf h₁ hr hb.1 ha.1 h with hs | hs | hs
  · exact (ht (hs.symm ▸ thin_exposed hc hb hb' 0)).elim
  · exact Or.inr (Or.inr ⟨_,hx,hs⟩)
  · exact (ht (hs.symm ▸ thin_exposed hd ha ha' h)).elim

end Prismatoid.Solid

end

/-! ## PrismatoidFacets -/

/-!
Explicit exposing functionals for both caps and all genuine side
faces. A two-dimensional side face determines its angular normal
uniquely from its intersection with at least one cap.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions

variable {B A : Set Point} {h x y k : ℝ} {a b : Point}

theorem in_low (hb : b ∈ B) (ha : A.Nonempty) (h : ℝ) :
    lift 0 b ∈ hull B A h := subset_convexJoin_left (ha.image _) ⟨_,hb,rfl⟩

theorem in_high (hb : B.Nonempty) (ha : a ∈ A) (h : ℝ) :
    lift h a ∈ hull B A h := subset_convexJoin_right (hb.image _) ⟨_,ha,rfl⟩

theorem base_facet (hh : 0 < h) (hb : Full B) (ha : A.Nonempty) :
    Facet (hull B A h) (layer B 0) := by
  obtain ⟨b,hb',_⟩ := hb 0
  obtain ⟨a,ha⟩ := ha
  refine ⟨not_thin_layer hb _,?_,fun p => -p.2,?_,?_⟩
  · intro he
    have hx := in_high ⟨_,hb'⟩ ha h
    rw [← he] at hx
    exact hh.ne' (layer_mem.mp hx).2
  · intro p q u v _
    simp [add_comm]
  · let f (p : Space) := -p.2
    have hf : Aff f := by intro p q u v _; simp [f,add_comm]
    have he : ∀ p z, f (lift z p) = -z := fun _ _ => rfl
    have hl : lift 0 b ∈ peak (layer B 0) f := by
      rw [constant_peak (g := fun z => -z) he]
      exact ⟨_,hb',rfl⟩
    have ht : lift h a ∈ peak (layer A h) f := by
      rw [constant_peak (g := fun z => -z) he]
      exact ⟨_,ha,rfl⟩
    exact ((peak_strict hf hl ht (neg_lt_neg hh)).trans
      (constant_peak (g := fun z => -z) he _ _)).symm

theorem lid_facet (hh : 0 < h) (hb : B.Nonempty) (ha : Full A) :
    Facet (hull B A h) (layer A h) := by
  obtain ⟨a,ha',_⟩ := ha 0
  obtain ⟨b,hb⟩ := hb
  refine ⟨not_thin_layer ha _,?_,Prod.snd,?_,?_⟩
  · intro he
    have hx := in_low hb ⟨_,ha'⟩ h
    rw [← he] at hx
    exact hh.ne (layer_mem.mp hx).2
  · exact fun _ _ _ _ _ => rfl
  · have hf : Aff (Prod.snd : Space → ℝ) := fun _ _ _ _ _ => rfl
    have he : ∀ p z, (lift z p).2 = id z := fun _ _ => rfl
    have hl : lift 0 b ∈ peak (layer B 0) Prod.snd := by
      rw [constant_peak he]; exact ⟨_,hb,rfl⟩
    have ht : lift h a ∈ peak (layer A h) Prod.snd := by
      rw [constant_peak he]; exact ⟨_,ha',rfl⟩
    rw [hull,convexJoin_comm]
    exact ((peak_strict hf ht hl hh).trans (constant_peak he _ _)).symm

def slope (x k : ℝ) (p : Space) := proj x p.1 + k*p.2

theorem slope_aff (x k : ℝ) : Aff (slope x k) := by
  intro p q u v _
  simp only [slope,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    proj_linear,smul_eq_mul]
  ring

theorem slope_peak (A : Set Point) (x k z : ℝ) :
    peak (layer A z) (slope x k) = layer (exposed A x) z :=
  planar_peak (r := 1) (g := fun t => k*t) (fun _ _ => by rw [one_mul]; rfl) zero_lt_one _ _

theorem wall_facet (hh : 0 < h) (hf : Full B) (hb : Supports B x b) (ha : Supports A x a)
    (ht : ¬Thin (wall B A h x)) : Facet (hull B A h) (wall B A h x) := by
  let k := (proj x b-proj x a)/h
  refine ⟨ht,?_,slope x k,slope_aff _ _,?_⟩
  · intro he
    obtain ⟨d,hd,e,he',ht⟩ := hf x
    have hw := in_low hd ⟨_,ha.1⟩ h
    rw [← he] at hw
    exact ht.not_ge ((wall_base hh hw rfl).2 _ he')
  · have hl : lift 0 b ∈ peak (layer B 0) (slope x k) := by
      rw [slope_peak]; exact ⟨_,hb,rfl⟩
    have hu : lift h a ∈ peak (layer A h) (slope x k) := by
      rw [slope_peak]; exact ⟨_,ha,rfl⟩
    have he : slope x k (lift 0 b) = slope x k (lift h a) := by
      simp [slope,lift,k,div_mul_cancel₀ _ hh.ne']
    rw [hull,peak_tie (slope_aff _ _) hl hu he,slope_peak,slope_peak]
    rfl

theorem common_normal (hf : Full B) (hw : Supports B x b) (hw' : Supports B y b)
    (he : Edge A x)
    (hm : ∀ p, Supports A x p → Supports A y p) : normal x = normal y := by
  obtain ⟨a,b,ha,hb,ht⟩ := he.endpoints
  have ha' := hm _ ha.1
  have hb' := hm _ hb.1
  have h₁ := (ha.1.2 _ hb.1.1).antisymm (hb.1.2 _ ha.1.1)
  have h₂ := (ha'.2 _ hb'.1).antisymm (hb'.2 _ ha'.1)
  rw [proj_rotate y x b,proj_rotate y x a,h₁,add_right_inj] at h₂
  have hs : sin (y-x) = 0 := (mul_eq_zero.mp
    (show (tangent x b-tangent x a)*sin (y-x) = 0 by rw [sub_mul,h₂,sub_self])).resolve_left
      (sub_pos.mpr ht).ne'
  have hc : cos (y-x) = 1 ∨ cos (y-x) = -1 := by
    have h := sin_sq_add_cos_sq (y-x)
    rw [hs] at h
    rcases mul_eq_zero.mp (show (cos (y-x)-1)*(cos (y-x)+1) = 0 by linarith) with k | k
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hc with h | h
  · exact normal_cos h
  · have neg (p : Point) : proj y p = -proj x p := by rw [proj_rotate y x p,hs,h]; ring
    obtain ⟨u,hu,v,hv,hlt⟩ := hf x
    have h' := hw'.2 _ hu
    rw [neg,neg] at h'
    linarith [hw.2 _ hv]

theorem edge_normal (hf : Full A) (he : Edge A x)
    (hm : ∀ p, Supports A x p → Supports A y p) : normal x = normal y := by
  obtain ⟨p,_,hp,_⟩ := he.endpoints
  exact common_normal hf hp.1 (hm p hp.1) he hm

theorem same_wall_low (hh : 0 < h) (hf : Full B) (he : Edge B x) (ha : Supports A x a)
    (hm : wall B A h x ⊆ wall B A h y) : normal x = normal y :=
  edge_normal hf he fun _ hb => wall_base hh (hm (wall_low hb ha h)) rfl

theorem same_wall_high (hh : 0 < h) (hf : Full B) (he : Edge A x) (hb : Supports B x b)
    (hm : wall B A h x ⊆ wall B A h y) : normal x = normal y := by
  obtain ⟨_,_,ha,_⟩ := he.endpoints
  exact common_normal hf hb (wall_base hh (hm (wall_low hb ha.1 h)) rfl) he
    fun _ ha => wall_top hh (hm (wall_high hb ha h)) rfl

end Prismatoid.Solid

end

/-! ## PrismatoidLabels -/

/-!
The labels used by the tree correspond bijectively to the facets
of the physical hull at every positive height. Each side normal
is represented once on the half-open angular interval.
-/

noncomputable section

namespace Prismatoid.Chart

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Assembly

variable (c : Chart) {x y h : ℝ} {i j : FaceId} {S : Set Space}

def event (x : ℝ) := x ∈ Ioc 0 (2*π) ∧ (x ∈ c.t ∨ x ∈ c.s)
def label (x : ℝ) := if x ∈ c.t then FaceId.bottom (normal x) else FaceId.upper x

theorem base_only (hx : x ∈ Ioc 0 (2*π)) (hn : x ∉ c.t) :
    ∃ b, ∀ p, Supports c.B x p ↔ p = b := by
  have ht := hx.2.lt_of_ne fun e => hn (e.symm ▸ c.base.list.stop)
  obtain ⟨L,R,hg,h⟩ := c.base.list.pair ⟨hx.1,ht⟩ hn
  obtain ⟨b,hb⟩ := c.base.pivot _ _ hg
  exact ⟨_,hb.inside x h⟩

theorem upper_only (hx : x ∈ Ioc 0 (2*π)) (hn : x ∉ c.s) :
    ∀ p, Supports c.A x p ↔ p = before c.s c.ℓ x := by
  intro p
  exact ⟨fun hp => c.cap.unique hx hn hp,fun he => he.symm ▸ (c.cap.incoming hx).1⟩

theorem base_directions : directions c.B := by
  intro x hx
  by_cases he : x ∈ c.t
  · obtain ⟨_,_,hb,hb',_⟩ := (c.base.edge x he).endpoints
    exact ⟨_,_,hb,hb'⟩
  obtain ⟨b,hb⟩ := c.base_only hx he
  have hw := (hb b).mpr rfl
  exact ⟨b,b,⟨hw,fun p hp => by rw [(hb _).mp hp]⟩,⟨hw,fun p hp => by rw [(hb _).mp hp]⟩⟩

theorem upper_directions : directions c.A := by
  intro x hx
  refine ⟨_,afterVertex c.s c.ℓ x,c.cap.incoming hx,?_⟩
  rcases hx.2.eq_or_lt with e | e
  · rw [e]; exact c.cap.outgoing_seam
  · exact c.cap.outgoing ⟨hx.1.le,e⟩

theorem wall_event (hh : 0 < h) (hx : x ∈ Ioc 0 (2*π)) :
    Facet (hull c.B c.A h) (wall c.B c.A h x) ↔ c.event x := by
  constructor
  · intro hf
    refine ⟨hx,?_⟩
    by_contra! hn
    obtain ⟨b,hb⟩ := c.base_only hx hn.1
    apply hf.1
    rw [single_wall hb (c.upper_only hx hn.2)]
    exact thin_segment _ _
  · intro he
    obtain ⟨b,hb⟩ := c.base_pt x
    obtain ⟨a,ha⟩ := c.upper_pt x
    apply wall_facet hh c.base.full hb ha
    rcases he.2 with hl | hr
    · exact thick_wall_low hh (c.base.edge x hl) ha
    · exact thick_wall_high hh (cycle_edge c.cap hr) hb

theorem genuine (he : c.event x) : c.valid (c.label x) := by
  rw [label]
  split
  · rename_i hx; exact ⟨x,hx,rfl⟩
  · rename_i hx; exact ⟨he.2.resolve_left hx,hx⟩

theorem label_source (h x : ℝ) : c.source h (c.label x) = wall c.B c.A h x := by
  rw [label]
  split
  · rename_i hx; exact c.source_bottom h hx
  · rfl

theorem label_cases (hi : c.valid i) :
    i = .base ∨ i = .lid ∨ ∃ x, c.event x ∧ i = c.label x := by
  cases i with
  | base => exact Or.inl rfl
  | lid => exact Or.inr (Or.inl rfl)
  | upper x =>
    refine Or.inr (Or.inr ⟨x,⟨Reversal.full c.cap hi.1,Or.inr hi.1⟩,?_⟩)
    rw [label,ite_eq_right hi.2]
  | bottom n =>
    obtain ⟨x,hx,rfl⟩ := hi
    obtain ⟨hl,hr⟩ := c.base.list.range x hx
    right; right
    rcases hl.eq_or_lt with e | e
    · refine ⟨2*π,⟨⟨two_pi_pos,le_rfl⟩,Or.inl c.base.list.stop⟩,?_⟩
      rw [label,ite_eq_left c.base.list.stop,normal_end,e]
    · exact ⟨x,⟨⟨e,hr⟩,Or.inl hx⟩,by rw [label,ite_eq_left hx]⟩

theorem facet_of_present (hh : 0 < h) (hi : c.valid i) (ha : i = .lid → Full c.A) :
    Facet (hull c.B c.A h) (c.source h i) := by
  rcases c.label_cases hi with rfl | rfl | ⟨x,hx,rfl⟩
  · exact base_facet hh c.base.full ⟨_,c.start_A.1⟩
  · exact lid_facet hh c.base.exists_pt (ha rfl)
  rw [c.label_source]
  exact (c.wall_event hh hx.1).mpr hx

theorem facet_of_valid (hh : 0 < h) (ha : Full c.A) (hi : c.valid i) :
    Facet (hull c.B c.A h) (c.source h i) := c.facet_of_present hh hi (fun _ => ha)

theorem enumerate (hh : 0 < h) (hf : Facet (hull c.B c.A h) S) :
    ∃ i, c.valid i ∧ c.source h i = S := by
  rcases facet_cases c.base_directions c.upper_directions c.base.convex (Polygon.convex _ _) hf
    with rfl | rfl | ⟨x,hx,rfl⟩
  · exact ⟨.base,trivial,rfl⟩
  · exact ⟨.lid,trivial,rfl⟩
  · exact ⟨_,c.genuine ((c.wall_event hh hx).mp hf),c.label_source _ _⟩

theorem distinct_caps (hh : 0 < h) : layer c.B 0 ≠ layer c.A h := by
  intro he
  have ht : Solid.lift h 0 ∈ layer c.B 0 := he.symm ▸ (show Solid.lift h 0 ∈ layer c.A h from
    ⟨_,c.start_A.1,rfl⟩)
  exact hh.ne' (layer_mem.mp ht).2

theorem distinct_low (hh : 0 < h) (x : ℝ) : wall c.B c.A h x ≠ layer c.B 0 := by
  intro he
  obtain ⟨_,hb⟩ := c.base_pt x
  obtain ⟨_,ha⟩ := c.upper_pt x
  have hp := wall_high hb ha h
  rw [he] at hp
  exact hh.ne' (layer_mem.mp hp).2

theorem distinct_high (hh : 0 < h) (x : ℝ) : wall c.B c.A h x ≠ layer c.A h := by
  intro he
  obtain ⟨_,hb⟩ := c.base_pt x
  obtain ⟨_,ha⟩ := c.upper_pt x
  have hp := wall_low hb ha h
  rw [he] at hp
  exact hh.ne (layer_mem.mp hp).2

theorem wall_unique (hh : 0 < h) (hx : c.event x) (hy : c.event y)
    (he : wall c.B c.A h x = wall c.B c.A h y) : x = y := by
  have hn : normal x = normal y := by
    rcases hx.2 with h₁ | h₁
    · obtain ⟨_,ha⟩ := c.upper_pt x
      exact same_wall_low hh c.base.full (c.base.edge _ h₁) ha he.subset
    · obtain ⟨_,hb⟩ := c.base_pt x
      exact same_wall_high hh c.base.full (cycle_edge c.cap h₁) hb he.subset
  exact normal_unique hn (by linarith [hx.1.1,hy.1.2]) (by linarith [hx.1.2,hy.1.1])

theorem injective (hh : 0 < h) (hi : c.valid i) (hj : c.valid j)
    (he : c.source h i = c.source h j) : i = j := by
  rcases c.label_cases hi with rfl | rfl | ⟨x,hx,rfl⟩ <;>
    rcases c.label_cases hj with rfl | rfl | ⟨y,hy,rfl⟩
  · rfl
  · exact (c.distinct_caps hh he).elim
  · rw [c.label_source] at he; exact (c.distinct_low hh y he.symm).elim
  · exact (c.distinct_caps hh he.symm).elim
  · rfl
  · rw [c.label_source] at he; exact (c.distinct_high hh y he.symm).elim
  · rw [c.label_source] at he; exact (c.distinct_low hh x he).elim
  · rw [c.label_source] at he; exact (c.distinct_high hh x he).elim
  · rw [c.label_source,c.label_source] at he
    rw [c.wall_unique hh hx hy he]

theorem facet_iff (hh : 0 < h) (ha : Full c.A) :
    Facet (hull c.B c.A h) S ↔ ∃! i, c.valid i ∧ c.source h i = S := by
  constructor
  · intro hf
    obtain ⟨i,hi,rfl⟩ := c.enumerate hh hf
    exact ⟨_,⟨hi,rfl⟩,fun _ h => c.injective hh h.1 hi h.2⟩
  · rintro ⟨i,⟨hi,rfl⟩,_⟩
    exact c.facet_of_valid hh ha hi

end Prismatoid.Chart

end

/-! ## PrismatoidCapTree -/

/-!
The retained tree keeps every actual edge of the prescribed base.
The other cap has one neighbor and its path from the root contains
one or two lateral faces. These conditions use only 3D incidence.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

namespace Solid

variable {I : Type*}

structure Catalog (K : Set Space) (valid : I → Prop) (V : I → Set Space) : Prop where
  facets : ∀ ⦃i⦄, valid i → Facet K (V i)
  covers : ∀ S, Facet K S → ∃! i, valid i ∧ V i = S

structure CapTree (valid : I → Prop) (R : I → I → Prop) (base lid : I) : Prop
    extends Tree valid R base where
  lid_valid : valid lid
  different : base ≠ lid
  one_hinge : ∃! i, R i lid ∨ R lid i
  short : ∃ i, R i lid ∧ (R base i ∨ ∃ j, R base j ∧ R j i)

structure PetalNet (B A : Set Point) (h : ℝ) (valid : I → Prop) (V : I → Set Space)
    (R : I → I → Prop) (base lid : I) (F : I → Space → Point) : Prop where
  catalog : Catalog (hull B A h) valid V
  lower : V base = layer B 0
  upper : V lid = layer A h
  kept : ∀ ⦃i⦄, valid i → (R base i ↔ EdgeSegment (V i ∩ V base))
  embedded : Embedded valid V R F

theorem edge_not_subsingleton {S : Set Space} (he : EdgeSegment S) : ¬S.Subsingleton := by
  obtain ⟨p,q,hn,rfl⟩ := he
  exact fun hs => hn (hs (left_mem_segment _ _ _) (right_mem_segment _ _ _))

end Solid

namespace Plan

variable {c : Chart} {w : Plan c} {h x : ℝ} {i j : FaceId} {S : Patch}

theorem Retain.not_lid (e : w.Retain i j S) : j ≠ .lid := by
  cases e with
  | cap => unfold socket; split <;> simp
  | _ => simp

theorem one_cap_hinge (w : Plan c) : ∃! i, w.parent i .lid ∨ w.parent .lid i := by
  refine ⟨w.socket,Or.inl ⟨_,.cap⟩,?_⟩
  rintro i (h | ⟨_,h⟩)
  · exact (w.unique_parent (i := .lid) trivial (by intro e; cases e)).unique h ⟨_,.cap⟩
  · exact (h.not_lid rfl).elim

theorem cap_path (w : Plan c) :
    w.parent .base w.socket ∨ ∃ j, w.parent .base j ∧ w.parent j w.socket := by
  rw [socket]
  split
  · rename_i he
    obtain ⟨u,hl⟩ := w.leading_wing he
    have h := Retain.start u _ (u.leads_takes hl) (u.first_hinge hl)
    rw [(u.leading_frame hl).2,id_eq] at h
    exact Or.inr ⟨_,⟨_,.bottom _ u.anchor_mem⟩,⟨_,h⟩⟩
  · exact Or.inl ⟨_,.bottom _ c.base.list.start⟩

theorem cap_tree (w : Plan c) : CapTree c.valid w.parent .base .lid :=
  ⟨w.tree,trivial,(by intro e; cases e),w.one_cap_hinge,_,⟨_,.cap⟩,w.cap_path⟩

theorem keeps (w : Plan c) (hh : 0 < h) (hf : Full c.A) (hi : c.valid i) :
    w.parent .base i ↔ EdgeSegment (c.source h i ∩ c.source h .base) := by
  constructor
  · exact fun e => ((w.embedded hh hf).uncut e).1
  intro he
  cases i with
  | base =>
    rw [inter_self] at he
    exact (not_thin_layer c.base.full _ (edge_thin he)).elim
  | lid =>
    exfalso
    apply edge_not_subsingleton he
    intro p hp _ _
    exact (hh.ne (((layer_mem.mp hp.2).2).symm.trans (layer_mem.mp hp.1).2)).elim
  | bottom n =>
    obtain ⟨x,hx,rfl⟩ := hi
    exact ⟨_,.bottom x hx⟩
  | upper x =>
    obtain ⟨a,ha⟩ := c.upper_pt x
    obtain ⟨b,hb⟩ := c.base_only (Reversal.full c.cap hi.1) hi.2
    have ht : exposed c.B x = {b} := Set.ext (fun p => hb p)
    change EdgeSegment (wall c.B c.A h x ∩ layer c.B 0) at he
    rw [lower_edge hh ha,ht,layer,image_singleton] at he
    exact (edge_not_subsingleton he (subsingleton_singleton)).elim

theorem net (w : Plan c) (hh : 0 < h) (hf : Full c.A) :
    PetalNet c.B c.A h c.valid (c.source h) w.parent .base .lid (w.placeMap h) :=
  ⟨⟨fun _ => c.facet_of_valid hh hf,fun _ => (c.facet_iff hh hf).mp⟩,rfl,rfl,
    fun _ => w.keeps hh hf,w.embedded hh hf⟩

end Plan

end Prismatoid

end

/-! ## PrismatoidTransport -/

/-!
Change of coordinates for the physical net. Incidences, affine
isometries and the exact equivalence relation on all face points
are transported to the input coordinates.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

namespace Solid

variable {f : Space → Space} {S K : Set Space}

theorem Thin.image (h : Thin S) (hf : Aff f) : Thin (f '' S) := by
  obtain ⟨p,q,h⟩ := h
  exact ⟨f p,f q,by rw [← hf.segment]; exact image_mono h⟩

theorem EdgeSegment.image (h : EdgeSegment S) (hf : Aff f) (hi : Function.Injective f) :
    EdgeSegment (f '' S) := by
  obtain ⟨p,q,hn,rfl⟩ := h
  exact ⟨_,_,mt (@hi p q) hn,hf.segment _ _⟩

theorem edge_preimage (hf : Aff f) (hi : Function.Injective f) (ho : Function.Surjective f) :
    EdgeSegment (f ⁻¹' S) ↔ EdgeSegment S := by
  constructor
  · intro h
    simpa only [image_preimage_eq _ ho] using h.image hf hi
  · rintro ⟨p,q,hn,rfl⟩
    obtain ⟨p,rfl⟩ := ho p
    obtain ⟨q,rfl⟩ := ho q
    rw [← hf.segment,preimage_image_eq _ hi]
    exact ⟨_,_,fun e => hn (congrArg f e),rfl⟩

theorem peak_preimage (ho : Function.Surjective f) (K : Set Space) (g : Space → ℝ) :
    f ⁻¹' peak K g = peak (f ⁻¹' K) (g ∘ f) := by
  ext p
  constructor
  · exact fun h => ⟨h.1,fun _ hq => h.2 _ hq⟩
  · rintro ⟨h,h'⟩
    refine ⟨h,fun q hq => ?_⟩
    obtain ⟨b,rfl⟩ := ho q
    exact h' b hq

theorem Facet.pull (h : Facet K S) (hf : Aff f) (ho : Function.Surjective f) :
    Facet (f ⁻¹' K) (f ⁻¹' S) := by
  obtain ⟨hn,he,g,hg,rfl⟩ := h
  refine ⟨?_,fun h => he (Set.preimage_injective.mpr ho h),g ∘ f,hg.comp hf,peak_preimage ho _ _⟩
  intro ht
  exact hn (by simpa only [image_preimage_eq _ ho] using ht.image hf)

theorem facet_preimage (hf : Aff f) (hi : Function.Injective f) (ho : Function.Surjective f) :
    Facet (f ⁻¹' K) (f ⁻¹' S) ↔ Facet K S := by
  refine ⟨fun h => ?_,fun h => h.pull hf ho⟩
  have hl := Function.leftInverse_invFun hi
  have hr := Function.rightInverse_invFun ho
  have h' := h.pull (hf.inverse hl hr) hl.surjective
  have he (T : Set Space) : Function.invFun f ⁻¹' (f ⁻¹' T) = T := by
    ext p
    rw [mem_preimage,mem_preimage,hr p]
  rwa [he,he] at h'

variable {I : Type*} {i j : I} {valid : I → Prop} {R : I → I → Prop} {V : I → Set Space}
  {F : I → Space → Point}

theorem Catalog.pull (h : Catalog K valid V) (hf : Aff f) (hi : Function.Injective f)
    (ho : Function.Surjective f) :
    Catalog (f ⁻¹' K) valid (fun i => f ⁻¹' V i) := by
  refine ⟨fun _ hv => (h.facets hv).pull hf ho,?_⟩
  intro S hS
  have ht : Facet K (f '' S) := by
    rw [← facet_preimage hf hi ho,preimage_image_eq _ hi]
    exact hS
  obtain ⟨i,⟨hv,he⟩,hu⟩ := h.covers _ ht
  refine ⟨i,⟨hv,by rw [he,preimage_image_eq _ hi]⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  apply hu
  exact ⟨hj,by rw [← hj',image_preimage_eq _ ho]⟩

theorem linked_preimage (f : Space → Space) (p : Space) :
    Linked (fun i => f ⁻¹' V i) R p i j ↔ Linked V R (f p) i j := Iff.rfl

end Solid

namespace Motion

variable {I : Type*} {i j : I} {valid : I → Prop} {R : I → I → Prop} {V : I → Set Space}
  {F : I → Space → Point} {B A : Set Point} {h : ℝ} (m : Motion)

theorem embedded_pull (he : Embedded valid V R F) :
    Embedded valid (fun i => m.over ⁻¹' V i) R (fun i => F i ∘ m.over) := by
  constructor
  · intro i hi
    obtain ⟨ha,hr⟩ := he.rigid hi
    refine ⟨ha.comp m.over_aff,?_⟩
    intro p hp q hq
    rw [Function.comp_apply,Function.comp_apply,hr _ hp _ hq,m.over_sq]
  · intro j i hr
    obtain ⟨he,hf⟩ := he.uncut hr
    exact ⟨(edge_preimage m.over_aff m.over_inj m.over_onto).mpr he,fun _ hp => hf hp⟩
  · intro i j hi hj p q hp hq
    rw [Function.comp_apply,Function.comp_apply,he.exact_contact hi hj hp hq,
      m.over_inj.eq_iff,linked_preimage]

theorem net_pull (he : PetalNet (m.f '' B) (m.f '' A) h valid V R i j F) :
    PetalNet B A h valid (fun i => m.over ⁻¹' V i) R i j (fun i => F i ∘ m.over) := by
  have hc := he.catalog.pull m.over_aff m.over_inj m.over_onto
  rw [m.hull_preimage] at hc
  refine ⟨hc,by rw [he.lower,m.layer_preimage],by rw [he.upper,m.layer_preimage],?_,
    m.embedded_pull he.embedded⟩
  intro k hk
  rw [← preimage_inter,edge_preimage m.over_aff m.over_inj m.over_onto]
  exact he.kept hk

end Motion

end Prismatoid

end

/-! ## PrismatoidUniform -/

/-!
Uniformity in height. Every indexed face is fixed at height 1,
then stretched vertically in the original coordinates. The parent
relation and the indexing are quantified before the height.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

namespace Solid

def stretch (h : ℝ) (p : Space) : Space := (p.1,h*p.2)

theorem stretch_aff (h : ℝ) : Aff (stretch h) := by
  intro p q u v _
  apply Prod.ext
  · rfl
  · simp only [stretch,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    ring

theorem stretch_layer (A : Set Point) (h z : ℝ) :
    stretch h '' layer A z = layer A (h*z) := by
  rw [layer,image_image]
  rfl

theorem stretch_hull (B A : Set Point) (h : ℝ) :
    stretch h '' hull B A 1 = hull B A h := by
  rw [hull,(stretch_aff h).join,stretch_layer,stretch_layer,mul_zero,mul_one]
  rfl

theorem stretch_wall (B A : Set Point) (h x : ℝ) :
    stretch h '' wall B A 1 x = wall B A h x := stretch_hull _ _ _

theorem stretch_source (c : Chart) (h : ℝ) (i : FaceId) :
    stretch h '' c.source 1 i = c.source h i := by
  cases i with
  | base => exact (stretch_layer _ _ _).trans (by rw [mul_zero]; rfl)
  | lid => exact (stretch_layer _ _ _).trans (by rw [mul_one]; rfl)
  | bottom _ | upper _ => exact stretch_wall _ _ _ _

theorem stretch_pull (m : Motion) (h : ℝ) (S : Set Space) :
    stretch h '' (m.over ⁻¹' S) = m.over ⁻¹' (stretch h '' S) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,hq,rfl⟩
  · rintro ⟨q,hq,he⟩
    obtain ⟨s,rfl⟩ := m.over_onto q
    exact ⟨s,hq,m.over_inj he⟩

/-- The same physical facets and hinges work for every height.
The placement maps can depend on the height. -/
def UniformNet (B A : Set Point) : Prop :=
  ∃ (valid : FaceId → Prop) (V : FaceId → Set Space) (R : FaceId → FaceId → Prop),
    CapTree valid R .base .lid ∧
    ∀ h : ℝ, 0 < h → ∃ F : FaceId → Space → Point,
      PetalNet B A h valid (fun i => stretch h '' V i) R .base .lid F

end Solid

theorem uniform_petal {B A : Set Point} (hb : Footprint B) (ha : Footprint A) :
    UniformNet B A := by
  obtain ⟨m,c,hb',ha',hf,⟨w⟩⟩ := hb.normalize ha
  refine ⟨c.valid,fun i => m.over ⁻¹' c.source 1 i,w.parent,w.cap_tree,?_⟩
  intro h hh
  have hn := w.net hh hf
  rw [← hb',← ha'] at hn
  refine ⟨fun i => w.placeMap h i ∘ m.over,?_⟩
  simp only [stretch_pull,stretch_source]
  exact m.net_pull hn

/-- Start with two arbitrary finite sets in the plane with
full-dimensional convex hulls. No cyclic order is part of the input. -/
theorem prescribed_base (b a : Finset Point)
    (hb : (interior (convexHull ℝ (b : Set Point))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Point))).Nonempty) :
    UniformNet (convexHull ℝ (b : Set Point)) (convexHull ℝ (a : Set Point)) :=
  uniform_petal (Footprint.of_interior b hb) (Footprint.of_interior a ha)

theorem either_cap (b a : Finset Point)
    (hb : (interior (convexHull ℝ (b : Set Point))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Point))).Nonempty) :
    UniformNet (convexHull ℝ (b : Set Point)) (convexHull ℝ (a : Set Point)) ∧
    UniformNet (convexHull ℝ (a : Set Point)) (convexHull ℝ (b : Set Point)) :=
  ⟨prescribed_base b a hb ha,prescribed_base a b ha hb⟩

end Prismatoid

end

/-! ## PrismatoidGauge -/

/-!
A relative version of radial rescaling. If a compact convex body
is replaced by a smaller one with interior, the homeomorphism
can fix the retained part of the old boundary pointwise.
-/

noncomputable section

namespace Prismatoid.Disks

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Directions

open scoped Pointwise Topology

def roundDisk := {p : Point | FanMotion.sq p ≤ 1}
def Disk (S : Set Point) := Nonempty (S ≃ₜ roundDisk)

structure Body (S : Set Point) : Prop where
  convex : Convex ℝ S
  compact : IsCompact S
  inside : (interior S).Nonempty

variable {S T U : Set Point} {p : Point}

theorem Body.nonempty (hs : Body S) : S.Nonempty := hs.inside.mono interior_subset

theorem Body.closed (hs : Body S) : IsClosed S := hs.compact.isClosed

theorem Body.bounded (hs : Body S) : Bornology.IsBounded S := hs.compact.isBounded

theorem Body.square (hs : Body S) :
    Nonempty (S ≃ₜ Metric.closedBall (0 : Point) 1) := by
  obtain ⟨e,_,he,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hs.convex hs.inside hs.bounded
  rw [hs.closed.closure_eq] at he
  rw [← he]
  exact ⟨e.isEmbedding.homeomorphImage _⟩

theorem round_body : Body roundDisk := by
  constructor
  · intro a ha b hb u v hu hv he
    change a.1^2+a.2^2 ≤ 1 at ha
    change b.1^2+b.2^2 ≤ 1 at hb
    change (u • a + v • b).1^2+(u • a + v • b).2^2 ≤ 1
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    have hn (x y : ℝ) := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x-y))
    have eq (x y : ℝ) := congrArg (fun t => t*(u*x^2+v*y^2)) he
    linarith only [hn a.1 b.1,hn a.2 b.2,eq a.1 b.1,eq a.2 b.2,
      mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hv,he]
  · have hc : IsClosed roundDisk := isClosed_le (by unfold FanMotion.sq; fun_prop) continuous_const
    apply (isCompact_Icc (a := ((-1,-1) : Point)) (b := (1,1))).of_isClosed_subset hc
    intro p hp
    change p.1^2+p.2^2 ≤ 1 at hp
    exact ⟨⟨show -1 ≤ p.1 by nlinarith [sq_nonneg p.2],
      show -1 ≤ p.2 by nlinarith [sq_nonneg p.1]⟩,
      ⟨show p.1 ≤ 1 by nlinarith [sq_nonneg p.2],show p.2 ≤ 1 by nlinarith [sq_nonneg p.1]⟩⟩
  · have ho : IsOpen {x : Point | FanMotion.sq x < 1} :=
      isOpen_lt (by unfold FanMotion.sq; fun_prop) continuous_const
    exact ⟨0,interior_maximal (s := roundDisk) (t := {x : Point | FanMotion.sq x < 1})
      (fun p h => show FanMotion.sq p ≤ (1 : ℝ) from le_of_lt h) ho (by simp [FanMotion.sq])⟩

theorem Body.disk (hs : Body S) : Disk S := by
  obtain ⟨e⟩ := hs.square
  obtain ⟨f⟩ := round_body.square
  exact ⟨e.trans f.symm⟩

theorem centered (hs : Body S) (hp : p ∈ interior S) :
    Convex ℝ (-p +ᵥ S) ∧ (-p +ᵥ S) ∈ 𝓝 (0 : Point) ∧
    Bornology.IsVonNBounded ℝ (-p +ᵥ S) := by
  have hb := NormedSpace.isVonNBounded_of_isBounded ℝ hs.bounded
  have hc := hs.convex
  refine ⟨?_,?_,?_⟩ <;>
    simp [← mem_interior_iff_mem_nhds,interior_vadd,mem_vadd_set_iff_neg_vadd_mem, *]

theorem common_boundary (hs : Body S) (ht : Body T) (hi : T ⊆ S) :
    ∃ e : Point ≃ₜ Point, e '' S = T ∧ ∀ x ∈ frontier S ∩ T, e x = x := by
  obtain ⟨p,hp⟩ := ht.inside
  obtain ⟨ha,hb,hc⟩ := centered hs (interior_mono hi hp)
  obtain ⟨hd,he,hf⟩ := centered ht hp
  let g := gaugeRescaleHomeomorph _ _ ha hb hc hd he hf
  refine ⟨.trans (.addLeft (-p)) <| g.trans <| .addLeft p,?_,?_⟩
  · change (fun x => p + g (-p + x)) '' S = T
    have hw : g '' closure (-p +ᵥ S) = closure (-p +ᵥ T) :=
      image_gaugeRescaleHomeomorph_closure ha hb hc hd he hf
    rw [closure_vadd,closure_vadd,hs.closed.closure_eq,ht.closed.closure_eq] at hw
    calc
      _ = p +ᵥ g '' (-p +ᵥ S) := by simp_rw [← image_vadd,image_image,vadd_eq_add]
      _ = T := by rw [hw,vadd_neg_vadd]
  · rintro x ⟨hx,htx⟩
    have htx' : x ∈ frontier T :=
      ⟨subset_closure htx,fun h => hx.2 (interior_mono hi h)⟩
    have h₁ : gauge (-p +ᵥ S) (-p+x) = 1 := by
      rw [gauge_eq_one_iff_mem_frontier ha hb,frontier,closure_vadd,interior_vadd]
      exact ⟨vadd_mem_vadd_set hx.1,fun h => hx.2 (by simpa [mem_vadd_set_iff_neg_vadd_mem] using h)⟩
    have h₂ : gauge (-p +ᵥ T) (-p+x) = 1 := by
      rw [gauge_eq_one_iff_mem_frontier hd he,frontier,closure_vadd,interior_vadd]
      exact ⟨vadd_mem_vadd_set htx'.1,fun h => htx'.2 (by simpa [mem_vadd_set_iff_neg_vadd_mem] using h)⟩
    change p + gaugeRescale (-p +ᵥ S) (-p +ᵥ T) (-p+x) = x
    rw [gaugeRescale_def,h₁,h₂,div_one,one_smul,add_neg_cancel_left]

end Prismatoid.Disks

end

/-! ## PrismatoidPaste -/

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

end

/-! ## PrismatoidPlane -/

/-!
Elementary facts about planar convex sets. A segment has empty
interior, while a convex set containing two distinct points and a
third off their line is full dimensional.
-/

noncomputable section

namespace Prismatoid.Disks

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions

variable {S T U : Set Point} {a b c p q : Point} {x r : ℝ}

theorem compact_join {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set E} (hs : IsCompact S) (ht : IsCompact T) :
    IsCompact (convexJoin ℝ S T) := by
  let f (p : ℝ × E × E) := (1-p.1) • p.2.1 + p.1 • p.2.2
  have he : convexJoin ℝ S T = f '' (Icc (0 : ℝ) 1 ×ˢ S ×ˢ T) := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,ha,b,hb,u,v,hu,hv,h,rfl⟩ := mem_convexJoin.mp hp
      exact ⟨(v,a,b),⟨⟨hv,by linarith⟩,ha,hb⟩,by simp only [f,show 1-v=u by linarith]⟩
    · rintro ⟨⟨v,a,b⟩,⟨⟨hv,hv'⟩,ha,hb⟩,rfl⟩
      exact mem_convexJoin.mpr ⟨a,ha,b,hb,1-v,v,sub_nonneg.mpr hv',hv,sub_add_cancel _ _,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod (hs.prod ht)).image (by unfold f; fun_prop)

theorem compact_seg (a b : Point) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem noncollinear (hs : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hn : a ≠ b)
    (he : proj x a = proj x b) (h₁ : proj x c ≠ proj x a) : (interior S).Nonempty := by
  rw [hs.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial]
  have hu : tangent x (b-a) ≠ 0 := by
    rw [tangent_sub,sub_ne_zero]
    exact fun h => hn (point_equal he h.symm)
  have hv : proj x (c-a) ≠ 0 := by rwa [proj_sub,sub_ne_zero]
  have h₀ : proj x (b-a) = 0 := by rw [proj_sub,he,sub_self]
  apply top_unique
  intro p _
  let v := proj x p / proj x (c-a)
  let u := (tangent x p-v*tangent x (c-a))/tangent x (b-a)
  have hh : p = u • (b-a)+v • (c-a) := by
    apply point_equal (x := x)
    · unfold v
      rw [proj_linear,h₀,mul_zero,zero_add,
        div_mul_cancel₀ _ hv]
    · unfold u
      rw [tangent_linear,div_mul_cancel₀ _ hu,sub_add_cancel]
  rw [hh]
  exact (vectorSpan ℝ S).add_mem ((vectorSpan ℝ S).smul_mem _ (vsub_mem_vectorSpan ℝ hb ha))
    ((vectorSpan ℝ S).smul_mem _ (vsub_mem_vectorSpan ℝ hc ha))

theorem off_line (hs : Full S) (x r : ℝ) : ∃ p ∈ S, proj x p ≠ r := by
  obtain ⟨p,hp,q,hq,ht⟩ := hs x
  rcases eq_or_ne (proj x p) r with he | he
  · exact ⟨q,hq,fun h => ht.ne (he.trans h.symm)⟩
  · exact ⟨p,hp,he⟩

theorem full_inside (hs : Convex ℝ S) (hw : Full S) : (interior S).Nonempty := by
  obtain ⟨a,ha,b,hb,hlt⟩ := hw 0
  obtain ⟨x,hx⟩ := same_projection a b
  obtain ⟨c,hc,he⟩ := off_line hw x (proj x a)
  exact noncollinear hs ha hb hc (fun e => hlt.ne (congrArg (proj 0) e)) hx he

theorem flat_projection (he : proj x a = proj x b) (hp : p ∈ segment ℝ a b) : proj x p = proj x b := by
  obtain ⟨u,v,_,_,e,rfl⟩ := hp
  rw [proj_linear,he,← add_mul,e,one_mul]

theorem no_inside_segment (h : S ⊆ segment ℝ a b) : ¬(interior S).Nonempty := by
  intro h₀
  obtain ⟨x,hx⟩ := same_projection a b
  obtain ⟨p,hp,hne⟩ := off_line (full_of_interior h₀) x (proj x b)
  exact hne (flat_projection hx (h hp))

theorem thin_meet (ht : Body T) (h : S ∩ T ⊆ segment ℝ a b) :
    S ∩ T ⊆ frontier S := by
  rintro p ⟨hp,hp'⟩
  refine ⟨subset_closure hp,fun hi => ?_⟩
  have hh : p ∈ closure (interior T) := by
    rw [ht.convex.closure_interior_eq_closure_of_nonempty_interior ht.inside]
    exact subset_closure hp'
  obtain ⟨q,hq,hq'⟩ := (mem_closure_iff.mp hh) (interior S) isOpen_interior hi
  exact no_inside_segment h ⟨q,by rw [interior_inter]; exact ⟨hq,hq'⟩⟩

end Prismatoid.Disks

end

/-! ## PrismatoidTransverse -/

/-!
Construct a transverse segment whose union with the common edge
has convex hull inside the two incident faces. The crossing can
always be moved into the edge by scaling toward its midpoint.
-/

noncomputable section

namespace Prismatoid.Disks

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Directions AffineMap

open scoped Topology

variable {S T U : Set Point} {a b p q m : Point} {x r e : ℝ}

theorem proj_line (x : ℝ) (a b : Point) (t : ℝ) :
    proj x (lineMap a b t) = proj x a + t*(proj x b-proj x a) := by
  rw [lineMap_apply_module,proj_linear]
  ring

theorem through_line (a b : Point) (x r : ℝ) (h : proj x a ≠ proj x b) :
    ∃ t : ℝ, proj x (lineMap a b t) = r := by
  exact ⟨(r-proj x a)/(proj x b-proj x a),by
    rw [proj_line,div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]; ring⟩

theorem on_line (hn : a ≠ b) (he : proj x a = proj x b) (hp : proj x p = proj x a) :
    ∃ t : ℝ, lineMap a b t = p := by
  have ht : tangent x a ≠ tangent x b := fun e => hn (point_equal he e)
  obtain ⟨t,h⟩ := through_line a b (x+π/2) (tangent x p) ht
  exact ⟨t,point_equal (by rw [proj_line,he,hp,he]; ring) h⟩

theorem small (s : ℝ) : ∃ e ∈ Ioo (0 : ℝ) 1, (1-e)/2 + e*s ∈ Icc (0 : ℝ) 1 := by
  let f (e : ℝ) := (1-e)/2 + e*s
  have hc : Continuous f := by unfold f; fun_prop
  have ho : f ⁻¹' Ioo (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by norm_num [f]) (by norm_num [f]))
  have h₁ : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨e,he,hf⟩ := Filter.nonempty_of_mem (Filter.inter_mem h₁ (nhdsWithin_le_nhds ho))
  exact ⟨e,he,Ioo_subset_Icc_self hf⟩

theorem line_commute (m p q : Point) (e t : ℝ) :
    lineMap (lineMap m p e) (lineMap m q e) t = lineMap m (lineMap p q t) e := by
  simp only [lineMap_apply_module]
  module

theorem line_combine (a b : Point) (e t : ℝ) :
    lineMap (lineMap a b (1/2 : ℝ)) (lineMap a b t) e = lineMap a b ((1-e)/2+e*t) := by
  simp only [lineMap_apply_module]
  module

theorem still_off (hm : proj x m = r) (hp : proj x p ≠ r) (he : 0 < e) :
    proj x (lineMap m p e) ≠ r := by
  rw [proj_line,hm]
  exact fun h => (mul_ne_zero he.ne' (sub_ne_zero.mpr hp)) (by linarith)

theorem segment_through (hs : Convex ℝ S) (ht : Convex ℝ T) (hp : p ∈ S) (hq : q ∈ T)
    (hm : m ∈ S ∩ T) (he : m ∈ Set.range (lineMap p q : ℝ → Point)) :
    segment ℝ p q ⊆ S ∪ T := by
  rw [← openSegment_subset_iff_segment_subset (show p ∈ S ∪ T from Or.inl hp) (Or.inr hq)]
  apply (openSegment_subset_union p q he).trans
  refine insert_subset_iff.mpr ⟨Or.inl hm.1,union_subset ?_ ?_⟩
  · exact (openSegment_subset_segment _ _ _).trans
      ((hs.segment_subset hp hm.1).trans subset_union_left)
  · exact (openSegment_subset_segment _ _ _).trans
      ((ht.segment_subset hm.2 hq).trans subset_union_right)

theorem different_off (ht : Body T) (ha : a ∈ T) (p : Point) (x : ℝ) :
    ∃ q ∈ T, proj x q ≠ proj x a ∧ proj x p ≠ proj x q := by
  obtain ⟨q,hq,he⟩ := off_line (full_of_interior ht.inside) x (proj x a)
  by_cases h : proj x p = proj x q
  · refine ⟨lineMap a q (1/2 : ℝ),ht.convex.segment_subset ha hq
      (lineMap_mem_segment ℝ _ _ (by constructor <;> norm_num)),?_,?_⟩
    · exact still_off rfl he (by norm_num)
    · rw [proj_line,h]; intro e; exact he (by linarith)
  · exact ⟨q,hq,he,h⟩

theorem transverse (hs : Body S) (ht : Body T) (hn : a ≠ b)
    (he : proj x a = proj x b) (hu : segment ℝ a b ⊆ S ∩ T) :
    ∃ p ∈ S, ∃ q ∈ T, proj x p ≠ proj x a ∧ proj x q ≠ proj x a ∧ segment ℝ p q ⊆ S ∪ T := by
  obtain ⟨p,hp,hp'⟩ := off_line (full_of_interior hs.inside) x (proj x a)
  obtain ⟨q,hq,hq',hne⟩ := different_off ht (hu (left_mem_segment _ _ _)).2 p x
  obtain ⟨t,hz⟩ := through_line p q x (proj x a) hne
  obtain ⟨s,hw⟩ := on_line hn he hz
  obtain ⟨e,he',hw'⟩ := small s
  let m : Point := lineMap a b (1/2 : ℝ)
  have hm : m ∈ segment ℝ a b := lineMap_mem_segment ℝ _ _ (by constructor <;> norm_num)
  have hm' : proj x m = proj x a := (flat_projection he hm).trans he.symm
  have h₁ := hs.convex.segment_subset (hu hm).1 hp
    (lineMap_mem_segment ℝ _ _ (Ioo_subset_Icc_self he'))
  have h₂ := ht.convex.segment_subset (hu hm).2 hq
    (lineMap_mem_segment ℝ _ _ (Ioo_subset_Icc_self he'))
  refine ⟨_,h₁,_,h₂,still_off hm' hp' he'.1,still_off hm' hq' he'.1,?_⟩
  apply segment_through hs.convex ht.convex h₁ h₂ (hu (lineMap_mem_segment ℝ _ _ hw'))
  exact ⟨t,by rw [line_commute,← hw]; exact line_combine _ _ _ _⟩

end Prismatoid.Disks

end

/-! ## PrismatoidCollar -/

/-!
Attaching a convex leaf along a full segment preserves the disk
type. The surrounding disk need not be convex. We first shrink
the leaf to its part of a convex neighborhood, then shrink that
neighborhood to its part in the old parent.
-/

noncomputable section

namespace Prismatoid.Disks

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {S T U C : Set Point} {a b : Point}

theorem bridge (hs : Body S) (ht : Body T) (hne : a ≠ b) (he : S ∩ T = segment ℝ a b) :
    ∃ C, Body C ∧ Body (C ∩ S) ∧ Body (C ∩ T) ∧ S ∩ T ⊆ C ∧ C ⊆ S ∪ T := by
  obtain ⟨x,hx⟩ := Directions.same_projection a b
  obtain ⟨p,hp,q,hq,hp',hq',hu⟩ := transverse hs ht hne hx he.symm.subset
  let C := convexJoin ℝ (segment ℝ a b) (segment ℝ p q)
  have hc : Convex ℝ C := (convex_segment a b).convexJoin (convex_segment p q)
  have hk : IsCompact C := compact_join (compact_seg _ _) (compact_seg _ _)
  have ha := left_mem_segment ℝ a b
  have hb := right_mem_segment ℝ a b
  have h₁ : segment ℝ a b ⊆ C := subset_convexJoin_left ⟨_,left_mem_segment _ _ _⟩
  have h₂ : segment ℝ p q ⊆ C := subset_convexJoin_right ⟨_,ha⟩
  have hl : Body (C ∩ S) :=
    ⟨hc.inter hs.convex,hk.inter_right hs.closed,
      noncollinear (hc.inter hs.convex) ⟨h₁ ha,(he.symm.subset ha).1⟩
        ⟨h₁ hb,(he.symm.subset hb).1⟩ ⟨h₂ (left_mem_segment _ _ _),hp⟩ hne hx hp'⟩
  have hr : Body (C ∩ T) :=
    ⟨hc.inter ht.convex,hk.inter_right ht.closed,
      noncollinear (hc.inter ht.convex) ⟨h₁ ha,(he.symm.subset ha).2⟩
        ⟨h₁ hb,(he.symm.subset hb).2⟩ ⟨h₂ (right_mem_segment _ _ _),hq⟩ hne hx hq'⟩
  refine ⟨C,⟨hc,hk,hl.inside.mono (interior_mono inter_subset_left)⟩,
    hl,hr,he.subset.trans h₁,?_⟩
  intro z hz
  obtain ⟨d,hd,e,h₃,hz⟩ := mem_convexJoin.mp hz
  rcases hu h₃ with h | h
  · exact Or.inl (hs.convex.segment_subset (he.symm.subset hd).1 h hz)
  · exact Or.inr (ht.convex.segment_subset (he.symm.subset hd).2 h hz)

theorem shrink_crossing (hc : Body C) (hl : Body (C ∩ S)) (hu : IsCompact U)
    (hs : S ⊆ U) (h : C ⊆ S ∪ T) (ht : T ∩ U ⊆ S) :
    Nonempty ((((C ∩ T) ∪ U) : Set Point) ≃ₜ U) := by
  let R := U \ interior C
  have hr : IsCompact R := hu.inter_right isOpen_interior.isClosed_compl
  have hm : C ∩ U ⊆ S := by
    rintro x ⟨hx,hx'⟩
    exact (h hx).elim id (fun e => ht ⟨e,hx'⟩)
  have hp : C ∩ R ⊆ frontier C ∩ (C ∩ S) := by
    rintro x ⟨h₁,h₂,h₃⟩
    exact ⟨⟨subset_closure h₁,h₃⟩,h₁,hm ⟨h₁,h₂⟩⟩
  have he := paste hc hl inter_subset_left hr hp
  have he₁ : C ∪ R = (C ∩ T) ∪ U := by
    unfold R
    have hi : interior C ⊆ C := interior_subset
    grind
  have he₂ : (C ∩ S) ∪ R = U := by
    unfold R
    have hi : interior C ⊆ C := interior_subset
    grind
  rwa [he₁,he₂] at he

theorem leaf (hs : Body S) (ht : Body T) (hu : IsCompact U) (hsu : S ⊆ U)
    (hne : a ≠ b) (he : S ∩ T = segment ℝ a b) (hm : T ∩ U ⊆ S) :
    Nonempty ((T ∪ U : Set Point) ≃ₜ U) := by
  obtain ⟨C,hc,hl,hr,hi,h⟩ := bridge hs ht hne he
  have h₀ : T ∩ S ⊆ frontier T := thin_meet hs (by rw [inter_comm,he])
  have hp : T ∩ U ⊆ frontier T ∩ (C ∩ T) := by
    intro x hx
    exact ⟨h₀ ⟨hx.1,hm hx⟩,hi ⟨hm hx,hx.1⟩,hx.1⟩
  obtain ⟨e⟩ := paste ht hr inter_subset_right hu hp
  obtain ⟨f⟩ := shrink_crossing hc hl hu hsu h hm
  exact ⟨e.trans f⟩

end Prismatoid.Disks

end

/-! ## PrismatoidBody -/

/-!
The planar image of each physical facet is a compact convex
body with nonempty interior. The dimension assertion follows from
the isometry on that facet, without any simple-position condition.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Disks Directions

variable {W K : Set Space} {f : Space → ℝ} {F : Space → Point} {S : Set Point}

theorem Aff.continuous_real (hf : Aff f) : Continuous f := by
  obtain ⟨n,k,c,he⟩ := hf.layers
  have ht : f = fun p : Space => dot n p.1 + k*p.2 + c := by
    funext p
    exact he p.1 p.2
  rw [ht]
  unfold dot
  fun_prop

theorem Aff.continuous_point (hf : Aff F) : Continuous F := by
  have h₁ : Aff (Prod.fst : Point → ℝ) := fun _ _ _ _ _ => rfl
  have h₂ : Aff (Prod.snd : Point → ℝ) := fun _ _ _ _ _ => rfl
  exact (h₁.comp hf).continuous_real.prodMk (h₂.comp hf).continuous_real

theorem Facet.nonempty (he : Facet K W) : W.Nonempty := by
  by_contra hn
  exact he.1 (by rw [Set.not_nonempty_iff_eq_empty.mp hn]; exact thin_empty)

theorem Facet.compact (he : Facet K W) (hc : IsCompact K) : IsCompact W := by
  obtain ⟨_,_,g,hg,rfl⟩ := he
  have h : peak K g = K ∩ ⋂ q ∈ K, {p | g q ≤ g p} := by ext; simp [peak]
  rw [h]
  exact hc.inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const hg.continuous_real)

theorem Facet.convex (he : Facet K W) (hc : Convex ℝ K) : Convex ℝ W := by
  obtain ⟨_,_,g,hg,rfl⟩ := he
  rintro a ⟨ha,h₁⟩ b ⟨hb,h₂⟩ u v hu hv e
  refine ⟨hc ha hb hu hv e,fun q hq => ?_⟩
  rw [hg _ _ _ _ e,smul_eq_mul,smul_eq_mul]
  linarith only [congrArg (fun t => t*g q) e,mul_le_mul_of_nonneg_left (h₁ _ hq) hu,
    mul_le_mul_of_nonneg_left (h₂ _ hq) hv]

theorem thin_if_not_full (hc : IsCompact S) (hv : Convex ℝ S) (hn : S.Nonempty) (hw : ¬Full S) :
    ∃ a ∈ S, ∃ b ∈ S, S ⊆ segment ℝ a b := by
  unfold Full at hw
  push Not at hw
  obtain ⟨x,hx⟩ := hw
  have hs (p) (hp : p ∈ S) : Supports S x p := ⟨hp,hx p hp⟩
  have h : Continuous (tangent x) := by unfold tangent proj; fun_prop
  obtain ⟨a,ha,hl⟩ := hc.exists_isMinOn hn h.continuousOn
  obtain ⟨b,hb,hr⟩ := hc.exists_isMaxOn hn h.continuousOn
  have h₁ : Incoming S x a := ⟨hs _ ha,fun _ hp => hl hp.1⟩
  have h₂ : Outgoing S x b := ⟨hs _ hb,fun _ hp => hr hp.1⟩
  exact ⟨a,ha,b,hb,fun p hp => (exposed_segment hv h₁ h₂).mp (hs p hp)⟩

theorem Facet.image_body (he : Facet K W) (hc : IsCompact K) (hv : Convex ℝ K)
    (hf : Aff F) (hr : Rigid F W) : Body (F '' W) := by
  have hc' := (he.compact hc).image hf.continuous_point
  have hv' := hf.convex_image (he.convex hv)
  refine ⟨hv',hc',full_inside hv' ?_⟩
  by_contra hw
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,h⟩ := thin_if_not_full hc' hv' (he.nonempty.image _) hw
  apply he.1
  rw [← hf.segment] at h
  refine ⟨a,b,?_⟩
  intro p hp
  obtain ⟨q,hq,hq'⟩ := h (mem_image_of_mem _ hp)
  rwa [← hr.inj ((he.convex hv).segment_subset ha hb hq) hp hq']

theorem hull_compact {B A : Set Point} (hb : IsCompact B) (ha : IsCompact A) (h : ℝ) :
    IsCompact (hull B A h) := compact_join (compact_layer hb _) (compact_layer ha _)

theorem hull_convex {B A : Set Point} (hb : Convex ℝ B) (ha : Convex ℝ A) (h : ℝ) :
    Convex ℝ (hull B A h) := (convex_layer hb _).convexJoin (convex_layer ha _)

end Prismatoid.Solid

end

/-! ## PrismatoidAncestry -/

/-!
The planar image of a new leaf meets any earlier parent-closed
collection only on the hinge to its parent. A contact may have
arrived through a path of several hinges at a common vertex.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Disks

variable {I : Type*} {i j k r : I} {valid : I → Prop} {R : I → I → Prop}
  {V : I → Set Space} {F : I → Space → Point} {p : Space} {s : Set I}

def stepAt (V : I → Set Space) (R : I → I → Prop) (p : Space) (i j : I) :=
  R j i ∧ p ∈ V i ∩ V j

def hereditary (R : I → I → Prop) (s : Set I) := ∀ ⦃i j⦄, i ∈ s → R j i → j ∈ s

def placed (V : I → Set Space) (F : I → Space → Point) (i : I) := F i '' V i
def region (V : I → Set Space) (F : I → Space → Point) (s : Set I) := ⋃ i ∈ s, placed V F i

theorem Tree.same_parent (ht : Tree valid R r) (h₁ : R j i) (h₂ : R k i) : j = k := by
  have hn : i ≠ r := by intro e; subst i; exact ht.root_free _ h₁
  exact (ht.unique_parent (ht.endpoints h₁).2 hn).unique h₁ h₂

theorem Tree.common (ht : Tree valid R r) (h : Linked V R p i j) :
    Relation.Join (Relation.ReflTransGen (stepAt V R p)) i j := by
  have he : Equivalence (Relation.Join (Relation.ReflTransGen (stepAt V R p))) := by
    apply Relation.equivalence_join_reflTransGen
    intro a b c h₁ h₂
    have hb := ht.same_parent h₁.1 h₂.1
    subst c
    exact ⟨b,.refl,.refl⟩
  induction h with
  | rel a b e => exact ⟨b,.single e,.refl⟩
  | refl a => exact he.refl a
  | symm _ _ _ h => exact he.symm h
  | trans _ _ _ _ _ h k => exact he.trans h k

theorem hereditary.ascend (hs : hereditary R s)
    (h : Relation.ReflTransGen (stepAt V R p) i j) (hi : i ∈ s) : j ∈ s := by
  induction h with
  | refl => exact hi
  | tail _ e ih => exact hs ih e.1

theorem Tree.leave (ht : Tree valid R r) (hs : hereditary R s) (hi : i ∉ s)
    (hj : j ∈ s) (hk : R k i) (h : Linked V R p i j) : p ∈ V i ∩ V k := by
  obtain ⟨a,h₁,h₂⟩ := ht.common h
  have ha := hs.ascend h₂ hj
  rcases h₁.cases_head with e | ⟨b,hb,_⟩
  · exact (hi (e.symm ▸ ha)).elim
  rw [← ht.same_parent hb.1 hk]
  exact hb.2

theorem hinge_image (he : Embedded valid V R F) (h : R j i) (hi : valid i) (hj : valid j) :
    placed V F i ∩ placed V F j = F i '' (V i ∩ V j) := by
  obtain ⟨_,ha⟩ := he.uncut h
  ext z
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,⟨q,hq,hq'⟩⟩
    have e := ((he.exact_contact hi hj hp hq).mp hq'.symm).1
    subst q
    exact ⟨_,⟨hp,hq⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨_,hp.1,rfl⟩,⟨_,hp.2,(ha hp).symm⟩⟩

theorem Tree.hinge_segment (ht : Tree valid R r) (he : Embedded valid V R F) (h : R j i) :
    ∃ a b : Point, a ≠ b ∧ placed V F j ∩ placed V F i = segment ℝ a b := by
  obtain ⟨hj,hi⟩ := ht.endpoints h
  obtain ⟨hf,hr⟩ := he.rigid hi
  obtain ⟨p,q,hn,hs⟩ := (he.uncut h).1
  have hp : p ∈ V i ∩ V j := hs.symm ▸ left_mem_segment ℝ _ _
  have hq : q ∈ V i ∩ V j := hs.symm ▸ right_mem_segment ℝ _ _
  refine ⟨F i p,F i q,fun e => hn (hr.inj hp.1 hq.1 e),?_⟩
  rw [inter_comm,hinge_image he h hi hj,hs,hf.segment]

theorem Tree.leaf_contact (ht : Tree valid R r) (he : Embedded valid V R F)
    (hs : hereditary R s) (hv : ∀ j ∈ s, valid j) (hi : i ∉ s) (hk : R k i) :
    placed V F i ∩ region V F s ⊆ placed V F k := by
  rintro _ ⟨⟨p,hp,rfl⟩,h⟩
  obtain ⟨j,hj,⟨q,hq,hq'⟩⟩ := mem_iUnion₂.mp h
  have hl := ((he.exact_contact (ht.endpoints hk).2 (hv _ hj) hp hq).mp hq'.symm).2
  have h₁ := ht.leave hs hi hj hk hl
  exact ⟨_,h₁.2,((he.uncut hk).2 h₁).symm⟩

end Prismatoid.Solid

end

/-! ## PrismatoidTreeDisk -/

/-!
An embedded tree of compact convex faces is homeomorphic to a
closed disk. Remove a maximal nonroot face and apply the local
homeomorphism relative to the remaining collection.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Disks

variable {I : Type*} {i j k r : I} {valid : I → Prop} {R : I → I → Prop}
  {V : I → Set Space} {F : I → Space → Point} {s : Finset I} {K : Set Space}

theorem region_erase [DecidableEq I] (V : I → Set Space) (F : I → Space → Point) (hi : i ∈ s) :
    region V F s = placed V F i ∪ region V F (s.erase i) := by
  ext p
  constructor
  · intro hp
    obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp hp
    rcases eq_or_ne j i with e | e
    · exact Or.inl (e ▸ hp)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨e,hj⟩,hp⟩)
  · rintro (hp | hp)
    · exact mem_iUnion₂.mpr ⟨_,hi,hp⟩
    · obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion₂.mpr ⟨j,(Finset.mem_erase.mp hj).2,hp⟩

theorem Tree.deepest [DecidableEq I] (ht : Tree valid R r) (h : (s.erase r).Nonempty) :
    ∃ i ∈ s, i ≠ r ∧ ∀ j ∈ s, ¬R i j := by
  let rank (i : I) := (ht.wellFounded.apply i).rank
  obtain ⟨i,hi,hm⟩ := (s.erase r).exists_max_image rank h
  obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
  refine ⟨i,hi,hn,?_⟩
  intro j hj hr
  have hj' : j ≠ r := fun e => ht.root_free i (e ▸ hr)
  have he : rank i < rank j := (ht.wellFounded.apply j).rank_lt_of_rel hr
  exact he.not_ge (hm _ (Finset.mem_erase.mpr ⟨hj',hj⟩))

theorem Tree.disk_part (ht : Tree valid R r) (he : Embedded valid V R F)
    (hb : ∀ i, valid i → Body (placed V F i)) (s : Finset I)
    (hs : hereditary R s) (hv : ∀ i ∈ s, valid i) (hr : r ∈ s) :
    Disk (region V F s) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : (s.erase r).Nonempty
    · obtain ⟨i,hi,hi',hmax⟩ := ht.deepest hn
      obtain ⟨j,hj,_⟩ := ht.unique_parent (hv i hi) hi'
      have hs' : hereditary R (s.erase i : Finset I) := by
        intro k l hk h
        have hm := (Finset.mem_erase.mp hk).2
        exact Finset.mem_erase.mpr ⟨fun e => hmax _ hm (e ▸ h),hs hm h⟩
      have hv' (k) (hk : k ∈ s.erase i) : valid k := hv _ (Finset.mem_erase.mp hk).2
      have hr' := Finset.mem_erase.mpr ⟨hi'.symm,hr⟩
      have hd := ih _ (Finset.erase_ssubset hi) hs' hv' hr'
      have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨fun e => hmax i hi (e ▸ hj),hs hi hj⟩
      have hu : IsCompact (region V F (s.erase i)) :=
        (s.erase i).isCompact_biUnion (fun k hk => (hb k (hv' _ hk)).compact)
      have hin : placed V F j ⊆ region V F (s.erase i) :=
        fun _ hp => mem_iUnion₂.mpr ⟨j,hj',hp⟩
      obtain ⟨a,b,hne,hmeet⟩ := ht.hinge_segment he hj
      have hleaf := ht.leaf_contact he hs' hv' (Finset.notMem_erase i s) hj
      rw [region_erase V F hi]
      exact hd.pull (leaf (hb _ (hv' _ hj')) (hb _ (hv _ hi)) hu hin hne hmeet hleaf)
    · have h : s = {r} := by
        ext i
        rw [Finset.mem_singleton]
        exact ⟨fun hi => Classical.byContradiction fun h => hn ⟨i,Finset.mem_erase.mpr ⟨h,hi⟩⟩,
          fun e => e.symm ▸ hr⟩
      rw [h]
      simpa [region] using (hb _ ht.root_valid).disk

theorem Tree.disk (ht : Tree valid R r) (he : Embedded valid V R F)
    (hf : Catalog K valid V) (hc : IsCompact K) (hv : Convex ℝ K) :
    Disk (region V F {i | valid i}) := by
  classical
  have hb (i) (hi : valid i) : Body (placed V F i) :=
    (hf.facets hi).image_body hc hv (he.rigid hi).1 (he.rigid hi).2
  have hs : hereditary R {i | valid i} := fun _ _ _ h => (ht.endpoints h).1
  have hm := ht.finite
  have h₀ : (hm.toFinset : Set I) = {i | valid i} := hm.coe_toFinset
  rw [← h₀]
  exact ht.disk_part he hb hm.toFinset (h₀.symm ▸ hs)
    (fun _ hi => hm.mem_toFinset.mp hi) (hm.mem_toFinset.mpr ht.root_valid)

end Prismatoid.Solid

end

/-! ## PrismatoidDisk -/

/-!
Petal nets as actual closed disks in the plane. The target disk in
Disks.Disk is the Euclidean unit disk { (x,y) | x² + y² ≤ 1 }.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Disks

namespace Solid

variable {I : Type*} {i j : I} {valid : I → Prop} {R : I → I → Prop} {V : I → Set Space}
  {B A : Set Point} {h : ℝ} {F : I → Space → Point}

theorem PetalNet.disk (hn : PetalNet B A h valid V R i j F) (ht : CapTree valid R i j)
    (hb : Footprint B) (ha : Footprint A) :
    Disk (region V F {i | valid i}) :=
  ht.toTree.disk hn.embedded hn.catalog (hull_compact hb.compact ha.compact h)
    (hull_convex hb.convex ha.convex h)

def DiskNet (B A : Set Point) : Prop :=
  ∃ (valid : FaceId → Prop) (V : FaceId → Set Space) (R : FaceId → FaceId → Prop),
    CapTree valid R .base .lid ∧
    ∀ h : ℝ, 0 < h → ∃ F : FaceId → Space → Point,
      PetalNet B A h valid (fun i => stretch h '' V i) R .base .lid F ∧
      Disk (region (fun i => stretch h '' V i) F {i | valid i})

theorem UniformNet.disk (hn : UniformNet B A) (hb : Footprint B) (ha : Footprint A) :
    DiskNet B A := by
  obtain ⟨valid,V,R,ht,he⟩ := hn
  refine ⟨valid,V,R,ht,fun h hh => ?_⟩
  obtain ⟨F,hf⟩ := he h hh
  exact ⟨F,hf,hf.disk ht hb ha⟩

end Solid

theorem disk_net {B A : Set Point} (hb : Footprint B) (ha : Footprint A) :
    DiskNet B A := (uniform_petal hb ha).disk hb ha

theorem prescribed_disk (b a : Finset Point)
    (hb : (interior (convexHull ℝ (b : Set Point))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Point))).Nonempty) :
    DiskNet (convexHull ℝ (b : Set Point)) (convexHull ℝ (a : Set Point)) :=
  disk_net (Footprint.of_interior b hb) (Footprint.of_interior a ha)

end Prismatoid

end

/-! ## PrismatoidFrontier -/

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

end

/-! ## PrismatoidBoundary -/

/-!
Every point on the topological boundary belongs to a listed
facet. This also treats planes touching only at an edge or vertex.
For a supporting direction in a gap its entire wall is a subset
of the next genuine wall.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Directions Disks

namespace Chart

variable (c : Chart) {x h : ℝ} {p : Space}

theorem event_after (hx : x ∈ Ioc 0 (2*π)) :
    ∃ y, c.event y ∧ ∀ h : ℝ, wall c.B c.A h x ⊆ wall c.B c.A h y := by
  by_cases he : x ∈ c.t ∨ x ∈ c.s
  · exact ⟨x,⟨hx,he⟩,fun _ => Set.Subset.rfl⟩
  push Not at he
  have hx' : x ∈ Ioo 0 (2*π) :=
    ⟨hx.1,hx.2.lt_of_ne fun e => he.1 (e.symm ▸ c.base.list.stop)⟩
  obtain ⟨L,R,h₁,hx₁⟩ := c.base.list.pair hx' he.1
  obtain ⟨M,N,h₂,hx₂⟩ := (closed_ok c.cap).pair hx' (mt (in_closed hx').mp he.2)
  obtain ⟨b,hb⟩ := c.base.pivot _ _ h₁
  have ha := cycle_pivot c.cap h₂
  let y := min R N
  have h₃ : x < y := lt_min hx₁.2 hx₂.2
  have h₄ : y ≤ R := min_le_left _ _
  have h₅ : y ≤ N := min_le_right _ _
  refine ⟨y,⟨⟨hx.1.trans h₃,h₄.trans (c.base.list.range _ h₁.right).2⟩,?_⟩,?_⟩
  · rcases le_total R N with h | h
    · exact Or.inl (by rw [show y = R from min_eq_left h]; exact h₁.right)
    · rw [show y = N from min_eq_right h]
      have h' := h₂.right
      simp only [closed,Finset.mem_insert] at h'
      rcases h' with h' | h' | h'
      · exact ((hx.1.trans hx₂.2).ne' h').elim
      · exact Or.inl (h'.symm ▸ c.base.list.stop)
      · exact Or.inr h'
  · intro h p hp
    obtain ⟨d,a,hd,ha',he⟩ := mem_wall.mp hp
    rw [(hb.inside x hx₁ d).mp hd,(ha.inside x hx₂ a).mp ha'] at he
    exact mem_wall.mpr ⟨_,_,hb.all _ ⟨hx₁.1.le.trans h₃.le,h₄⟩,
      ha.all _ ⟨hx₂.1.le.trans h₃.le,h₅⟩,he⟩

theorem boundary_member (hi : (interior (hull c.B c.A h)).Nonempty) (hp : p ∈ frontier (hull c.B c.A h)) :
    ∃ i, c.valid i ∧ p ∈ c.source h i := by
  have hc : IsClosed (hull c.B c.A h) := (hull_compact c.base.compact (Polygon.compact _ _) h).isClosed
  obtain ⟨f,hf,hp',hn⟩ := has_support (hull_convex c.base.convex (Polygon.convex c.s c.ℓ) h) hc hi hp
  change p ∈ peak (hull c.B c.A h) f at hp'
  obtain ⟨n,k,d,he⟩ := hf.layers
  let g (z : ℝ) := k*z+d
  by_cases h₀ : n = 0
  · have h₁ : ∀ p z, f (Solid.lift z p) = g z := fun p z => by simp [he,h₀,dot,g]
    rcases peak_cap_cases hf h₁ c.base.exists_pt (show c.A.Nonempty from ⟨0,c.start_A.1⟩) h
      with h' | h' | h'
    · rw [h'] at hp'; exact ⟨.base,trivial,hp'⟩
    · rw [h'] at hp'; exact ⟨.lid,trivial,hp'⟩
    · exact (hn h').elim
  obtain ⟨x,hx,r,hr,rfl⟩ := polar_exists h₀
  have h₁ : ∀ p z, f (Solid.lift z p) = r*proj x p + g z := by
    intro p z
    rw [he,dot_proj,add_assoc]
  obtain ⟨b,hb⟩ := c.base_pt x
  obtain ⟨a,ha⟩ := c.upper_pt x
  rcases peak_side_cases hf h₁ hr hb ha h with h' | h' | h'
  · rw [h'] at hp'
    obtain ⟨b,hb,rfl⟩ := hp'
    exact ⟨.base,trivial,⟨_,hb.1,rfl⟩⟩
  · rw [h'] at hp'
    obtain ⟨y,hy,hw⟩ := c.event_after hx
    exact ⟨_,c.genuine hy,by rw [c.label_source]; exact hw _ hp'⟩
  · rw [h'] at hp'
    obtain ⟨a,ha,rfl⟩ := hp'
    exact ⟨.lid,trivial,⟨_,ha.1,rfl⟩⟩

end Chart

namespace Solid

variable {B A : Set Point} {h : ℝ} {p : Space}

theorem boundary_facet (hb : Footprint B) (ha : Footprint A) (hh : 0 < h)
    (hp : p ∈ frontier (hull B A h)) : ∃ S, Facet (hull B A h) S ∧ p ∈ S := by
  obtain ⟨m,c,hb',ha',hf,_⟩ := hb.normalize ha
  have he : m.over ⁻¹' hull c.B c.A h = hull B A h := by
    rw [← hb',← ha',m.hull_preimage]
  have hp' : m.over p ∈ frontier (hull c.B c.A h) := by
    change p ∈ m.over ⁻¹' frontier (hull c.B c.A h)
    rwa [frontier_preimage,he]
  have inside : (interior (hull c.B c.A h)).Nonempty :=
    hull_inside (full_inside c.base.convex c.base.full) (full_inside (Polygon.convex _ _) hf) hh
  obtain ⟨i,hi,hp'⟩ := c.boundary_member inside hp'
  have hf := (c.facet_of_valid hh hf hi).pull m.over_aff m.over_onto
  rw [he] at hf
  exact ⟨_,hf,hp'⟩

theorem Catalog.boundary {I : Type*} {valid : I → Prop} {V : I → Set Space}
    (hc : Catalog (hull B A h) valid V) (hb : Footprint B) (ha : Footprint A) (hh : 0 < h) :
    (⋃ i ∈ {i | valid i}, V i) = frontier (hull B A h) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
    exact (hc.facets hi).frontier hp
  · intro hp
    obtain ⟨S,hs,hp⟩ := boundary_facet hb ha hh hp
    obtain ⟨i,⟨hi,rfl⟩,_⟩ := hc.covers S hs
    exact mem_iUnion₂.mpr ⟨i,hi,hp⟩

end Solid

end Prismatoid

end

/-! ## PrismatoidQuotient -/

/-!
Construct the cut surface as a topological quotient of disjoint
copies of all facets. Identify points only along retained edges.
The actual face maps induce a homeomorphism onto their planar union.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j : I} {p : Space} {K : Set Space}

abbrev Copies (valid : I → Prop) (V : I → Set Space) :=
  Σ i : Subtype valid, ↥(V i.val)

def stitch (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop)
    (x y : Copies valid V) : Prop :=
  R y.1.val x.1.val ∧ x.2.val = y.2.val

abbrev Cut (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop) :=
  Quot (stitch valid V R)

def Unfolds (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop)
    (F : I → Space → Point) :=
  ∃ g : Cut valid V R ≃ₜ ↥(region V F {i | valid i}),
    ∀ x : Copies valid V, (g (Quot.mk _ x)).val = F x.1.val x.2.val

def tag (R : I → I → Prop) (hi : valid i) (hp : p ∈ V i) : Cut valid V R :=
  Quot.mk _ ⟨⟨i,hi⟩,⟨p,hp⟩⟩

def render (valid : I → Prop) (V : I → Set Space) (F : I → Space → Point)
    (x : Copies valid V) : ↥(region V F {i | valid i}) :=
  ⟨F x.1.val x.2.val,mem_iUnion₂.mpr ⟨_,x.1.property,⟨_,x.2.property,rfl⟩⟩⟩

theorem Embedded.respects (he : Embedded valid V R F) (x y : Copies valid V)
    (h : stitch valid V R x y) : render valid V F x = render valid V F y := by
  apply Subtype.ext
  change F x.1.val x.2.val = F y.1.val y.2.val
  rw [← h.2]
  exact (he.uncut h.1).2 ⟨x.2.property,by rw [h.2]; exact y.2.property⟩

def developed (he : Embedded valid V R F) : Cut valid V R → ↥(region V F {i | valid i}) :=
  Quot.lift (render valid V F) he.respects

theorem Embedded.continuous (he : Embedded valid V R F) : Continuous (developed he) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro i
  exact ((he.rigid i.property).1.continuous_point.comp continuous_subtype_val).subtype_mk _

theorem Tree.climb (ht : Tree valid R r) (hi : valid i) (hp : p ∈ V i)
    (path : Relation.ReflTransGen (stepAt V R p) i j) :
    ∃ (hj : valid j) (hq : p ∈ V j), tag R hi hp = tag R hj hq := by
  induction path with
  | refl => exact ⟨hi,hp,rfl⟩
  | tail _ h ih =>
    obtain ⟨hk,hpk,e⟩ := ih
    refine ⟨(ht.endpoints h.1).1,h.2.2,e.trans ?_⟩
    apply Quot.sound
    exact ⟨h.1,rfl⟩

theorem Embedded.bijective (he : Embedded valid V R F) (ht : Tree valid R r) :
    Function.Bijective (developed he) := by
  constructor
  · intro x y
    refine Quot.inductionOn x ?_
    rintro ⟨⟨i,hi⟩,⟨p,hp⟩⟩
    refine Quot.inductionOn y ?_
    rintro ⟨⟨j,hj⟩,⟨q,hq⟩⟩ h
    have e : F i p = F j q := congrArg Subtype.val h
    obtain ⟨rfl,hl⟩ := (he.exact_contact hi hj hp hq).mp e
    obtain ⟨k,h₁,h₂⟩ := ht.common hl
    obtain ⟨_,_,e₁⟩ := ht.climb hi hp h₁
    obtain ⟨_,_,e₂⟩ := ht.climb hj hq h₂
    exact e₁.trans e₂.symm
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi,p,hp,rfl⟩ := mem_iUnion₂.mp hz
    exact ⟨tag R hi hp,rfl⟩

theorem Embedded.unfolds (he : Embedded valid V R F) (ht : Tree valid R r)
    (hc : Catalog K valid V) (hK : IsCompact K) : Unfolds valid V R F := by
  let : Finite (Subtype valid) := ht.finite
  let : ∀ i : Subtype valid, CompactSpace ↥(V i.val) :=
    fun i => isCompact_iff_compactSpace.mp ((hc.facets i.property).compact hK)
  let e := Equiv.ofBijective (developed he) (he.bijective ht)
  have hg : Continuous e := he.continuous
  exact ⟨hg.homeoOfEquivCompactToT2,fun _ => rfl⟩

end Prismatoid.Solid

end

/-! ## PrismatoidRidge -/

/-!
Polyhedral edges are nondegenerate exposed segments. The whole
intersection at each retained adjacency is such an edge. We also
identify the hull with the convex hull of the input points themselves.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain

variable {K S T : Set Space} {f g : Space → ℝ} {p : Space} {B A : Set Point}
  {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j : I}

def Ridge (K S : Set Space) := EdgeSegment S ∧ ∃ f, Aff f ∧ S = peak K f

theorem peak_inter (hp : p ∈ peak K f ∩ peak K g) :
    peak K f ∩ peak K g = peak K (f + g) := by
  have ht : p ∈ peak K (f + g) :=
    ⟨hp.1.1,fun q hq => add_le_add (hp.1.2 q hq) (hp.2.2 q hq)⟩
  ext q
  rw [mem_inter_iff,peak_iff hp.1,peak_iff hp.2,peak_iff ht,Pi.add_apply,Pi.add_apply]
  constructor
  · exact fun h => ⟨h.1.1,congrArg₂ (· + ·) h.1.2 h.2.2⟩
  · rintro ⟨hq,he⟩
    have hf := hp.1.2 q hq
    have hg := hp.2.2 q hq
    exact ⟨⟨hq,by linarith only [he,hf,hg]⟩,⟨hq,by linarith only [he,hf,hg]⟩⟩

theorem Facet.ridge (hs : Facet K S) (ht : Facet K T) (he : EdgeSegment (S ∩ T)) :
    Ridge K (S ∩ T) := by
  obtain ⟨_,_,f,hf,rfl⟩ := hs
  obtain ⟨_,_,g,hg,rfl⟩ := ht
  refine ⟨he,f+g,?_,?_⟩
  · intro a b u v h
    simp only [Pi.add_apply,hf _ _ _ _ h,hg _ _ _ _ h,smul_eq_mul]
    ring
  · obtain ⟨p,q,_,e⟩ := he
    exact peak_inter (p := p) (by rw [e]; exact left_mem_segment ℝ _ _)

theorem Embedded.ridge (he : Embedded valid V R F) (ht : Tree valid R r)
    (hc : Catalog K valid V) (h : R j i) :
    Ridge K (V i ∩ V j) ∧ EqOn (F i) (F j) (V i ∩ V j) := by
  obtain ⟨hj,hi⟩ := ht.endpoints h
  obtain ⟨hs,ha⟩ := he.uncut h
  exact ⟨(hc.facets hi).ridge (hc.facets hj) hs,ha⟩

theorem layer_convexHull (A : Set Point) (z : ℝ) :
    layer (convexHull ℝ A) z = convexHull ℝ (layer A z) := by
  apply Set.Subset.antisymm
  · rintro p ⟨a,ha,rfl⟩
    suffices convexHull ℝ A ⊆ lift z ⁻¹' convexHull ℝ (layer A z) from this ha
    apply convexHull_min
    · exact fun x hx => subset_convexHull ℝ (layer A z) (mem_image_of_mem (lift z) hx)
    intro p hp q hq u v hu hv he
    change lift z (u • p + v • q) ∈ convexHull ℝ (layer A z)
    rw [lift_aff z p q u v he]
    exact (convex_convexHull ℝ _) hp hq hu hv he
  · exact convexHull_min (image_mono (subset_convexHull ℝ A))
      (convex_layer (convex_convexHull ℝ _) _)

theorem hull_points (hb : B.Nonempty) (ha : A.Nonempty) (h : ℝ) :
    hull (convexHull ℝ B) (convexHull ℝ A) h = convexHull ℝ (layer B 0 ∪ layer A h) := by
  rw [hull_eq (convex_convexHull ℝ B) (convex_convexHull ℝ A)
    (hb.mono (subset_convexHull ℝ B)) (ha.mono (subset_convexHull ℝ A)),
    layer_convexHull,layer_convexHull,convexHull_convexHull_union_left,convexHull_convexHull_union_right]

end Prismatoid.Solid

end

/-! ## PrismatoidTheorem -/

/-!
Main statement. The input consists of two finite sets of real
coordinate pairs with full-dimensional convex hulls. The lower
cap is the prescribed base. The set of labels used, the facets
at unit height and the entire hinge tree precede ∀ h > 0.
Only the planar placement is allowed to depend on the height.

Each facet is a proper exposed face not contained in a segment.
Each ridge is an entire nondegenerate exposed segment. The cut
surface is the quotient of separate closed face copies along just
the retained ridges. The placement identifies exactly the points
of that quotient and has image homeomorphic to a closed disk.
-/

noncomputable section

namespace Prismatoid

open Set Solid Disks

/-- A planar edge unfolding of all of ∂K, with the indicated
prescribed base and lid. R parent child means the hinge is kept. -/
structure IsPetal {I : Type*} (K B A : Set Space) (valid : I → Prop)
    (V : I → Set Space) (R : I → I → Prop) (base lid : I)
    (F : I → Space → Point) : Prop where
  tree : CapTree valid R base lid
  faces : Catalog K valid V
  boundary : (⋃ i ∈ {i | valid i}, V i) = frontier K
  lower : V base = B
  upper : V lid = A
  base_hinges : ∀ ⦃i⦄, valid i → (R base i ↔ EdgeSegment (V i ∩ V base))
  whole_edges : ∀ ⦃j i⦄, R j i → Ridge K (V i ∩ V j) ∧ EqOn (F i) (F j) (V i ∩ V j)
  isometries : ∀ ⦃i⦄, valid i → Aff (F i) ∧ Rigid (F i) (V i)
  contact : ∀ ⦃i j⦄, valid i → valid j → ∀ ⦃p q⦄, p ∈ V i → q ∈ V j →
    (F i p = F j q ↔ p = q ∧ Linked V R p i j)
  embedding : Unfolds valid V R F
  disk : Disk (region V F {i | valid i})
  surface_disk : Nonempty (Cut valid V R ≃ₜ roundDisk)

theorem Solid.PetalNet.realizes {I : Type*} {valid : I → Prop} {V : I → Set Space}
    {R : I → I → Prop} {F : I → Space → Point} {i j : I} {B A : Set Point} {h : ℝ}
    (hn : PetalNet B A h valid V R i j F) (ht : CapTree valid R i j)
    (hb : Footprint B) (ha : Footprint A) (hh : 0 < h) :
    IsPetal (hull B A h) (layer B 0) (layer A h) valid V R i j F := by
  have he := hn.embedded
  have hu := he.unfolds ht.toTree hn.catalog (hull_compact hb.compact ha.compact h)
  have hd := hn.disk ht hb ha
  refine ⟨ht,hn.catalog,hn.catalog.boundary hb ha hh,hn.lower,hn.upper,hn.kept,
    fun _ _ => he.ridge ht.toTree hn.catalog,he.rigid,he.exact_contact,hu,hd,?_⟩
  obtain ⟨e,_⟩ := hu
  obtain ⟨d⟩ := hd
  exact ⟨e.trans d⟩

/-- One edge unfolding for every positive height, for every
pair of convex polygons. The same physical hinges work at all
heights. In particular no restriction on their overlap is needed. -/
theorem edge_unfolding (b a : Finset Point)
    (hb : (interior (convexHull ℝ (b : Set Point))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Point))).Nonempty) :
    ∃ (valid : FaceId → Prop) (V : FaceId → Set Space) (R : FaceId → FaceId → Prop),
      CapTree valid R .base .lid ∧
      ∀ h : ℝ, 0 < h → ∃ F : FaceId → Space → Point,
        IsPetal (convexHull ℝ (layer (b : Set Point) 0 ∪ layer (a : Set Point) h))
          (layer (convexHull ℝ (b : Set Point)) 0) (layer (convexHull ℝ (a : Set Point)) h)
          valid (fun i => stretch h '' V i) R .base .lid F := by
  have hB := Footprint.of_interior b hb
  have hA := Footprint.of_interior a ha
  obtain ⟨valid,V,R,ht,hw⟩ := uniform_petal hB hA
  refine ⟨valid,V,R,ht,fun h hh => ?_⟩
  obtain ⟨F,hn⟩ := hw h hh
  rw [← hull_points (convexHull_nonempty_iff.mp hB.nonempty)
    (convexHull_nonempty_iff.mp hA.nonempty) h]
  exact ⟨F,hn.realizes ht hB hA hh⟩

end Prismatoid

end

/-! ## PrismatoidAffine -/

/-!
Conversions between the barycentric and bundled notions of affine
map. A nonempty open set determines an affine map.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

open scoped Topology

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
  {f : E → D}

theorem Aff.translate (hf : Aff f) (p q : E) : f (p+q) = f p + f q - f 0 := by
  have h := hf p q (1/2) (1/2) (by norm_num)
  rw [← smul_add] at h
  have ht := hf (p+q) 0 (1/2) (1/2) (by norm_num)
  rw [smul_zero,add_zero,h] at ht
  have he := congrArg (fun a => (2 : ℝ) • a) ht
  simp only [smul_add,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] at he
  exact eq_sub_of_add_eq he.symm

def Aff.map (hf : Aff f) : E →ᵃ[ℝ] D where
  toFun := f
  linear := {
    toFun := fun x => f x - f 0
    map_add' := fun x y => by rw [hf.translate]; abel
    map_smul' := by
      intro t x
      have h := hf x 0 t (1-t) (by ring)
      rw [smul_zero,add_zero] at h
      simp only [RingHom.id_apply,h,sub_smul,one_smul,smul_sub]
      abel }
  map_vadd' := by
    intro p v
    change f (v+p) = f v - f 0 + f p
    rw [hf.translate]
    abel

theorem Aff.step (hf : Aff f) (p q : E) (t : ℝ) :
    f (p+t • (q-p)) = f p+t • (f q-f p) := by
  have h := hf p q (1-t) t (sub_add_cancel ..)
  rw [sub_smul,one_smul,sub_smul,one_smul] at h
  simpa only [smul_sub,← add_sub_assoc,add_sub_right_comm p,add_sub_right_comm (f p)] using h

theorem Aff.bijective [FiniteDimensional ℝ E] {g : E → E} (hg : Aff g)
    (hs : Function.Surjective g) : Function.Bijective g :=
  ⟨hg.map.linear_injective_iff.mp
    (LinearMap.injective_iff_surjective.mpr (hg.map.linear_surjective_iff.mpr hs)),hs⟩

theorem Aff.small {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {o : X} (ho : o ∈ interior S) (x y : X) :
    ∃ t : ℝ, 0 < t ∧ o+t • (x-o) ∈ S ∧ o+t • (y-o) ∈ S := by
  have h (p : X) : {t : ℝ | o+t • (p-o) ∈ S} ∈ 𝓝 (0 : ℝ) := by
    have hc : Continuous fun t : ℝ => o+t • (p-o) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (by simpa using ho))
  obtain ⟨t,ht,h₁,h₂⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))
      (nhdsWithin_le_nhds (Filter.inter_mem (h x) (h y))))
  exact ⟨t,ht.1,h₁,h₂⟩

theorem Aff.unique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {F G : X → D} (hf : Aff F) (hg : Aff G) (hi : (interior S).Nonempty)
    (he : EqOn F G S) : F = G := by
  have h : hf.map = hg.map := AffineMap.ext_on
    (affineSpan_eq_top_of_nonempty_interior
      (hi.mono (interior_mono (subset_convexHull ℝ S)))) he
  exact congrArg (fun a : X →ᵃ[ℝ] D => ⇑a) h

end Prismatoid.Solid

end

/-! ## PrismatoidPanel -/

/-!
Three coordinates for one facet. The first two are its developed
planar coordinates. The last is the signed slack of a supporting
inequality. They define an affine bijection on the entire ambient
space, even though rigidity was assumed only on the closed facet.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {K W : Set Space} {F : Space → Point} {p : Space}

structure SupportPlane (K W : Set Space) (g : Space → ℝ) : Prop where
  aff : Aff g
  nn : ∀ ⦃p⦄, p ∈ K → 0 ≤ g p
  zero : ∀ ⦃p⦄, p ∈ W ↔ p ∈ K ∧ g p = 0
  pos : ∃ p ∈ K, 0 < g p

theorem support_of_peak {f : Space → ℝ} (hf : Aff f)
    (hp : p ∈ peak K f) (hn : peak K f ≠ K) : ∃ g, SupportPlane K (peak K f) g := by
  refine ⟨fun q => f p-f q,⟨?_,fun _ h => sub_nonneg.mpr (hp.2 _ h),?_,?_⟩⟩
  · intro a b u v e
    simp only [hf _ _ _ _ e,smul_eq_mul]
    linarith only [congrArg (fun r => r*f p) e]
  · intro q
    simp only [peak_iff hp,sub_eq_zero,eq_comm (a := f p)]
  · obtain ⟨q,hq,hq'⟩ := Set.not_subset.mp (mt (Set.Subset.antisymm (peak_subset K f)) hn)
    exact ⟨q,hq,sub_pos.mpr ((hp.2 _ hq).lt_of_ne (fun h => hq' ((peak_iff hp).mpr ⟨hq,h⟩)))⟩

theorem Facet.support (he : Facet K W) : ∃ g, SupportPlane K W g := by
  obtain ⟨p,hp⟩ := he.nonempty
  obtain ⟨_,hn,f,hf,rfl⟩ := he
  exact support_of_peak hf hp hn

structure Panel (K W : Set Space) (F : Space → Point) where
  facet : Facet K W
  g : Space → ℝ
  side : SupportPlane K W g
  aff : Aff F
  rigid : Rigid F W
  body : Disks.Body (F '' W)

theorem Facet.panel (he : Facet K W) (hk : IsCompact K) (hc : Convex ℝ K)
    (hf : Aff F) (hr : Rigid F W) : Nonempty (Panel K W F) := by
  obtain ⟨g,hs⟩ := he.support
  exact ⟨⟨he,g,hs,hf,hr,he.image_body hk hc hf hr⟩⟩

namespace Panel

variable (P : Panel K W F)

def coords (p : Space) : Space := (F p,P.g p)

theorem coords_aff : Aff P.coords := by
  intro a b u v e
  exact Prod.ext (P.aff _ _ _ _ e) (P.side.aff _ _ _ _ e)

theorem zero_level (x : Point) : ∃ p, P.coords p = (x,0) := by
  obtain ⟨o,ho⟩ := P.body.inside
  obtain ⟨t,ht,h,_⟩ := Aff.small ho x x
  obtain ⟨a,ha,rfl⟩ := interior_subset ho
  obtain ⟨b,hb,hb'⟩ := h
  refine ⟨a+t⁻¹ • (b-a),?_⟩
  rw [P.coords_aff.step]
  change (F a,P.g a) + t⁻¹ • ((F b,P.g b)-(F a,P.g a)) = (x,0)
  rw [(P.side.zero.mp ha).2,(P.side.zero.mp hb).2,hb']
  ext <;> simp [ht.ne']

theorem bijective : Function.Bijective P.coords := by
  apply P.coords_aff.bijective
  rintro ⟨x,z⟩
  obtain ⟨w,_,hw⟩ := P.side.pos
  obtain ⟨a,ha⟩ := P.zero_level x
  obtain ⟨b,hb⟩ := P.zero_level (F w)
  refine ⟨a+(b+(z/P.g w) • (w-b))-b,?_⟩
  have hs (p q : Space) : P.coords (p-q) = P.coords p-P.coords q+P.coords 0 := by
    have h := P.coords_aff.translate (p-q) q
    rw [sub_add_cancel] at h
    rw [h]
    abel
  rw [hs,P.coords_aff.translate,P.coords_aff.step,ha,hb]
  change ((x,0)+((F w,0)+(z/P.g w) • ((F w,P.g w)-(F w,0)))-P.coords 0)
    -(F w,0)+P.coords 0 = (x,z)
  ext <;> simp [div_mul_cancel₀ _ hw.ne'] <;> ring

def frame : Space ≃ Space := Equiv.ofBijective P.coords P.bijective

theorem frame_aff : Aff P.frame.symm :=
  P.coords_aff.inverse P.frame.symm_apply_apply P.frame.apply_symm_apply

def back (x : Point) : Space := P.frame.symm (x,0)

theorem back_aff : Aff P.back := P.frame_aff.comp (lift_aff 0)

theorem coords_back (x : Point) : P.coords (P.back x) = (x,0) :=
  P.frame.apply_symm_apply _

theorem project (x : Point) : F (P.back x) = x := congrArg Prod.fst (P.coords_back x)

theorem level (x : Point) : P.g (P.back x) = 0 := congrArg Prod.snd (P.coords_back x)

theorem unproject (h : P.g p = 0) : P.back (F p) = p := by
  apply P.bijective.1
  rw [P.coords_back,coords,h]

theorem back_on (hp : p ∈ W) : P.back (F p) = p := P.unproject (P.side.zero.mp hp).2

theorem preimage : F '' W = P.back ⁻¹' K := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [mem_preimage,P.back_on hp]
    exact (P.side.zero.mp hp).1
  · exact fun h => ⟨_,P.side.zero.mpr ⟨h,P.level x⟩,P.project x⟩

end Panel

end Prismatoid.Solid

end

/-! ## PrismatoidPlaneMap -/

/-!
The inverse development of a closed facet extends to an isometry
of its whole plane. An affine equation valid on a facet is valid
on that entire plane.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {K S T : Set Space} {F G : Space → Point} {p q : Space}
  {f g : Space → ℝ} {a b : Point}

theorem Aff.offset (hf : Aff f) (p q r : Space) (t : ℝ) :
    f (p+t • (q-r)) = f p+t*(f q-f r) := by
  have h := hf.additive (q-r) r
  rw [sub_add_cancel] at h
  rw [hf.additive,hf.scaling,show f (q-r) = f q-f r+f 0 by linarith only [h]]
  ring

theorem Panel.congruent (P : Panel K S F) (a b : Point) :
    square (P.back a-P.back b) = FanMotion.sq (a-b) := by
  obtain ⟨o,ho⟩ := P.body.inside
  obtain ⟨t,ht,ha,hb⟩ := Aff.small ho a b
  have hm : ∀ x ∈ F '' S, P.back x ∈ S := by
    rintro _ ⟨p,hp,rfl⟩
    rwa [P.back_on hp]
  have h := (P.rigid _ (hm _ ha) _ (hm _ hb)).symm
  rw [P.project,P.project,P.back_aff.step,P.back_aff.step,add_sub_add_left_eq_sub,
    ← smul_sub,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,← smul_sub,
    sub_sub_sub_cancel_right] at h
  have h₁ (p : Space) : square (t • p) = t^2*square p := by
    simp only [square,FanMotion.sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have h₂ (x : Point) : FanMotion.sq (t • x) = t^2*FanMotion.sq x := by
    simp only [FanMotion.sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [h₁,h₂] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 ht.ne') h

theorem Panel.extend (P : Panel K S F) (hf : Aff f) (hg : Aff g)
    (hw : EqOn f g S) (hp : P.g p = 0) : f p = g p := by
  have he : (f ∘ P.back) = (g ∘ P.back) := by
    refine (hf.comp P.back_aff).unique (hg.comp P.back_aff) P.body.inside ?_
    rintro _ ⟨x,hx,rfl⟩
    simp only [Function.comp_apply,P.back_on hx]
    exact hw hx
  have h := congrFun he (F p)
  rwa [Function.comp_apply,Function.comp_apply,P.unproject hp] at h

theorem Panel.ratio (P : Panel K S F) (hf : Aff f)
    (hw : ∀ p ∈ S, f p = 0) (hq : P.g q ≠ 0) (p : Space) :
    f p = f q/P.g q*P.g p := by
  obtain ⟨a,ha⟩ := P.facet.nonempty
  let t := P.g p/P.g q
  have ha' : P.g a = 0 := (P.side.zero.mp ha).2
  have hz : P.g (p+t • (a-q)) = 0 := by
    rw [P.side.aff.offset,ha',zero_sub,mul_neg,show t*P.g q = P.g p from div_mul_cancel₀ _ hq]
    ring
  have he := P.extend hf (g := fun _ => 0) (by intro x y u v _; simp)
    (fun _ h => hw _ h) hz
  rw [hf.offset,hw a ha] at he
  calc
    _ = t*f q := by linarith only [he]
    _ = _ := by unfold t; ring

theorem Panel.maximal (P : Panel K S F) (Q : Panel K T G) (h : S ⊆ T) : S = T := by
  obtain ⟨q,hq,hq'⟩ := P.side.pos
  have he := P.ratio Q.side.aff (fun _ hp => (Q.side.zero.mp (h hp)).2) hq'.ne'
  have h₁ : Q.g q ≠ 0 := by
    intro hz
    obtain ⟨p,_,hp⟩ := Q.side.pos
    rw [he p,hz,zero_div,zero_mul] at hp
    exact lt_irrefl _ hp
  refine Set.Subset.antisymm h fun p hp => P.side.zero.mpr ⟨(Q.side.zero.mp hp).1,?_⟩
  exact (mul_eq_zero.mp ((he p).symm.trans (Q.side.zero.mp hp).2)).resolve_left
    (div_ne_zero h₁ hq'.ne')

theorem Panel.apart (P : Panel K S F) (Q : Panel K T G) (hn : S ≠ T) :
    ∃ p ∈ S, 0 < Q.g p := by
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp (mt (P.maximal Q) hn)
  have h := (P.side.zero.mp hp).1
  exact ⟨p,hp,(Q.side.nn h).lt_of_ne (fun e => hp' (Q.side.zero.mpr ⟨h,e.symm⟩))⟩

end Prismatoid.Solid

end

/-! ## PrismatoidTriple -/

/-!
A nontrivial edge has at most two incident facets. On the first
facet the other two supporting equations are proportional, since
both vanish on a common line. Extending that equality to space
would express the third slack as a positive combination of the
first two, contradicting maximality of the third facet.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Disks

variable {K S T U : Set Space} {F G H : Space → Point} {a b c : Point}
  {p q r : Space} {f g : Point → ℝ}

theorem Aff.vanish (hf : Aff f) (ha : f a = 0) (hb : f b = 0) (t : ℝ) :
    f (AffineMap.lineMap a b t) = 0 := by
  rw [AffineMap.lineMap_apply_module,hf _ _ _ _ (sub_add_cancel ..),ha,hb]
  simp

theorem Aff.three (hf : Aff f) (hg : Aff g) (hn : a ≠ b) (ha : f a = 0)
    (hb : f b = 0) (hc : f c ≠ 0) (h₁ : g a = 0) (h₂ : g b = 0) (h₃ : g c = 0) :
    ∀ p, g p = 0 := by
  obtain ⟨x,hx⟩ := Directions.same_projection a b
  have h : proj x c ≠ proj x a := by
    intro he
    obtain ⟨t,rfl⟩ := on_line hn hx he
    exact hc (hf.vanish ha hb t)
  let Z := g ⁻¹' {0}
  have hz : Convex ℝ Z := hg.convex_preimage (convex_singleton _)
  have hi := noncollinear hz (show a ∈ Z from h₁) (show b ∈ Z from h₂)
    (show c ∈ Z from h₃) hn hx h
  have he := hg.unique (G := fun _ => 0) (by intro u v _ _ _; simp) hi (fun _ hp => hp)
  exact fun p => congrFun he p

theorem Panel.proportional (P : Panel K S F) (Q : Panel K T G) (R : Panel K U H)
    (hn : p ≠ q) (hp : p ∈ S ∩ T ∩ U) (hq : q ∈ S ∩ T ∩ U)
    (hr : r ∈ S) (hr' : Q.g r ≠ 0) :
    ∀ x ∈ S, R.g x = R.g r/Q.g r*Q.g x := by
  let k := R.g r/Q.g r
  let g := fun x => R.g x-k*Q.g x
  have hg : Aff g := by
    intro a b u v e
    simp only [g,R.side.aff _ _ _ _ e,Q.side.aff _ _ _ _ e,smul_eq_mul]
    ring
  have hz : ∀ x ∈ S ∩ T ∩ U, (Q.g ∘ P.back) (F x) = 0 ∧ (g ∘ P.back) (F x) = 0 := by
    intro x hx
    simp [g,P.back_on hx.1.1,(Q.side.zero.mp hx.1.2).2,(R.side.zero.mp hx.2).2]
  have h : ∀ x, (g ∘ P.back) x = 0 :=
    (Q.side.aff.comp P.back_aff).three (hg.comp P.back_aff)
      (fun he => hn (P.rigid.inj hp.1.1 hq.1.1 he)) (hz p hp).1 (hz q hq).1
      (c := F r) (by simpa only [Function.comp_apply,P.back_on hr] using hr')
      (hz p hp).2 (hz q hq).2 (by
        simp only [Function.comp_apply,P.back_on hr,g,k,div_mul_cancel₀ _ hr',sub_self])
  intro x hx
  have he := h (F x)
  rw [Function.comp_apply,P.back_on hx] at he
  exact sub_eq_zero.mp he

theorem Panel.triple (P : Panel K S F) (Q : Panel K T G) (R : Panel K U H)
    (hst : S ≠ T) (hsu : S ≠ U) (htu : T ≠ U) : (S ∩ T ∩ U).Subsingleton := by
  intro p hp q hq
  by_contra hn
  obtain ⟨a,ha,ha'⟩ := P.apart Q hst
  obtain ⟨b,hb,hb'⟩ := Q.apart P hst.symm
  let k := R.g a/Q.g a
  let g := fun x => R.g x-k*Q.g x
  have hg : Aff g := by
    intro x y u v e
    simp only [g,R.side.aff _ _ _ _ e,Q.side.aff _ _ _ _ e,smul_eq_mul]
    ring
  have hw (x) (hx : x ∈ S) : g x = 0 :=
    sub_eq_zero.mpr (P.proportional Q R hn hp hq ha ha'.ne' x hx)
  have hk : 0 ≤ k := div_nonneg (R.side.nn (P.side.zero.mp ha).1) ha'.le
  have hg' : 0 < g b := by
    have h : 0 < R.g b := by
      refine (R.side.nn (Q.side.zero.mp hb).1).lt_of_ne fun e => ?_
      have hz : g b = 0 := by simp [g,(Q.side.zero.mp hb).2,← e]
      apply htu
      apply Q.maximal R
      intro x hx
      have he := P.ratio hg hw hb'.ne' x
      simp only [g,(Q.side.zero.mp hx).2,hz,zero_div,zero_mul,mul_zero,sub_zero] at he
      exact R.side.zero.mpr ⟨(Q.side.zero.mp hx).1,he⟩
    simpa only [g,(Q.side.zero.mp hb).2,mul_zero,sub_zero] using h
  apply hsu.symm
  apply R.maximal P
  intro x hx
  obtain ⟨hK,hz⟩ := R.side.zero.mp hx
  have he := P.ratio hg hw hb'.ne' x
  have hle : g x ≤ 0 := sub_nonpos.mpr (hz.le.trans (mul_nonneg hk (Q.side.nn hK)))
  refine P.side.zero.mpr ⟨hK,(P.side.nn hK).antisymm' ?_⟩
  by_contra! hx'
  exact hle.not_gt (he.symm ▸ mul_pos (div_pos hg' hb') hx')

end Prismatoid.Solid

end

/-! ## PrismatoidIntersection -/

/-!
Two distinct facets intersect in at most a segment. Their common
points can only map to the boundaries of the two developed pieces.
Only the relative interiors of actual two-face edges will become
interior points in a net.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {K S T : Set Space} {F G : Space → Point} {p q z : Space}

theorem SupportPlane.positive {g : Space → ℝ} (h : SupportPlane K S g)
    (hp : p ∈ interior K) : 0 < g p := by
  obtain ⟨q,_,hq⟩ := h.pos
  have hh : p ∈ K := interior_subset hp
  refine (h.nn hh).lt_of_ne fun e => ?_
  have he : p ∈ peak K (-g) :=
    ⟨hh,fun x hx => neg_le_neg (e.symm.le.trans (h.nn hx))⟩
  have hf : Aff (-g) := by intro x y u v h'; simp [h.aff _ _ _ _ h',mul_neg,add_comm]
  have hz := hf.local_constant he hp q
  exact hq.ne' ((neg_injective (G := ℝ) hz).trans e.symm)

theorem Panel.active {g : Space → ℝ} (P : Panel K S F) (Q : SupportPlane K T g)
    (hp : p ∈ S) (hi : F p ∈ interior (F '' S)) (hq : p ∈ T) : S ⊆ T := by
  intro q hq'
  have hK := (P.side.zero.mp hq').1
  refine Q.zero.mpr ⟨hK,?_⟩
  by_contra hn
  have hq'' := (Q.nn hK).lt_of_ne (Ne.symm hn)
  obtain ⟨t,ht,h,_⟩ := Aff.small hi (F p+(F p-F q)) 0
  rw [add_sub_cancel_left,P.preimage,mem_preimage] at h
  have he := Q.nn h
  have hs : P.back (F p+t • (F p-F q)) = p+t • (p-q) := by
    rw [add_comm (F p) (t • _),show t • (F p-F q) + F p =
      F p+(-t) • (F q-F p) by module,P.back_aff.step,P.back_on hp,P.back_on hq']
    module
  rw [hs,Q.aff.offset,(Q.zero.mp hq).2,zero_sub,mul_neg,zero_add] at he
  exact (neg_neg_of_pos (mul_pos ht hq'')).not_ge he

theorem Panel.only (P : Panel K S F) (Q : Panel K T G) (hp : p ∈ S)
    (hi : F p ∈ interior (F '' S)) (hq : p ∈ T) : S = T :=
  P.maximal Q (P.active Q.side hp hi hq)

theorem Panel.inter_frontier (P : Panel K S F) (Q : Panel K T G) (hne : S ≠ T) :
    F '' (S ∩ T) ⊆ frontier (F '' S) := by
  rintro _ ⟨p,⟨hp,hp'⟩,rfl⟩
  exact ⟨subset_closure (mem_image_of_mem _ hp),fun hi => hne (P.only Q hp hi hp')⟩

theorem Panel.inter_segment (P : Panel K S F) (Q : Panel K T G) (hk : IsCompact K)
    (hc : Convex ℝ K) (hne : S ≠ T) (hm : (S ∩ T).Nonempty) :
    ∃ a b : Space, S ∩ T = segment ℝ a b := by
  have hv := (P.facet.convex hc).inter (Q.facet.convex hc)
  have hv' := P.aff.convex_image hv
  have hw : ¬Events.Full (F '' (S ∩ T)) := by
    intro h
    obtain ⟨x,hx⟩ := Disks.full_inside hv' h
    exact (P.inter_frontier Q hne (interior_subset hx)).2
      (interior_mono (image_mono inter_subset_left) hx)
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,he⟩ :=
    thin_if_not_full (((P.facet.compact hk).inter (Q.facet.compact hk)).image P.aff.continuous_point)
      hv' (hm.image F) hw
  rw [← P.aff.segment] at he
  have hs := hv.segment_subset ha hb
  refine ⟨a,b,Set.Subset.antisymm (fun p hp => ?_) hs⟩
  obtain ⟨q,hq,hq'⟩ := he (mem_image_of_mem _ hp)
  exact P.rigid.inj (hs hq).1 hp.1 hq' ▸ hq

theorem SupportPlane.open_edge {g : Space → ℝ} (h : SupportPlane K S g)
    (hp : p ∈ K) (hq : q ∈ K) (hz : z ∈ openSegment ℝ p q) (hs : z ∈ S) :
    p ∈ S ∧ q ∈ S := by
  obtain ⟨u,v,hu,hv,e,rfl⟩ := hz
  have he := (h.zero.mp hs).2
  rw [h.aff _ _ _ _ e,smul_eq_mul,smul_eq_mul] at he
  have h₁ := mul_nonneg hu.le (h.nn hp)
  have h₂ := mul_nonneg hv.le (h.nn hq)
  exact ⟨h.zero.mpr ⟨hp,(mul_eq_zero.mp (show u*g p = 0 by linarith)).resolve_left hu.ne'⟩,
    h.zero.mpr ⟨hq,(mul_eq_zero.mp (show v*g q = 0 by linarith)).resolve_left hv.ne'⟩⟩

end Prismatoid.Solid

end

/-! ## PrismatoidLayout -/

/-!
The hull is the intersection of its finitely many facet halfspaces.
Pulling them back by the inverse of each development gives a finite
halfplane description of each planar polygon.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

/-- A closed segment from a point of S to one outside S meets ∂S. -/
theorem crosses_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {p q : E} (hp : p ∈ S) (hq : q ∉ S) :
    ∃ w ∈ segment ℝ p q, w ∈ frontier S := by
  have h : segment ℝ p q ⊆ closure S ∪ (interior S)ᶜ :=
    fun _ _ => or_iff_not_imp_left.mpr fun hn hi => hn (subset_closure (interior_subset hi))
  obtain ⟨w,hw,h₁,h₂⟩ := isPreconnected_closed_iff.mp (convex_segment p q).isPreconnected
    _ _ isClosed_closure isOpen_interior.isClosed_compl h
    ⟨_,left_mem_segment _ _ _,subset_closure hp⟩
    ⟨_,right_mem_segment _ _ _,fun hi => hq (interior_subset hi)⟩
  exact ⟨w,hw,h₁,h₂⟩

structure Layout {I : Type*} (K : Set Space) (valid : I → Prop) (V : I → Set Space)
    (R : I → I → Prop) (r : I) (F : I → Space → Point) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  inside : (interior K).Nonempty
  tree : Tree valid R r
  faces : Catalog K valid V
  boundary : (⋃ i ∈ {i | valid i}, V i) = frontier K
  embedded : Embedded valid V R F

namespace Layout

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

def panel (hi : valid i) : Panel K (V i) (F i) :=
  Classical.choice ((M.faces.facets hi).panel M.compact M.convex
    (M.embedded.rigid hi).1 (M.embedded.rigid hi).2)

include M

theorem ne (hi : valid i) (hj : valid j) (hn : i ≠ j) : V i ≠ V j :=
  fun e => hn ((M.faces.covers (V j) (M.faces.facets hj)).unique ⟨hi,e⟩ ⟨hj,rfl⟩)

theorem subset (hi : valid i) : V i ⊆ K := fun _ hp => ((M.panel hi).side.zero.mp hp).1

theorem body (hi : valid i) : Disks.Body (placed V F i) := (M.panel hi).body

omit M in
theorem part (hi : valid i) : placed V F i ⊆ region V F {i | valid i} :=
  fun _ h => mem_iUnion₂.mpr ⟨i,hi,h⟩

theorem segment_of_meet (hi : valid i) (hj : valid j) (hn : i ≠ j)
    (hm : (V i ∩ V j).Nonempty) : ∃ a b : Space, V i ∩ V j = segment ℝ a b :=
  (M.panel hi).inter_segment (M.panel hj) M.compact M.convex (M.ne hi hj hn) hm

theorem triple (hi : valid i) (hj : valid j) (hk : valid k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (V i ∩ V j ∩ V k).Subsingleton :=
  (M.panel hi).triple (M.panel hj) (M.panel hk)
    (M.ne hi hj hij) (M.ne hi hk hik) (M.ne hj hk hjk)

theorem edge_pair (hi : valid i) (hj : valid j) (hk : valid k) (hij : i ≠ j)
    (hn : p ≠ q) (hp : p ∈ V i ∩ V j) (hq : q ∈ V i ∩ V j)
    (hz : z ∈ openSegment ℝ p q) (h : z ∈ V k) : i = k ∨ j = k := by
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := (M.panel hk).side.open_edge (M.subset hi hp.1) (M.subset hi hq.1) hz h
  exact hn (M.triple hi hj hk hij hh.1 hh.2 ⟨hp,h₁⟩ ⟨hq,h₂⟩)

theorem one (hi : valid i) (hj : valid j) (hp : p ∈ V i) (hp' : p ∈ V j)
    (h : F i p ∈ interior (placed V F i)) : i = j := by
  by_contra hn
  exact M.ne hi hj hn ((M.panel hi).only (M.panel hj) hp h hp')

theorem no_overlap (hi : valid i) (hj : valid j) (hn : i ≠ j) :
    Disjoint (interior (placed V F i)) (placed V F j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp,rfl⟩ := interior_subset hx
  obtain ⟨q,hq,e⟩ := hy
  obtain ⟨rfl,_⟩ := (M.embedded.exact_contact hi hj hp hq).mp e.symm
  exact hn (M.one hi hj hp hq hx)

theorem halfspaces : K = {p | ∀ i : Subtype valid, 0 ≤ (M.panel i.property).g p} := by
  ext p
  refine ⟨fun hp i => (M.panel i.property).side.nn hp,fun hp => ?_⟩
  by_contra hn
  obtain ⟨q,hq⟩ := M.inside
  obtain ⟨z,hz,hf⟩ := crosses_frontier (interior_subset hq) hn
  rw [← M.boundary] at hf
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp hf
  have h := (M.panel hi).side
  have he := (h.zero.mp hz').2
  obtain ⟨u,v,hu,hv,e,rfl⟩ := hz
  rw [h.aff _ _ _ _ e,smul_eq_mul,smul_eq_mul] at he
  have h₀ : u = 0 := by
    by_contra h'
    exact (add_pos_of_pos_of_nonneg (mul_pos (hu.lt_of_ne (Ne.symm h')) (h.positive hq))
      (mul_nonneg hv (hp ⟨i,hi⟩))).ne' he
  rw [h₀,show v = 1 by linarith,zero_smul,one_smul,zero_add] at hz'
  exact hn (M.subset hi hz')

theorem halfplanes (hi : valid i) :
    placed V F i =
      {x | ∀ j : Subtype valid, 0 ≤ (M.panel j.property).g ((M.panel hi).back x)} := by
  change F i '' V i = _
  rw [(M.panel hi).preimage]
  ext x
  exact Set.ext_iff.mp M.halfspaces ((M.panel hi).back x)

end Layout

end Prismatoid.Solid

end

/-! ## PrismatoidOpenHinge -/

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

end

/-! ## PrismatoidInterior -/

/-!
The interior of the net is exactly the union of the face interiors
and the open retained edges. The induction also covers a vertex
where several leaves meet.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Disks

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

theorem interior_when_alone {S T : Set Point} (ht : IsClosed T)
    (h : x ∈ interior (S ∪ T)) (hn : x ∉ T) : x ∈ interior S := by
  have hs : interior (S ∪ T) ∩ Tᶜ ⊆ S :=
    fun _ hy => (interior_subset hy.1).resolve_right hy.2
  exact interior_maximal hs (isOpen_interior.inter ht.isOpen_compl) ⟨h,hn⟩

theorem leaf_interior {S T U : Set Point} {a b : Point} (hs : Body S) (ht : Body T)
    (hu : IsClosed U) (ht' : T ⊆ U) (hne : a ≠ b) (he : S ∩ T = segment ℝ a b)
    (he' : S ∩ U ⊆ T) (h : x ∈ interior (S ∪ U)) :
    x ∈ interior S ∨ x ∈ interior U ∨ x ∈ openSegment ℝ a b := by
  by_cases h₁ : x ∈ S
  · by_cases h₂ : x ∈ U
    · right; right
      have hl := end_exposed hs ht hu ht' hne he he'
      have hr := end_exposed hs ht hu ht' hne.symm (he.trans (segment_symm ℝ a b)) he'
      exact mem_openSegment_of_ne_left_right (fun e => hl (e.symm ▸ h))
        (fun e => hr (e.symm ▸ h)) (he ▸ (show x ∈ S ∩ T from ⟨h₁,he' ⟨h₁,h₂⟩⟩))
    · exact Or.inl (interior_when_alone hu h h₂)
  · rw [union_comm] at h
    exact Or.inr (Or.inl (interior_when_alone hs.compact.isClosed h h₁))

theorem Aff.open_image {f : Space → Point} (hf : Aff f) (a b : Space) :
    f '' openSegment ℝ a b = openSegment ℝ (f a) (f b) := by
  ext x
  constructor
  · rintro ⟨_,⟨u,v,hu,hv,he,rfl⟩,rfl⟩
    exact ⟨u,v,hu,hv,he,(hf _ _ _ _ he).symm⟩
  · rintro ⟨u,v,hu,hv,he,rfl⟩
    exact ⟨_,⟨u,v,hu,hv,he,rfl⟩,hf _ _ _ _ he⟩

theorem Tree.distinct (ht : Tree valid R r) (h : R j i) : i ≠ j := by
  intro e
  subst j
  exact lt_irrefl _ ((ht.wellFounded.apply i).rank_lt_of_rel h)

def regular (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop)
    (F : I → Space → Point) (x : Point) : Prop :=
  (∃ i, valid i ∧ x ∈ interior (placed V F i)) ∨
  ∃ j i, R j i ∧ ∃ p q, p ≠ q ∧ V i ∩ V j = segment ℝ p q ∧ x ∈ F i '' openSegment ℝ p q

namespace Layout

include M

theorem hinge_shape (h : R j i) (hn : p ≠ q) (he : V i ∩ V j = segment ℝ p q) :
    F i p ≠ F i q ∧ placed V F i ∩ placed V F j = segment ℝ (F i p) (F i q) := by
  obtain ⟨hj,hi⟩ := M.tree.endpoints h
  obtain ⟨hf,hr⟩ := M.embedded.rigid hi
  have hp : p ∈ V i ∩ V j := he.symm ▸ left_mem_segment ℝ _ _
  have hq : q ∈ V i ∩ V j := he.symm ▸ right_mem_segment ℝ _ _
  rw [hinge_image M.embedded h hi hj,he,hf.segment]
  exact ⟨fun e => hn (hr.inj hp.1 hq.1 e),rfl⟩

theorem regular_inside (h : regular valid V R F x) : x ∈ interior (region V F {i | valid i}) := by
  rcases h with ⟨i,hi,hx⟩ | ⟨j,i,h,p,q,hn,he,hx⟩
  · exact interior_mono (part hi) hx
  · obtain ⟨hj,hi⟩ := M.tree.endpoints h
    obtain ⟨hn',he'⟩ := M.hinge_shape h hn he
    rw [(M.panel hi).aff.open_image] at hx
    exact interior_mono (union_subset (part hi) (part hj))
      (inside_hinge (M.body hi) (M.body hj) hn' he' hx)

theorem inside_part (s : Finset I) (hs : hereditary R s) (hv : ∀ i ∈ s, valid i) (hr : r ∈ s)
    (hx : x ∈ interior (region V F s)) : regular valid V R F x := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : (s.erase r).Nonempty
    · obtain ⟨i,hi,hi',hmax⟩ := M.tree.deepest hn
      obtain ⟨j,hj,_⟩ := M.tree.unique_parent (hv i hi) hi'
      have hs' : hereditary R (s.erase i : Finset I) := by
        intro k l hk h
        have hm := (Finset.mem_erase.mp hk).2
        exact Finset.mem_erase.mpr ⟨fun e => hmax _ hm (e ▸ h),hs hm h⟩
      have hv' (k) (hk : k ∈ s.erase i) : valid k := hv _ (Finset.mem_erase.mp hk).2
      have hr' := Finset.mem_erase.mpr ⟨hi'.symm,hr⟩
      have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨fun e => hmax i hi (e ▸ hj),hs hi hj⟩
      have hu : IsCompact (region V F (s.erase i)) :=
        (s.erase i).isCompact_biUnion (fun k hk => (M.body (hv' _ hk)).compact)
      have hin : placed V F j ⊆ region V F (s.erase i) :=
        fun _ hp => mem_iUnion₂.mpr ⟨j,hj',hp⟩
      obtain ⟨p,q,hn',he⟩ := (M.embedded.uncut hj).1
      obtain ⟨hne,hmeet⟩ := M.hinge_shape hj hn' he
      have hleaf := M.tree.leaf_contact M.embedded hs' hv' (Finset.notMem_erase i s) hj
      rw [region_erase V F hi] at hx
      rcases leaf_interior (M.body (hv _ hi)) (M.body (hv' _ hj')) hu.isClosed hin hne hmeet
        hleaf hx with h | h | h
      · exact Or.inl ⟨_,hv _ hi,h⟩
      · exact ih _ (Finset.erase_ssubset hi) hs' hv' hr' h
      · exact Or.inr ⟨_,_,hj,p,q,hn',he,by rwa [(M.panel (hv _ hi)).aff.open_image]⟩
    · have h : s = {r} := by
        ext i
        rw [Finset.mem_singleton]
        exact ⟨fun hi => Classical.byContradiction fun h => hn ⟨i,Finset.mem_erase.mpr ⟨h,hi⟩⟩,
          fun e => e.symm ▸ hr⟩
      rw [h] at hx
      exact Or.inl ⟨r,M.tree.root_valid,by simpa [region] using hx⟩

theorem interior_iff : x ∈ interior (region V F {i | valid i}) ↔ regular valid V R F x := by
  refine ⟨fun hx => ?_,M.regular_inside⟩
  have hs : hereditary R {i | valid i} := fun _ _ _ h => (M.tree.endpoints h).1
  have hm := M.tree.finite
  have h₀ : (hm.toFinset : Set I) = {i | valid i} := hm.coe_toFinset
  exact M.inside_part hm.toFinset (by rwa [h₀]) (fun _ h => hm.mem_toFinset.mp h)
    (hm.mem_toFinset.mpr M.tree.root_valid) (by rwa [h₀])

end Layout

end Prismatoid.Solid

end

/-! ## PrismatoidJoint -/

/-!
A shared point that remains inside the net has to belong to a
retained edge. In particular no interior point is duplicated when
the net is folded back to the surface.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

include M


theorem inside_joint (hi : valid i) (hj : valid j) (hne : i ≠ j) (hp : p ∈ V i ∩ V j)
    (hx : F i p ∈ interior (region V F {i | valid i})) :
    (R i j ∨ R j i) ∧ ∃ a b, a ≠ b ∧ V i ∩ V j = segment ℝ a b ∧ p ∈ openSegment ℝ a b := by
  rcases M.interior_iff.mp hx with ⟨k,hk,hx⟩ | ⟨l,k,h,a,b,hn,he,z,hz,heq⟩
  · obtain ⟨z,hz,heq⟩ := interior_subset hx
    have e := ((M.embedded.exact_contact hk hi hz hp.1).mp heq).1
    subst z
    rw [← heq] at hx
    exact (hne ((M.one hk hi hz hp.1 hx).symm.trans (M.one hk hj hz hp.2 hx))).elim
  · obtain ⟨hl,hk⟩ := M.tree.endpoints h
    have hne' := M.tree.distinct h
    have ha : a ∈ V k ∩ V l := he.symm ▸ left_mem_segment ℝ _ _
    have hb : b ∈ V k ∩ V l := he.symm ▸ right_mem_segment ℝ _ _
    have hz' : z ∈ V k ∩ V l := he.symm ▸ openSegment_subset_segment ℝ a b hz
    have e := ((M.embedded.exact_contact hk hi hz'.1 hp.1).mp heq).1
    subst z
    rcases M.edge_pair hk hl hi hne' hn ha hb hz hp.1 with rfl | rfl <;>
      rcases M.edge_pair hk hl hj hne' hn ha hb hz hp.2 with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨Or.inr h,a,b,hn,he,hz⟩
    · exact ⟨Or.inl h,a,b,hn,(inter_comm _ _).trans he,hz⟩
    · exact (hne rfl).elim

theorem agree (hi : valid i) (hj : valid j) (hp : p ∈ V i ∩ V j)
    (hx : F i p ∈ interior (region V F {i | valid i})) : F i p = F j p := by
  by_cases e : i = j
  · rw [e]
  rcases (M.inside_joint hi hj e hp hx).1 with h | h
  · exact ((M.embedded.uncut h).2 ⟨hp.2,hp.1⟩).symm
  · exact (M.embedded.uncut h).2 hp

theorem cut_copy (hi : valid i) (hj : valid j) (hne : i ≠ j)
    (h₁ : ¬R i j) (h₂ : ¬R j i) :
    F i '' (V i ∩ V j) ⊆ frontier (region V F {i | valid i}) := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨subset_closure (part hi (mem_image_of_mem _ hp.1)),
    fun h => (M.inside_joint hi hj hne hp h).1.elim h₁ h₂⟩

theorem cut_separated (hi : valid i) (hj : valid j) (hne : i ≠ j)
    (h₁ : ¬R i j) (h₂ : ¬R j i) (hn : p ≠ q) (he : V i ∩ V j = segment ℝ p q)
    (hz : z ∈ openSegment ℝ p q) : F i z ≠ F j z := by
  have hp : p ∈ V i ∩ V j := he.symm ▸ left_mem_segment ℝ _ _
  have hq : q ∈ V i ∩ V j := he.symm ▸ right_mem_segment ℝ _ _
  have hz' : z ∈ V i ∩ V j := he.symm ▸ openSegment_subset_segment ℝ p q hz
  intro e
  have h := ((M.embedded.exact_contact hi hj hz'.1 hz'.2).mp e).2
  obtain ⟨k,ha,hb⟩ := M.tree.common h
  rcases ha.cases_head with rfl | ⟨l,hl,_⟩
  · rcases hb.cases_head with e | ⟨l,hl,_⟩
    · exact hne e.symm
    rcases M.edge_pair hi hj (M.tree.endpoints hl.1).1 hne hn hp hq hz hl.2.2 with rfl | rfl
    · exact h₁ hl.1
    · exact M.tree.distinct hl.1 rfl
  · rcases M.edge_pair hi hj (M.tree.endpoints hl.1).1 hne hn hp hq hz hl.2.2 with rfl | rfl
    · exact M.tree.distinct hl.1 rfl
    · exact h₂ hl.1

theorem piece_frontier (hi : valid i) (hp : p ∈ V i) (hf : F i p ∈ frontier (placed V F i)) :
    ∃ j, valid j ∧ i ≠ j ∧ p ∈ V j := by
  by_contra! h
  let : Finite (Subtype valid) := M.tree.finite
  let L (j : Subtype valid) (x : Point) := (M.panel j.property).g ((M.panel hi).back x)
  let O (j : Subtype valid) := {x | i = j.val ∨ 0 < L j x}
  have ho : IsOpen (⋂ j, O j) := by
    apply isOpen_iInter_of_finite
    intro j
    have hc : Continuous (L j) :=
      (M.panel j.property).side.aff.continuous_real.comp (M.panel hi).back_aff.map.continuous_of_finiteDimensional
    by_cases e : i = j.val
    · simp [O,e]
    · simp only [O,e,false_or]
      exact isOpen_lt continuous_const hc
  have hsub : (⋂ j, O j) ⊆ placed V F i := by
    rw [M.halfplanes hi]
    intro x hx j
    rcases mem_iInter.mp hx j with e | he
    · obtain ⟨j,hj⟩ := j
      change i = j at e
      subst j
      exact (M.panel hi).level x |>.ge
    · exact le_of_lt he
  apply hf.2
  apply interior_maximal hsub ho
  apply mem_iInter.mpr
  intro j
  by_cases e : i = j.val
  · exact Or.inl e
  right
  unfold L
  rw [(M.panel hi).back_on hp]
  have hK := M.subset hi hp
  exact ((M.panel j.property).side.nn hK).lt_of_ne fun hz =>
    h j j.property e ((M.panel j.property).side.zero.mpr ⟨hK,hz.symm⟩)

end Prismatoid.Solid.Layout

end

/-! ## PrismatoidEnds -/

/-!
The frontier of a finite union of planar convex bodies has
no isolated points. When identifying its constituent edges,
it suffices to account for all but finitely many points.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Disks Metric

variable {S T U : Set Point} {x y z : Point} {a b : Space}

theorem other_frontier (hs : Body S) (hx : x ∈ S) (hi : S ⊆ U) (hf : x ∈ frontier U)
    {d : ℝ} (hd : 0 < d) : ∃ z ∈ frontier U, z ≠ x ∧ z ∈ ball x d := by
  rw [frontier_eq_closure_inter_closure] at hf
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hf.2 _ isOpen_ball (mem_ball_self hd)
  obtain ⟨θ,hθ⟩ := Directions.same_projection x y
  obtain ⟨p,hp,hp',hp''⟩ := off_near hs hx hd θ
  obtain ⟨w,hw,hw'⟩ := crosses_frontier (hi hp) hy'
  refine ⟨w,hw',?_,(convex_ball _ _).segment_subset hp' hy hw⟩
  intro e
  subst w
  exact Set.disjoint_left.mp (miss_hinge (a := x) (b := x) rfl hθ.symm
    (by rw [segment_same]; exact fun h => hy' ((mem_singleton_iff.mp h).symm ▸ hi hx)) hp'')
      hw (left_mem_segment _ _ _)

theorem remove_finite {D : Set Point} (hd : D.Finite) (ht : IsClosed T)
    (hc : frontier U ⊆ T ∪ D)
    (hs : ∀ x ∈ frontier U, ∃ S, Body S ∧ x ∈ S ∧ S ⊆ U) : frontier U ⊆ T := by
  intro x hx
  by_contra hn
  have ho := (ht.union (hd.sdiff (t := {x})).isClosed).isOpen_compl
  have h : x ∈ (T ∪ (D \ {x}))ᶜ := by simp [hn]
  obtain ⟨d,hh,he⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h)
  obtain ⟨S,hs,hx',hi⟩ := hs x hx
  obtain ⟨z,hz,hne,hz'⟩ := other_frontier hs hx' hi hx hh
  exact he hz' ((hc hz).imp_right fun h₁ => ⟨h₁,hne⟩)

def ends (K : Set Space) :=
  {p ∈ K | ¬∃ a b, a ≠ b ∧ K = segment ℝ a b ∧ p ∈ openSegment ℝ a b}

theorem finite_ends (a b : Space) : (ends (segment ℝ a b)).Finite := by
  refine (Set.finite_singleton b |>.insert a).subset ?_
  intro p hp
  by_contra hn
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hn
  have he : a ≠ b := by
    rintro rfl
    have h := hp.1
    rw [segment_same,mem_singleton_iff] at h
    exact hn.1 h
  exact hp.2 ⟨a,b,he,rfl,mem_openSegment_of_ne_left_right (Ne.symm hn.1) (Ne.symm hn.2) hp.1⟩

end Prismatoid.Solid

end

/-! ## PrismatoidPerimeter -/

/-!
The entire boundary of a developed disk is accounted for by
both copies of its cut ridges. In particular the boundary is a
finite union of nondegenerate, whole polyhedral edges.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Disks

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

def pairs (valid : I → Prop) : Set (I × I) :=
  {e | valid e.1 ∧ valid e.2 ∧ e.1 ≠ e.2}

def cuts (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop) : Set (I × I) :=
  {e ∈ pairs valid | (¬ R e.1 e.2) ∧ (¬ R e.2 e.1) ∧ EdgeSegment (V e.1 ∩ V e.2)}

def edgeImage (V : I → Set Space) (F : I → Space → Point) (e : I × I) :=
  F e.1 '' (V e.1 ∩ V e.2)

def corners (valid : I → Prop) (V : I → Set Space) (F : I → Space → Point) :=
  ⋃ e ∈ pairs valid, F e.1 '' ends (V e.1 ∩ V e.2)

namespace Layout

include M

theorem finite_pairs : (pairs valid).Finite :=
  (M.tree.finite.prod M.tree.finite).subset (fun _ h => ⟨h.1,h.2.1⟩)

theorem finite_cuts : (cuts valid V R).Finite :=
  M.finite_pairs.subset (fun _ h => h.1)

theorem finite_corners : (corners valid V F).Finite := by
  apply M.finite_pairs.biUnion
  rintro ⟨i,j⟩ ⟨hi,hj,hn⟩
  change (F i '' ends (V i ∩ V j)).Finite
  apply Set.Finite.image
  rcases Set.eq_empty_or_nonempty (V i ∩ V j) with h | h
  · rw [h]
    exact (Set.finite_empty).subset (fun _ hz => hz.1)
  obtain ⟨a,b,he⟩ := M.segment_of_meet hi hj hn h
  rw [he]
  exact finite_ends a b

theorem cut_segment {e : I × I} (h : e ∈ cuts valid V R) :
    ∃ a b, a ≠ b ∧ edgeImage V F e = segment ℝ a b := by
  obtain ⟨a,b,hn,he⟩ := h.2.2.2
  have ha : a ∈ V e.1 ∩ V e.2 := he.symm ▸ left_mem_segment ℝ _ _
  have hb : b ∈ V e.1 ∩ V e.2 := he.symm ▸ right_mem_segment ℝ _ _
  obtain ⟨hf,hr⟩ := M.embedded.rigid h.1.1
  exact ⟨_,_,fun e' => hn (hr.inj ha.1 hb.1 e'),by rw [edgeImage,he,hf.segment]⟩

theorem net_compact : IsCompact (region V F {i | valid i}) :=
  M.tree.finite.isCompact_biUnion fun _ hi => (M.body hi).compact

theorem touches (hx : x ∈ frontier (region V F {i | valid i})) :
    ∃ i, valid i ∧ ∃ p ∈ V i, F i p = x ∧ x ∈ frontier (placed V F i) := by
  have h := hx.1
  rw [M.net_compact.isClosed.closure_eq] at h
  obtain ⟨i,hi,p,hp,rfl⟩ := mem_iUnion₂.mp h
  exact ⟨i,hi,p,hp,rfl,subset_closure (mem_image_of_mem _ hp),
    fun h => hx.2 (interior_mono (part hi) h)⟩

theorem cut_of_frontier (hi : valid i) (hj : valid j) (hij : i ≠ j)
    (hn : p ≠ q) (he : V i ∩ V j = segment ℝ p q) (hz : z ∈ openSegment ℝ p q)
    (hx : F i z ∈ frontier (region V F {i | valid i})) : (i,j) ∈ cuts valid V R := by
  have hm : z ∈ V i ∩ V j := he.symm ▸ openSegment_subset_segment ℝ p q hz
  refine ⟨⟨hi,hj,hij⟩,fun h => hx.2 (M.regular_inside ?_),
    fun h => hx.2 (M.regular_inside ?_),p,q,hn,he⟩
  · exact Or.inr ⟨i,j,h,p,q,hn,(inter_comm _ _).trans he,
      z,hz,(M.embedded.uncut h).2 ⟨hm.2,hm.1⟩⟩
  · exact Or.inr ⟨j,i,h,p,q,hn,he,z,hz,rfl⟩

theorem perimeter :
    frontier (region V F {i | valid i}) = ⋃ e ∈ cuts valid V R, edgeImage V F e := by
  have hc : IsClosed (⋃ e ∈ cuts valid V R, edgeImage V F e) := by
    apply M.finite_cuts.isClosed_biUnion
    intro e he
    obtain ⟨a,b,_,h⟩ := M.cut_segment he
    exact h.symm ▸ (compact_seg a b).isClosed
  apply Set.Subset.antisymm
  · refine remove_finite M.finite_corners hc ?_ ?_
    · intro x hx
      obtain ⟨i,hi,p,hp,rfl,hf⟩ := M.touches hx
      obtain ⟨j,hj,hij,hp'⟩ := M.piece_frontier hi hp hf
      by_cases h : p ∈ ends (V i ∩ V j)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(i,j),⟨hi,hj,hij⟩,_,h,rfl⟩)
      have he := not_not.mp (fun hn => h ⟨⟨hp,hp'⟩,hn⟩)
      obtain ⟨a,b,hn,h₁,h₂⟩ := he
      exact Or.inl (mem_iUnion₂.mpr
        ⟨(i,j),M.cut_of_frontier hi hj hij hn h₁ h₂ hx,p,⟨hp,hp'⟩,rfl⟩)
    · intro x hx
      obtain ⟨i,hi,p,hp,rfl,_⟩ := M.touches hx
      exact ⟨_,M.body hi,mem_image_of_mem _ hp,part hi⟩
  · intro x hx
    obtain ⟨e,h,hx⟩ := mem_iUnion₂.mp hx
    exact M.cut_copy h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2.1 hx

end Layout

end Prismatoid.Solid

end

/-! ## PrismatoidFolding -/

/-!
Continuous folding from the net back onto the whole polyhedron.
Every interior point has exactly one preimage of its spatial
position, even allowing a potential boundary copy.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

def forget (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop) :
    Cut valid V R → Space :=
  Quot.lift (fun x : Copies valid V => x.2.val) (fun _ _ h => h.2)

theorem continuous_forget (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop) :
    Continuous (forget valid V R) :=
  continuous_quot_lift _ (continuous_sigma (fun _ => continuous_subtype_val))

namespace Layout

abbrev net (valid : I → Prop) (V : I → Set Space) (F : I → Space → Point) :=
  region V F {i | valid i}

def flatten : Cut valid V R ≃ₜ ↥(net valid V F) :=
  (M.embedded.unfolds M.tree M.faces M.compact).choose

def fold : ↥(net valid V F) → Space := forget valid V R ∘ M.flatten.symm

theorem continuous_fold : Continuous M.fold :=
  (continuous_forget _ _ _).comp M.flatten.symm.continuous

theorem fold_on (hi : valid i) (hp : p ∈ V i) (w : F i p ∈ net valid V F) :
    M.fold ⟨F i p,w⟩ = p := by
  have h : M.flatten (tag R hi hp) = ⟨F i p,w⟩ :=
    Subtype.ext ((M.embedded.unfolds M.tree M.faces M.compact).choose_spec
      ⟨⟨i,hi⟩,⟨p,hp⟩⟩)
  rw [fold,Function.comp_apply,← h,M.flatten.symm_apply_apply]
  rfl

theorem fold_piece (hi : valid i) (hx : x ∈ placed V F i) (w : x ∈ net valid V F) :
    M.fold ⟨x,w⟩ = (M.panel hi).back x := by
  obtain ⟨p,hp,rfl⟩ := hx
  rw [M.fold_on hi hp,(M.panel hi).back_on hp]

theorem fold_range : Set.range M.fold = frontier K := by
  rw [← M.boundary]
  ext p
  constructor
  · rintro ⟨⟨x,hx⟩,rfl⟩
    obtain ⟨i,hi,q,hq,rfl⟩ := mem_iUnion₂.mp hx
    rw [M.fold_on hi hq]
    exact mem_iUnion₂.mpr ⟨i,hi,hq⟩
  · intro hp
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
    exact ⟨_,M.fold_on hi hp (part hi (mem_image_of_mem _ hp))⟩

theorem single_copy {u v : ↥(net valid V F)} (hu : u.val ∈ interior (net valid V F))
    (he : M.fold u = M.fold v) : u = v := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  obtain ⟨i,hi,p,hp,rfl⟩ := mem_iUnion₂.mp hx
  obtain ⟨j,hj,q,hq,rfl⟩ := mem_iUnion₂.mp hy
  rw [M.fold_on hi hp,M.fold_on hj hq] at he
  subst q
  exact Subtype.ext (M.agree hi hj ⟨hp,hq⟩ hu)

theorem fold_interior : Set.InjOn M.fold {x | x.val ∈ interior (net valid V F)} :=
  fun _ hu _ _ he => M.single_copy hu he

theorem boundary_range :
    M.fold '' {x | x.val ∈ frontier (net valid V F)} =
      ⋃ e ∈ cuts valid V R, V e.1 ∩ V e.2 := by
  ext p
  constructor
  · rintro ⟨⟨x,hx⟩,h,rfl⟩
    change x ∈ frontier (region V F {i | valid i}) at h
    rw [M.perimeter] at h
    obtain ⟨e,he,q,hq,rfl⟩ := mem_iUnion₂.mp h
    rw [M.fold_on he.1.1 hq.1]
    exact mem_iUnion₂.mpr ⟨e,he,hq⟩
  · intro hp
    obtain ⟨e,he,hp⟩ := mem_iUnion₂.mp hp
    have hi := he.1.1
    have h : F e.1 p ∈ frontier (net valid V F) :=
      M.cut_copy hi he.1.2.1 he.1.2.2 he.2.1 he.2.2.1 ⟨_,hp,rfl⟩
    exact ⟨_,h,M.fold_on hi hp.1 (part hi (mem_image_of_mem _ hp.1))⟩

end Layout

end Prismatoid.Solid

end

/-! ## PrismatoidIncidence -/

/-!
An exposed nondegenerate segment belongs to exactly two facets,
and it is their whole intersection. Thus the combinatorial rule of
keeping the base adjacencies retains every exposed edge of the base.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)
variable {E S : Set Space}

theorem Ridge.subset (h : Ridge K E) : E ⊆ K := by
  obtain ⟨_,f,_,rfl⟩ := h
  exact peak_subset _ _

theorem SupportPlane.whole_segment {g : Space → ℝ} (h : SupportPlane K S g) {a b : Space}
    (hs : segment ℝ p q ⊆ K) (hn : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (ha' : a ∈ segment ℝ p q) (hb' : b ∈ segment ℝ p q) : segment ℝ p q ⊆ S := by
  rw [segment_eq_image_lineMap] at ha' hb'
  obtain ⟨u,_,rfl⟩ := ha'
  obtain ⟨v,_,rfl⟩ := hb'
  have h₁ := (h.zero.mp ha).2
  have h₂ := (h.zero.mp hb).2
  have hne : u ≠ v := fun e => hn (congrArg (AffineMap.lineMap p q) e)
  simp only [AffineMap.lineMap_apply_module,h.aff _ _ _ _ (sub_add_cancel ..),smul_eq_mul] at h₁ h₂
  have he := (mul_eq_zero.mp (show (u-v)*(g q-g p) = 0 by
    linarith only [h₁,h₂])).resolve_left (sub_ne_zero.mpr hne)
  rw [sub_eq_zero.mp he] at h₁
  have hz : g p = 0 := by linarith only [h₁]
  rintro z h₃
  refine h.zero.mpr ⟨hs h₃,?_⟩
  obtain ⟨s,t,_,_,e,rfl⟩ := h₃
  rw [h.aff _ _ _ _ e,sub_eq_zero.mp he,hz,smul_zero,smul_zero,zero_add]

namespace Layout

include M

theorem ridge_support (h : Ridge K E) : ∃ g, SupportPlane K E g := by
  obtain ⟨he,f,hf,rfl⟩ := h
  have hn : peak K f ≠ K := by
    intro e
    obtain ⟨p,q,_,hs⟩ := he
    apply (M.faces.facets M.tree.root_valid).1
    exact ⟨p,q,(M.subset M.tree.root_valid).trans ((e.symm.trans hs).subset)⟩
  obtain ⟨p,_,_,he⟩ := he
  exact support_of_peak hf (p := p) (by rw [he]; exact left_mem_segment ℝ _ _) hn

theorem incident (h : Ridge K E) : ∃ i, valid i ∧ E ⊆ V i := by
  obtain ⟨g,hg⟩ := M.ridge_support h
  obtain ⟨a,b,_,he⟩ := h.1
  let z := midpoint ℝ a b
  have hz : z ∈ E := he.symm ▸ midpoint_mem_segment _ _
  have hz' : z ∈ frontier K :=
    ⟨subset_closure (h.subset hz),fun hi => (hg.positive hi).ne' (hg.zero.mp hz).2⟩
  rw [← M.boundary] at hz'
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp hz'
  have hs : segment ℝ a b ⊆ K := he ▸ h.subset
  obtain ⟨ha,hb⟩ := (M.panel hi).side.open_edge (hs (left_mem_segment _ _ _))
    (hs (right_mem_segment _ _ _)) (midpoint_mem_openSegment _ _) hz'
  exact ⟨i,hi,he ▸ ((M.faces.facets hi).convex M.convex).segment_subset ha hb⟩

theorem mate (hi : valid i) (h : Ridge K E) (hs : E ⊆ V i) :
    ∃ j, valid j ∧ i ≠ j ∧ V i ∩ V j = E := by
  obtain ⟨g,hg⟩ := M.ridge_support h
  obtain ⟨a,b,hn,he⟩ := h.1
  let z := midpoint ℝ a b
  have hz : z ∈ E := he.symm ▸ midpoint_mem_segment _ _
  have hf : F i z ∈ frontier (placed V F i) := by
    refine ⟨subset_closure (mem_image_of_mem _ (hs hz)),fun hx => ?_⟩
    exact (M.faces.facets hi).1 ⟨a,b,((M.panel hi).active hg (hs hz) hx hz).trans he.subset⟩
  obtain ⟨j,hj,hij,hz'⟩ := M.piece_frontier hi (hs hz) hf
  obtain ⟨p,q,hm⟩ := M.segment_of_meet hi hj hij ⟨z,hs hz,hz'⟩
  have ha : a ∈ E := he.symm ▸ left_mem_segment ℝ _ _
  have hb : b ∈ E := he.symm ▸ right_mem_segment ℝ _ _
  obtain ⟨ha',hb'⟩ := (M.panel hj).side.open_edge
    (h.subset ha) (h.subset hb) (midpoint_mem_openSegment _ _) hz'
  have hl : E ⊆ V i ∩ V j :=
    subset_inter hs (he.subset.trans (((M.faces.facets hj).convex M.convex).segment_subset ha' hb'))
  have hr : segment ℝ p q ⊆ K := hm.symm.subset.trans (inter_subset_left.trans (M.subset hi))
  exact ⟨j,hj,hij,Set.Subset.antisymm
    (hm.subset.trans (hg.whole_segment hr hn ha hb (hm.subset (hl ha)) (hm.subset (hl hb)))) hl⟩

theorem incidence (hi : valid i) (hj : valid j) (hk : valid k) (hne : i ≠ j)
    (he : EdgeSegment (V i ∩ V j)) (hs : V i ∩ V j ⊆ V k) : i = k ∨ j = k := by
  by_contra! h
  exact edge_not_subsingleton he (fun _ hp _ hq =>
    M.triple hi hj hk hne h.1 h.2 ⟨hp,hs hp⟩ ⟨hq,hs hq⟩)

theorem unique_pair (hi : valid i) (hj : valid j) (hne : i ≠ j) (he : EdgeSegment (V i ∩ V j))
    {l : I} (hk : valid k) (hl : valid l) (hkl : k ≠ l) (h : V i ∩ V j = V k ∩ V l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have h₁ := M.incidence hi hj hk hne he (h.subset.trans inter_subset_left)
  have h₂ := M.incidence hi hj hl hne he (h.subset.trans inter_subset_right)
  rcases h₁ with e | e <;> rcases h₂ with e' | e'
  · exact (hkl (e.symm.trans e')).elim
  · exact Or.inl ⟨e,e'⟩
  · exact Or.inr ⟨e',e⟩
  · exact (hkl (e.symm.trans e')).elim

end Layout

end Prismatoid.Solid

end

/-! ## PrismatoidCutSet -/

/-!
Use a set of actual closed segments in space to specify the cuts,
removing all reference to the indexing of the facets.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)
variable {E : Set Space} {l : I}

def cutSet (valid : I → Prop) (V : I → Set Space) (R : I → I → Prop) : Set (Set Space) :=
  (fun e : I × I => V e.1 ∩ V e.2) '' cuts valid V R

theorem pair_reverse {e : I × I} (h : e ∈ cuts valid V R) :
    (e.2,e.1) ∈ cuts valid V R := by
  obtain ⟨⟨h₁,h₂,hn⟩,ha,hb,hs⟩ := h
  exact ⟨⟨h₂,h₁,hn.symm⟩,hb,ha,by change EdgeSegment (V e.2 ∩ V e.1); rwa [inter_comm]⟩

namespace Layout

include M

theorem finite_set : (cutSet valid V R).Finite := M.finite_cuts.image _

theorem cut_edge (h : E ∈ cutSet valid V R) : Ridge K E := by
  obtain ⟨e,he,rfl⟩ := h
  exact (M.faces.facets he.1.1).ridge (M.faces.facets he.1.2.1) he.2.2.2

theorem on_cut (h : E ∈ cutSet valid V R) (hi : valid i) (hs : E ⊆ V i) :
    ∃ j, (i,j) ∈ cuts valid V R ∧ V i ∩ V j = E := by
  obtain ⟨⟨k,l⟩,he,rfl⟩ := h
  rcases M.incidence he.1.1 he.1.2.1 hi he.1.2.2 he.2.2.2 hs with e | e
  · exact ⟨l,e ▸ he,by rw [← e]⟩
  · exact ⟨k,e ▸ pair_reverse he,by rw [← e]; exact inter_comm _ _⟩

theorem retained (hr : R j i) : V i ∩ V j ∉ cutSet valid V R := by
  intro h
  obtain ⟨hj,hi⟩ := M.tree.endpoints hr
  obtain ⟨e,he,eq⟩ := h
  rcases M.unique_pair hi hj (M.tree.distinct hr) (M.embedded.uncut hr).1
    he.1.1 he.1.2.1 he.1.2.2 eq.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact he.2.2.1 hr
  · exact he.2.1 hr

omit M in
theorem cut_or_retained (hi : valid i) (hj : valid j) (hn : i ≠ j)
    (he : EdgeSegment (V i ∩ V j)) (h : V i ∩ V j ∉ cutSet valid V R) :
    R i j ∨ R j i := by
  by_contra! e
  exact h ⟨(i,j),⟨⟨hi,hj,hn⟩,e.1,e.2,he⟩,rfl⟩

theorem base_whole (hb : ∀ ⦃i⦄, valid i → (R r i ↔ EdgeSegment (V i ∩ V r)))
    (h : E ∈ cutSet valid V R) : ¬E ⊆ V r := by
  intro hs
  obtain ⟨j,he,_⟩ := M.on_cut h M.tree.root_valid hs
  exact he.2.1 ((hb he.1.2.1).mpr (pair_reverse he).2.2.2)

theorem lid_one (ht : CapTree valid R r l) :
    ∃! E, Ridge K E ∧ E ⊆ V l ∧ E ∉ cutSet valid V R := by
  obtain ⟨i,hi,_⟩ := ht.short
  refine ⟨V l ∩ V i,⟨(M.embedded.ridge M.tree M.faces hi).1,
    inter_subset_left,M.retained hi⟩,?_⟩
  rintro E ⟨he,hs,hn⟩
  obtain ⟨j,hj,hlj,rfl⟩ := M.mate ht.lid_valid he hs
  have h := cut_or_retained ht.lid_valid hj hlj he.1 hn
  rw [ht.one_hinge.unique h.symm (Or.inl hi)]

theorem cuts_boundary :
    M.fold '' {x | x.val ∈ frontier (net valid V F)} = ⋃₀ cutSet valid V R := by
  rw [M.boundary_range,cutSet,sUnion_image]

theorem two_copies (h : E ∈ cutSet valid V R) :
    ∃ a b, a ≠ b ∧ E = segment ℝ a b ∧ ∀ p ∈ openSegment ℝ a b,
      ∃ x y : ↥(net valid V F), x ≠ y ∧ x.val ∈ frontier (net valid V F) ∧
        y.val ∈ frontier (net valid V F) ∧ M.fold x = p ∧ M.fold y = p := by
  obtain ⟨⟨i,j⟩,he,rfl⟩ := h
  obtain ⟨⟨hi,hj,hn⟩,ha,hb,a,b,hne,hs⟩ := he
  change V i ∩ V j = _ at hs
  refine ⟨a,b,hne,hs,fun p hp => ?_⟩
  have hm : p ∈ V i ∩ V j := hs.symm ▸ openSegment_subset_segment ℝ _ _ hp
  have hx := part (V := V) (F := F) hi (mem_image_of_mem _ hm.1)
  have hy := part (V := V) (F := F) hj (mem_image_of_mem _ hm.2)
  exact ⟨⟨_,hx⟩,⟨_,hy⟩,fun e => M.cut_separated hi hj hn ha hb hne hs hp
    (congrArg Subtype.val e),M.cut_copy hi hj hn ha hb ⟨_,hm,rfl⟩,
    M.cut_copy hj hi hn.symm hb ha ⟨_,⟨hm.2,hm.1⟩,rfl⟩,
    M.fold_on hi hm.1 hx,M.fold_on hj hm.2 hy⟩

end Layout

end Prismatoid.Solid

end

/-! ## PrismatoidEuclidean -/

/-!
Coordinate changes from the real products used for calculations to
Mathlib's Euclidean spaces. The product topology is the right one,
and the Euclidean squared distances are exactly the sums used in the
development.
-/

noncomputable section

namespace Prismatoid.Euclid

open Set Solid

def read2 (v : Spec.Plane) : Point := (v 0,v 1)
def read3 (v : Spec.Space) : Space := ((v 0,v 1),v 2)

theorem read2_aff : Aff read2 := fun _ _ _ _ _ => rfl
theorem read3_aff : Aff read3 := fun _ _ _ _ _ => rfl

def write2 (p : Point) : Spec.Plane := !₂[p.1,p.2]
def write3 (p : Space) : Spec.Space := !₂[p.1.1,p.1.2,p.2]

theorem inverse2 : Function.LeftInverse write2 read2 := by
  intro v
  ext i
  fin_cases i <;> rfl

theorem inverse3 : Function.LeftInverse write3 read3 := by
  intro v
  ext i
  fin_cases i <;> rfl

def xy : Point ≃ₜ Spec.Plane where
  toFun := write2
  invFun := read2
  left_inv := fun _ => rfl
  right_inv := inverse2
  continuous_toFun := (read2_aff.inverse inverse2 (fun _ => rfl)).map.continuous_of_finiteDimensional
  continuous_invFun := read2_aff.map.continuous_of_finiteDimensional

def xyz : Space ≃ₜ Spec.Space where
  toFun := write3
  invFun := read3
  left_inv := fun _ => rfl
  right_inv := inverse3
  continuous_toFun := (read3_aff.inverse inverse3 (fun _ => rfl)).map.continuous_of_finiteDimensional
  continuous_invFun := read3_aff.map.continuous_of_finiteDimensional

theorem xy_aff : Aff xy := read2_aff.inverse inverse2 (fun _ => rfl)
theorem xyz_aff : Aff xyz := read3_aff.inverse inverse3 (fun _ => rfl)
theorem plane_aff : Aff xy.symm := read2_aff
theorem space_aff : Aff xyz.symm := read3_aff

theorem xy_sq (p : Point) : ‖xy p‖^2 = FanMotion.sq p := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

theorem xyz_sq (p : Space) : ‖xyz p‖^2 = square p := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,Fin.sum_univ_two,← add_assoc]
  rfl

theorem xy_sub (p q : Point) : xy p-xy q = xy (p-q) := by
  apply xy.symm.injective
  rfl

theorem xyz_sub (p q : Space) : xyz p-xyz q = xyz (p-q) := by
  apply xyz.symm.injective
  rfl

theorem xy_disk : xy '' Disks.roundDisk = Metric.closedBall (0 : Spec.Plane) 1 := by
  ext y
  obtain ⟨p,rfl⟩ := xy.surjective y
  have he : xy p ∈ xy '' Disks.roundDisk ↔ p ∈ Disks.roundDisk :=
    Set.ext_iff.mp (preimage_image_eq Disks.roundDisk xy.injective) p
  rw [he,Metric.mem_closedBall,dist_zero_right]
  change FanMotion.sq p ≤ 1 ↔ _
  rw [← xy_sq]
  simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg (xy p)) zero_le_one)

theorem is_disk {S : Set Point} (hs : Disks.Disk S) :
    Nonempty (↥(xy '' S) ≃ₜ Metric.closedBall (0 : Spec.Plane) 1) := by
  obtain ⟨d⟩ := hs
  exact ⟨(((xy.image S).symm.trans d).trans
    (xy.image Disks.roundDisk)).trans (Homeomorph.setCongr xy_disk)⟩

theorem xyz_lift (z : ℝ) (p : Point) : xyz (Solid.lift z p) = Spec.level z (xy p) := rfl

theorem xyz_scale (h : ℝ) (p : Space) : xyz (stretch h p) = Spec.stretch h (xyz p) := rfl

theorem xyz_layer (S : Set Point) (z : ℝ) :
    xyz '' layer S z = Spec.level z '' (xy '' S) := by
  rw [layer,image_image,image_image]
  rfl

theorem xyz_segment (p q : Space) : xyz '' segment ℝ p q = segment ℝ (xyz p) (xyz q) :=
  xyz_aff.segment p q

theorem xyz_open (p q : Space) :
    xyz '' openSegment ℝ p q = openSegment ℝ (xyz p) (xyz q) := by
  ext x
  constructor
  · rintro ⟨_,⟨u,v,hu,hv,he,rfl⟩,rfl⟩
    exact ⟨u,v,hu,hv,he,(xyz_aff _ _ _ _ he).symm⟩
  · rintro ⟨u,v,hu,hv,he,rfl⟩
    exact ⟨_,⟨u,v,hu,hv,he,rfl⟩,xyz_aff _ _ _ _ he⟩

end Prismatoid.Euclid

end

/-! ## PrismatoidExposure -/

/-!
The facet and edge tests in the independent statement use
Mathlib's IsExposed. The linear part of an affine functional
has the same set of maximizers.
-/

noncomputable section

namespace Prismatoid.Euclid

open Set Solid

variable {K S : Set Space}

theorem mem_xyz (p : Space) (T : Set Space) : xyz p ∈ xyz '' T ↔ p ∈ T :=
  Set.ext_iff.mp (preimage_image_eq T xyz.injective) p

theorem mem_xy (p : Point) (T : Set Point) : xy p ∈ xy '' T ↔ p ∈ T :=
  Set.ext_iff.mp (preimage_image_eq T xy.injective) p

theorem exposure (h : ∃ f, Aff f ∧ S = peak K f) :
    IsExposed ℝ (xyz '' K) (xyz '' S) := by
  obtain ⟨f,hf,rfl⟩ := h
  intro _
  let g : Spec.Space →L[ℝ] ℝ := (hf.comp space_aff).map.linear.toContinuousLinearMap
  have hv (v : Space) : g (xyz v) = f v-f 0 := rfl
  refine ⟨g,?_⟩
  ext p
  obtain ⟨p,rfl⟩ := xyz.surjective p
  rw [mem_xyz,mem_ofPred_eq,mem_xyz]
  constructor
  · rintro ⟨hp,hp'⟩
    refine ⟨hp,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [hv,hv]
    exact sub_le_sub (hp' _ hq) le_rfl
  · rintro ⟨hp,hp'⟩
    refine ⟨hp,fun q hq => ?_⟩
    have ht := hp' _ (mem_image_of_mem _ hq)
    rwa [hv,hv,sub_le_sub_iff_right] at ht

theorem from_exposed (h : IsExposed ℝ (xyz '' K) (xyz '' S)) (hs : S.Nonempty) :
    ∃ f, Aff f ∧ S = peak K f := by
  obtain ⟨g,he⟩ := h (hs.image _)
  have hg : Aff ⇑g := by intro x y u v _; rw [map_add,map_smul,map_smul]
  refine ⟨g ∘ xyz,hg.comp xyz_aff,?_⟩
  ext p
  rw [← mem_xyz p S,he,mem_ofPred_eq,mem_xyz]
  constructor
  · exact fun h => ⟨h.1,fun _ hq => h.2 _ (mem_image_of_mem _ hq)⟩
  · intro h
    refine ⟨h.1,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact h.2 _ hq

theorem xyz_thin : (∃ p q : Spec.Space, xyz '' S ⊆ segment ℝ p q) ↔ Thin S := by
  constructor
  · rintro ⟨p,q,hs⟩
    obtain ⟨p,rfl⟩ := xyz.surjective p
    obtain ⟨q,rfl⟩ := xyz.surjective q
    rw [← xyz_segment,image_subset_image_iff xyz.injective] at hs
    exact ⟨p,q,hs⟩
  · rintro ⟨p,q,hs⟩
    exact ⟨xyz p,xyz q,by rw [← xyz_segment]; exact image_mono hs⟩

theorem facet_iff : Spec.Facet (xyz '' K) (xyz '' S) ↔ Facet K S := by
  rw [Spec.Facet,xyz_thin,Ne,image_eq_image xyz.injective]
  constructor
  · rintro ⟨he,hn,ht⟩
    have hs : S.Nonempty := by
      by_contra h
      exact ht (Set.not_nonempty_iff_eq_empty.mp h ▸ thin_empty)
    exact ⟨ht,hn,from_exposed he hs⟩
  · exact fun h => ⟨exposure h.2.2,h.2.1,h.1⟩

theorem edge_iff : Spec.Edge (xyz '' K) (xyz '' S) ↔ Ridge K S := by
  constructor
  · rintro ⟨he,p,q,hn,hs⟩
    obtain ⟨p,rfl⟩ := xyz.surjective p
    obtain ⟨q,rfl⟩ := xyz.surjective q
    rw [← xyz_segment,image_eq_image xyz.injective] at hs
    exact ⟨⟨p,q,fun e => hn (congrArg xyz e),hs⟩,
      from_exposed he ⟨p,hs.symm ▸ left_mem_segment ℝ _ _⟩⟩
  · rintro ⟨⟨p,q,hn,rfl⟩,he⟩
    exact ⟨exposure he,xyz p,xyz q,fun h => hn (xyz.injective h),xyz_segment p q⟩

theorem xyz_all (T : Set Spec.Space) : ∃ S, xyz '' S = T :=
  ⟨xyz ⁻¹' T,xyz.image_preimage _⟩

end Prismatoid.Euclid

end

/-! ## PrismatoidScale -/

/-!
A positive vertical stretch preserves all edge incidences and
therefore takes the unit-height set of cut segments to the set of
cut segments of the requested prismatoid.
-/

noncomputable section

namespace Prismatoid.Solid

open Set

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {h : ℝ} {S : Set Space}

theorem stretch_bijective (hh : 0 < h) : Function.Bijective (stretch h) := by
  apply (stretch_aff h).bijective
  rintro ⟨p,z⟩
  exact ⟨(p,z/h),Prod.ext rfl (mul_div_cancel₀ z hh.ne')⟩

theorem stretch_edge (hh : 0 < h) : EdgeSegment (stretch h '' S) ↔ EdgeSegment S := by
  obtain ⟨hi,ho⟩ := stretch_bijective hh
  rw [← edge_preimage (stretch_aff h) hi ho,preimage_image_eq _ hi]

theorem stretch_cuts (hh : 0 < h) :
    cuts valid (fun i => stretch h '' V i) R = cuts valid V R := by
  ext e
  simp only [cuts,mem_ofPred_eq,← image_inter (stretch_bijective hh).1,stretch_edge hh]

theorem stretch_set (hh : 0 < h) :
    cutSet valid (fun i => stretch h '' V i) R =
      (fun E => stretch h '' E) '' cutSet valid V R := by
  rw [cutSet,cutSet,stretch_cuts hh,image_image]
  simp only [image_inter (stretch_bijective hh).1]

theorem stretch_one (S : Set Space) : stretch 1 '' S = S := by
  have h : stretch 1 = id := by funext p; simp [stretch]
  rw [h,image_id]

theorem set_member (S : Set Space) (C : Set (Set Space)) :
    Euclid.xyz '' S ∈ (fun E => Euclid.xyz '' E) '' C ↔ S ∈ C := by
  constructor
  · rintro ⟨T,hT,e⟩
    exact (image_eq_image Euclid.xyz.injective).mp e ▸ hT
  · exact fun h => ⟨S,h,rfl⟩

theorem xyz_cuts (hh : 0 < h) :
    (fun E => Euclid.xyz '' E) '' cutSet valid (fun i => stretch h '' V i) R =
      (fun E => Spec.stretch h '' E) '' ((fun E => Euclid.xyz '' E) '' cutSet valid V R) := by
  rw [stretch_set hh,image_image,image_image]
  simp only [image_image]
  rfl

end Prismatoid.Solid

end

/-! ## PrismatoidPaper -/

/-!
Represent all face placements, the net and its folding in the
ordinary Euclidean spaces of the independent statement.
-/

noncomputable section

namespace Prismatoid.Solid

open Set Euclid

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

theorem numbering {J : Type*} {S : Set J} (h : S.Finite) :
    ∃ n : ℕ, Nonempty (Fin n ≃ ↥S) := by
  let : Fintype S := h.fintype
  exact ⟨_,⟨(Fintype.equivFin S).symm⟩⟩

namespace Panel

variable {W : Set Space} {f : Space → Point} (P : Panel K W f)

def intoSpace : Spec.Plane →ᵃⁱ[ℝ] Spec.Space where
  toAffineMap := (xyz_aff.comp (P.back_aff.comp plane_aff)).map
  norm_map := by
    intro v
    change ‖xyz (P.back (xy.symm v))-xyz (P.back (xy.symm 0))‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [xyz_sub,xyz_sq,P.congruent,← xy_sq,← xy_sub,xy.apply_symm_apply,xy.apply_symm_apply,sub_zero]

theorem into_image : P.intoSpace '' (xy '' (f '' W)) = xyz '' W := by
  rw [image_image,image_image]
  apply Set.image_congr
  intro p hp
  change xyz (P.back (xy.symm (xy (f p)))) = xyz p
  rw [xy.symm_apply_apply,P.back_on hp]

end Panel

namespace Layout

def piece (V : I → Set Space) (F : I → Space → Point) (i : I) : Set Spec.Plane :=
  xy '' placed V F i

abbrev paper (valid : I → Prop) (V : I → Set Space) (F : I → Space → Point) : Set Spec.Plane :=
  xy '' net valid V F

def refold : ↥(paper valid V F) → Spec.Space :=
  xyz ∘ M.fold ∘ (xy.image (net valid V F)).symm

theorem refold_xy (x : ↥(net valid V F)) :
    M.refold ((xy.image (net valid V F)) x) = xyz (M.fold x) := by
  simp only [refold,Function.comp_apply,Homeomorph.symm_apply_apply]

theorem refold_cont : Continuous M.refold :=
  xyz.continuous.comp (M.continuous_fold.comp (xy.image _).symm.continuous)

theorem refold_range : Set.range M.refold = frontier (xyz '' K) := by
  unfold refold
  rw [Set.range_comp,Set.range_comp,(xy.image (net valid V F)).symm.surjective.range_eq,Set.image_univ,M.fold_range,
    xyz.image_frontier]

theorem refold_unique (u v : ↥(paper valid V F)) (hu : u.val ∈ interior (paper valid V F))
    (he : M.refold u = M.refold v) : u = v := by
  obtain ⟨u,rfl⟩ := (xy.image (net valid V F)).surjective u
  obtain ⟨v,rfl⟩ := (xy.image (net valid V F)).surjective v
  rw [M.refold_xy,M.refold_xy] at he
  have h : u.val ∈ interior (net valid V F) :=
    (mem_xy _ _).mp (show xy u.val ∈ xy '' interior (net valid V F) by
      rw [xy.image_interior]; exact hu)
  rw [M.single_copy h (xyz.injective he)]

theorem refold_piece (hi : valid i) (v : ↥(piece V F i)) :
    ∃ hv : v.val ∈ paper valid V F, M.refold ⟨v.val,hv⟩ = (M.panel hi).intoSpace v.val := by
  obtain ⟨_,x,hx,rfl⟩ := v
  let u : ↥(net valid V F) := ⟨x,part hi hx⟩
  refine ⟨mem_image_of_mem xy u.property,?_⟩
  change M.refold ((xy.image (net valid V F)) u) = xyz ((M.panel hi).back (xy.symm (xy x)))
  rw [M.refold_xy,xy.symm_apply_apply]
  exact congrArg xyz (M.fold_piece hi hx u.property)

include M

theorem piece_polygon (hi : valid i) : Spec.Polygon (piece V F i) := by
  have h := M.body hi
  obtain ⟨n,⟨e⟩⟩ := numbering M.tree.finite
  refine ⟨h.compact.image xy.continuous,?_,n,fun j =>
    ((M.panel (e j).property).side.aff.comp ((M.panel hi).back_aff.comp plane_aff)).map,?_⟩
  · rw [piece,← xy.image_interior]
    exact h.inside.image _
  · ext x
    obtain ⟨x,rfl⟩ := xy.surjective x
    rw [piece,mem_xy,M.halfplanes hi]
    constructor
    · intro h j
      exact h (e j)
    · intro h j
      obtain ⟨j,rfl⟩ := e.surjective j
      exact h j

theorem piece_separate (hi : valid i) (hj : valid j) (hn : i ≠ j) :
    Disjoint (interior (piece V F i)) (interior (piece V F j)) := by
  rw [piece,piece,← xy.image_interior,← xy.image_interior]
  exact Set.disjoint_image_of_injective xy.injective ((M.no_overlap hi hj hn).mono_right interior_subset)

theorem paper_disk : Nonempty (↥(paper valid V F) ≃ₜ Metric.closedBall (0 : Spec.Plane) 1) :=
  is_disk (M.tree.disk M.embedded M.faces M.compact M.convex)

end Layout

end Prismatoid.Solid

end

/-! ## PrismatoidWhole -/

/-!
A single finite polygonal partition witnesses both the net
definition and the bijection with the original facets.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

theorem reindex {J D : Type*} {S : Set J} {n : ℕ} (e : Fin n ≃ ↥S) (A : J → Set D) :
    (⋃ i, A (e i).val) = ⋃ j ∈ S, A j := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨_,(e i).property,hi⟩
  · intro h
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp h
    obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
    exact mem_iUnion.mpr ⟨i,by rw [hi]; exact h⟩

theorem every_piece (hi : valid i) :
    (M.panel hi).intoSpace '' piece V F i = xyz '' V i := (M.panel hi).into_image

theorem whole : Spec.WholeFacets (xyz '' K) (paper valid V F) M.refold := by
  obtain ⟨n,⟨e⟩⟩ := numbering M.tree.finite
  refine ⟨n,fun i => piece V F (e i).val,fun i => (M.panel (e i).property).intoSpace,
    fun i => M.piece_polygon (e i).property,?_,?_,fun i => M.refold_piece (e i).property,?_,?_⟩
  · intro i j h
    exact M.piece_separate (e i).property (e j).property fun he => h (e.injective (Subtype.ext he))
  · rw [reindex e (piece V F),paper,net,region,image_iUnion₂]
    rfl
  · intro i
    rw [M.every_piece,facet_iff]
    exact M.faces.facets (e i).property
  · intro S hS
    obtain ⟨S,rfl⟩ := xyz_all S
    obtain ⟨i,⟨hi,hi'⟩,hu⟩ := M.faces.covers S (facet_iff.mp hS)
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    refine ⟨j,?_,?_⟩
    · refine (M.every_piece (e j).property).trans ?_
      rw [hj]
      exact congrArg (Set.image xyz) hi'
    · intro k hk
      rw [M.every_piece,image_eq_image xyz.injective] at hk
      apply e.injective
      rw [hj]
      exact Subtype.ext (hu _ ⟨(e k).property,hk⟩)

include M

theorem finite_boundary :
    ∃ n : ℕ, ∃ a b : Fin n → Spec.Plane,
      frontier (paper valid V F) = ⋃ i, segment ℝ (a i) (b i) := by
  obtain ⟨n,⟨e⟩⟩ := numbering M.finite_cuts
  have h (i : Fin n) : ∃ p q, xy '' edgeImage V F (e i).val = segment ℝ p q := by
    obtain ⟨a,b,_,he⟩ := M.cut_segment (e i).property
    exact ⟨xy a,xy b,by rw [he,xy_aff.segment]⟩
  choose a b hab using h
  refine ⟨n,a,b,?_⟩
  rw [paper,← xy.image_frontier,net,M.perimeter,← reindex e,image_iUnion]
  exact iUnion_congr hab

theorem is_net : Spec.IsNetOf (frontier (xyz '' K)) (paper valid V F) M.refold := by
  obtain ⟨n,P,G,hp,hd,hu,hg,_⟩ := M.whole
  exact ⟨M.paper_disk,M.refold_cont,M.refold_range,fun x hx y _ => M.refold_unique x y hx,
    ⟨n,P,hp,hd,hu,G,hg⟩,M.finite_boundary⟩

end Prismatoid.Solid.Layout

end

/-! ## PrismatoidGraphTree -/

/-!
The rooted parent relation is a tree in Mathlib's sense.
Each nonroot vertex supplies one edge and the graph is connected.
-/

noncomputable section

namespace Prismatoid.Solid.Tree

open Set

variable {I : Type*} {valid : I → Prop} {R : I → I → Prop} {r : I}
    (ht : Tree valid R r)

/-- Forget the root and the direction of the parent links. -/
def graph : SimpleGraph (Subtype valid) where
  Adj i j := R i.val j.val ∨ R j.val i.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => ht.distinct (h.elim id id) rfl⟩

def start : Subtype valid := ⟨r,ht.root_valid⟩

theorem path {i : I} (h : Relation.ReflTransGen R r i) (hi : valid i) :
    ht.graph.Reachable ht.start ⟨i,hi⟩ := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail j i _ hj ih =>
    have hadj : ht.graph.Adj ⟨j,(ht.endpoints hj).1⟩ ⟨i,hi⟩ := Or.inl hj
    exact (ih (ht.endpoints hj).1).trans hadj.reachable

theorem connected : ht.graph.Connected := by
  have h (i : Subtype valid) : ht.graph.Reachable ht.start i :=
    ht.path (ht.reaches i.property) i.property
  let : Nonempty (Subtype valid) := ⟨ht.start⟩
  exact ⟨fun i j => (h i).symm.trans (h j)⟩

abbrev Children := {i : Subtype valid // i ≠ ht.start}

theorem exists_parent (x : ht.Children) :
    ∃ p : Subtype valid, R p.val x.val.val := by
  obtain ⟨p,hp,_⟩ := ht.unique_parent x.val.property (fun e => x.property (Subtype.ext e))
  exact ⟨⟨p,(ht.endpoints hp).1⟩,hp⟩

def up (x : ht.Children) : Subtype valid := Classical.choose (ht.exists_parent x)

theorem up_spec (x : ht.Children) : R (ht.up x).val x.val.val :=
  Classical.choose_spec (ht.exists_parent x)

def link (x : ht.Children) : ↥ht.graph.edgeSet := ⟨s(ht.up x,x.val),Or.inl (ht.up_spec x)⟩

theorem link_hits {i j : Subtype valid} (h : R i.val j.val) :
    ∃ x : ht.Children, (ht.link x).val = s(i,j) := by
  have hn : j.val ≠ r := fun e => ht.root_free _ (e ▸ h)
  let x : ht.Children := ⟨j,fun e => hn (congrArg Subtype.val e)⟩
  have hp : ht.up x = i :=
    Subtype.ext ((ht.unique_parent j.property hn).unique (ht.up_spec x) h)
  exact ⟨x,by change s(ht.up x,j) = _; rw [hp]⟩

theorem link_surjective : Function.Surjective ht.link := by
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ i j =>
    change R i.val j.val ∨ R j.val i.val at he
    rcases he with h | h
    · obtain ⟨x,hx⟩ := ht.link_hits h
      exact ⟨x,Subtype.ext hx⟩
    · obtain ⟨x,hx⟩ := ht.link_hits h
      exact ⟨x,Subtype.ext (hx.trans Sym2.eq_swap)⟩

theorem is_tree : ht.graph.IsTree := by
  classical
  let : Finite (Subtype valid) := ht.finite
  let := Fintype.ofFinite (Subtype valid)
  let : Nonempty (Subtype valid) := ⟨ht.start⟩
  have hc : Nat.card ht.Children + 1 = Nat.card (Subtype valid) := by
    unfold Children
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun i => i = ht.start),Fintype.card_subtype_eq]
    exact Nat.sub_add_cancel Fintype.card_pos
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨ht.connected,?_⟩
  exact le_antisymm ((Nat.add_le_add_right
    (Nat.card_le_card_of_surjective ht.link ht.link_surjective) 1).trans_eq hc)
    ht.connected.card_vert_le_card_edgeSet_add_one

end Prismatoid.Solid.Tree

end

/-! ## PrismatoidGraphFaces -/

/-!
The labels in the construction correspond one-to-one to the
actual two-dimensional supporting sections of the solid.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid Geometry

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r l i j : I} {K : Set Space}
  (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)

/-- Convert from the product space used in the construction and
return to the original position of the polyhedron. -/
def restore : Space ≃ₜ Spec.Space := xyz.trans g.toHomeomorph

theorem restore_image (S : Set Space) : restore g '' S = g '' (xyz '' S) := by
  rw [image_image]
  rfl

theorem restore_facet (S : Set Space) :
    Spec.Facet (restore g '' K) (restore g '' S) ↔ Facet K S := by
  rw [restore_image,restore_image,shift_facet_iff,facet_iff]

theorem restore_segment (p q : Space) :
    restore g '' segment ℝ p q = segment ℝ (restore g p) (restore g q) := by
  rw [restore_image,xyz_segment,shift_segment]
  rfl

theorem restore_dim {S : Set Space} (he : EdgeSegment S) :
    Spec.affineDimension (restore g '' S) = 1 := by
  obtain ⟨p,q,hn,rfl⟩ := he
  rw [restore_segment]
  exact dimension_segment (fun e => hn ((restore g).injective e))

include M

theorem corner_dim (hi : valid i) (hj : valid j) :
    Spec.affineDimension (restore g '' V i ∩ restore g '' V j) = 1 ↔
      EdgeSegment (V i ∩ V j) := by
  rw [← image_inter (restore g).injective]
  refine ⟨fun hd => ?_,restore_dim g⟩
  have hl : ¬(V i ∩ V j).Subsingleton := by
    intro h
    rw [dimension_small (h.image _)] at hd
    contradiction
  by_cases e : i = j
  · subst j
    have hh := dimension_plane (M.piece_polygon hi).2.1 (M.panel hi).intoSpace
    rw [M.every_piece] at hh
    rw [inter_self,restore_image,dimension_motion,hh] at hd
    contradiction
  obtain ⟨p,q,he⟩ := M.segment_of_meet hi hj e (by
    by_contra h
    exact hl (fun _ hp => (h ⟨_,hp⟩).elim))
  refine ⟨p,q,?_,he⟩
  rintro rfl
  rw [segment_same] at he
  exact hl (he.symm ▸ subsingleton_singleton)

theorem original_face (hi : valid i) :
    Spec.SupportingFace (restore g '' K) (restore g '' V i) := by
  apply to_support ((restore_facet g _).mpr (M.faces.facets hi))
  rw [restore_image,dimension_motion,← M.every_piece hi]
  exact dimension_plane (M.piece_polygon hi).2.1 _


def faceMap (i : Subtype valid) : Spec.Faces (restore g '' K) :=
  ⟨restore g '' V i.val,M.original_face g i.property⟩

theorem faceMap_bijective : Function.Bijective (M.faceMap g) := by
  constructor
  · intro i j he
    have e : restore g '' V i.val = restore g '' V j.val := congrArg Subtype.val he
    exact Subtype.ext (not_not.mp fun h => M.ne i.property j.property h
      ((image_eq_image (restore g).injective).mp e))
  · rintro ⟨S,hS⟩
    have h := of_support hS (by rw [← (restore g).image_interior]; exact M.inside.image _)
    obtain ⟨S,rfl⟩ : ∃ T, restore g '' T = S := ⟨_,(restore g).image_preimage S⟩
    obtain ⟨i,⟨hi,he⟩,_⟩ := M.faces.covers S ((restore_facet g _).mp h)
    exact ⟨⟨i,hi⟩,Subtype.ext (congrArg (Set.image (restore g)) he)⟩

def index : Spec.Faces (restore g '' K) ≃ Subtype valid :=
  (Equiv.ofBijective (M.faceMap g) (M.faceMap_bijective g)).symm

theorem index_set (S : Spec.Faces (restore g '' K)) :
    restore g '' V (M.index g S).val = S.val :=
  congrArg Subtype.val ((M.index g).symm_apply_apply S)

theorem index_inv (i : Subtype valid) :
    ((M.index g).symm i).val = restore g '' V i.val := rfl

end Prismatoid.Solid.Layout

end

/-! ## PrismatoidGraphNet -/

/-!
Use the supporting sections themselves as the graph vertices.
Distances and the two-dimensional interiors are Euclidean.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid Geometry

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r l i j : I} {K : Set Space}
  (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)

def originalHinges : SimpleGraph (Spec.Faces (restore g '' K)) :=
  SimpleGraph.comap (M.index g) M.tree.graph

theorem hinge_iff {i j : Spec.Faces (restore g '' K)} :
    (M.originalHinges g).Adj i j ↔
      R (M.index g i).val (M.index g j).val ∨ R (M.index g j).val (M.index g i).val := Iff.rfl

def originalPlace (i : Spec.Faces (restore g '' K)) (x : Spec.Space) : Spec.Plane :=
  xy (F (M.index g i).val ((restore g).symm x))

theorem present {i : Spec.Faces (restore g '' K)} {x : Spec.Space} (h : x ∈ i.val) :
    (restore g).symm x ∈ V (M.index g i).val := by
  rw [← M.index_set g i] at h
  obtain ⟨x,hx,rfl⟩ := h
  rwa [(restore g).symm_apply_apply]

theorem present_image (i : Spec.Faces (restore g '' K)) :
    M.originalPlace g i '' i.val = piece V F (M.index g i).val := by
  rw [← M.index_set g i,image_image,piece,placed,image_image]
  apply image_congr
  intro p _
  simp only [originalPlace,Homeomorph.symm_apply_apply]

theorem pivot_dim (i j : Spec.Faces (restore g '' K)) :
    Spec.affineDimension (i.val ∩ j.val) = 1 ↔
      EdgeSegment (V (M.index g i).val ∩ V (M.index g j).val) := by
  rw [← M.corner_dim g (M.index g i).property (M.index g j).property,
    M.index_set g i,M.index_set g j]

def graphNet : Spec.EdgeUnfolding (restore g '' K) where
  place := M.originalPlace g
  hinges := M.originalHinges g
  tree := (SimpleGraph.Iso.comap (M.index g) M.tree.graph).isTree_iff.mpr M.tree.is_tree
  original_edges i j h := by
    apply (M.pivot_dim g i j).mpr
    rcases (M.hinge_iff g).mp h with h | h
    · rw [inter_comm]
      exact (M.embedded.uncut h).1
    · exact (M.embedded.uncut h).1
  rigid i p hp q hq := by
    have h := (M.embedded.rigid (M.index g i).property).2 _ (M.present g hp) _ (M.present g hq)
    have hd (x y : Space) : dist (restore g x) (restore g y) = dist (xyz x) (xyz y) :=
      g.dist_map _ _
    have eq : dist p q = dist (xyz ((restore g).symm p)) (xyz ((restore g).symm q)) := by
      rw [← hd,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    rw [eq,dist_eq_norm,dist_eq_norm,originalPlace,originalPlace]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [xy_sub,xyz_sub,xy_sq,xyz_sq,h]
  joined i j h x hx := by
    have hp := M.present g hx.1
    have hq := M.present g hx.2
    apply congrArg xy
    rcases (M.hinge_iff g).mp h with h | h
    · exact ((M.embedded.uncut h).2 ⟨hq,hp⟩).symm
    · exact (M.embedded.uncut h).2 ⟨hp,hq⟩
  nonoverlap i j h := by
    rw [M.present_image g,M.present_image g]
    exact M.piece_separate (M.index g i).property (M.index g j).property
      (fun e => h ((M.index g).injective (Subtype.ext e)))

end Prismatoid.Solid.Layout

end

/-! ## PrismatoidGraphFolds -/

/-!
The ordinary graph unfolding has the prescribed petal hinges.
Its own planar union folds continuously onto the boundary.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid Geometry

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r l i j : I} {K : Set Space}
  (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)

theorem joined_vertices (i j : Subtype valid) :
    (M.graphNet g).hinges.Adj ((M.index g).symm i) ((M.index g).symm j) ↔
      R i.val j.val ∨ R j.val i.val := by
  change (M.originalHinges g).Adj _ _ ↔ _
  rw [M.hinge_iff g,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem choice (ht : CapTree valid R r l)
    (hb : ∀ ⦃i⦄, valid i → (R r i ↔ EdgeSegment (V i ∩ V r))) :
    (M.graphNet g).PetalChoice (restore g '' V r) (restore g '' V l) := by
  let b : Subtype valid := ⟨r,M.tree.root_valid⟩
  let a : Subtype valid := ⟨l,ht.lid_valid⟩
  obtain ⟨i,hi,hpath⟩ := ht.short
  let s : Subtype valid := ⟨i,(M.tree.endpoints hi).1⟩
  have link := (M.joined_vertices g s a).mpr (Or.inl hi)
  refine ⟨(M.index g).symm b,(M.index g).symm a,rfl,rfl,?_,⟨_,link,?_⟩,_,link,?_⟩
  · intro j
    obtain ⟨j,rfl⟩ := (M.index g).symm.surjective j
    rw [M.joined_vertices,M.index_inv,M.corner_dim g (M.tree.root_valid) j.property,inter_comm]
    change (R r j.val ∨ R j.val r) ↔ _
    rw [or_iff_left (M.tree.root_free _),hb j.property]
  · intro j hj
    obtain ⟨j,rfl⟩ := (M.index g).symm.surjective j
    exact congrArg (M.index g).symm
      (Subtype.ext (ht.one_hinge.unique ((M.joined_vertices g j a).mp hj) (Or.inl hi)))
  · rcases hpath with e | ⟨j,e,f⟩
    · exact Or.inl ((M.joined_vertices g b s).mpr (Or.inl e))
    · let t : Subtype valid := ⟨j,(M.tree.endpoints e).2⟩
      exact Or.inr ⟨_,(M.joined_vertices g b t).mpr (Or.inl e),
        (M.joined_vertices g t s).mpr (Or.inl f)⟩

theorem refold_motion :
    Spec.IsNetOf (frontier (restore g '' K)) (paper valid V F) (g ∘ M.refold) := by
  obtain ⟨d,hc,hr,hi,⟨n,P,hP,hs,hu,G,hG⟩,hf⟩ := M.is_net
  refine ⟨d,g.continuous.comp hc,?_,fun x hx y hy e => hi hx hy (g.injective e),
    ⟨n,P,hP,hs,hu,fun i => g.toAffineIsometry.comp (G i),?_⟩,hf⟩
  · rw [range_comp,hr,restore_image]
    exact g.toHomeomorph.image_frontier _
  · intro i x
    obtain ⟨h,e⟩ := hG i x
    exact ⟨h,congrArg g e⟩

theorem folds : (M.graphNet g).Folds := by
  refine ⟨paper valid V F,g ∘ M.refold,M.refold_motion g,?_,?_⟩
  · change paper valid V F = ⋃ i, M.originalPlace g i '' i.val
    simp only [M.present_image]
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨j,e⟩ := (M.index g).surjective ⟨i,hi⟩
      refine mem_iUnion.mpr ⟨j,?_⟩
      rw [e]
      exact mem_image_of_mem xy hz
    · intro h
      obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp h
      exact mem_image_of_mem _ (part (M.index g i).property hz)
  · intro i x hx
    let j := M.index g i
    let p := (restore g).symm x
    have hp : p ∈ V j.val := M.present g hx
    let z : ↥(net valid V F) := ⟨F j.val p,part j.property (mem_image_of_mem _ hp)⟩
    refine ⟨(xy.image _ z).property,?_⟩
    change g (M.refold (xy.image _ z)) = x
    rw [M.refold_xy]
    have e : M.fold z = p := M.fold_on j.property hp _
    rw [e]
    exact (restore g).apply_symm_apply x

end Prismatoid.Solid.Layout

end

/-! ## PrismatoidGraphExact -/

/-!
Identify all contacts using only the actual graph and its edge
incidences. No labels of the construction occur in the result.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j : I} {K : Set Space} {p : Space}
  (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)

/-- Send a chain of identified points through the bijection with
supporting sections. Every endpoint of a tree edge is a valid label. -/
theorem pass_chain (h : Linked V R p i j) (hi : valid i) (hj : valid j) :
    Relation.EqvGen (fun a b : Spec.Faces (restore g '' K) =>
      (M.graphNet g).hinges.Adj a b ∧ restore g p ∈ a.val ∩ b.val)
      ((M.index g).symm ⟨i,hi⟩) ((M.index g).symm ⟨j,hj⟩) := by
  classical
  let toFace (k : I) := (M.index g).symm (if hk : valid k then ⟨k,hk⟩ else ⟨r,M.tree.root_valid⟩)
  have tag (k : I) (hk : valid k) : toFace k = (M.index g).symm ⟨k,hk⟩ := by
    simp only [toFace,dite_eq_left hk]
  rw [← tag i hi,← tag j hj]
  clear hi hj
  induction h with
  | rel i j e =>
    obtain ⟨hj,hi⟩ := M.tree.endpoints e.1
    rw [tag i hi,tag j hj]
    refine .rel _ _ ⟨(M.joined_vertices g _ _).mpr (Or.inr e.1),?_⟩
    rw [M.index_inv,M.index_inv]
    exact ⟨mem_image_of_mem _ e.2.1,mem_image_of_mem _ e.2.2⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij

theorem exact_contacts : (M.graphNet g).NoExtraContacts := by
  intro u v x hx y hy
  constructor
  · intro he
    have e := (M.embedded.exact_contact (M.index g u).property (M.index g v).property
      (M.present g hx) (M.present g hy)).mp (xy.injective he)
    refine ⟨(restore g).symm.injective e.1,?_⟩
    have hl := M.pass_chain g e.2 (M.index g u).property (M.index g v).property
    rw [Subtype.coe_eta,Subtype.coe_eta,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
      Homeomorph.apply_symm_apply] at hl
    exact hl
  · rintro ⟨rfl,hl⟩
    clear hx hy
    induction hl with
    | rel _ _ h => exact (M.graphNet g).joined _ _ h.1 _ h.2
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij

end Prismatoid.Solid.Layout

end

/-! ## PrismatoidBloomTransport -/

/-!
Pass from the indexed coordinate motion to the actual supporting
faces of the solid, preserving the rigidity and contact relation.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Solid Euclid

variable {I : Type*} {valid : I → Prop} {V : I → Set Space}
variable {R : I → I → Prop} {F : I → Space → Point} {r : I} {K : Set Space}

def admissible (V : I → Set Space) (R : I → I → Prop) (m : I → Space → Space) : Prop :=
  (∀ i, ∀ p ∈ V i, ∀ q ∈ V i, square (m i p - m i q) = square (p-q)) ∧
  (∀ i j, R i j → ∀ p ∈ V i ∩ V j, m i p = m j p)

theorem admissible_congr {a b : I → Space → Space}
    (h : admissible V R a) (he : ∀ i, EqOn (a i) (b i) (V i)) : admissible V R b := by
  refine ⟨?_,?_⟩
  · intro i p hp q hq
    rw [← he i hp,← he i hq]
    exact h.1 i p hp q hq
  · intro i j hr p hp
    rw [← he i hp.1,← he j hp.2]
    exact h.2 i j hr p hp

theorem MotionBetween.finish_admissible {a b : I → Space → Space}
    (m : MotionBetween V (admissible V R) a b) : admissible V R b :=
  admissible_congr (m.allowed 1 (by simp)) m.finish

/-- A motion from the original positions to the prescribed flat
placement in product coordinates. -/
abbrev LayoutOpening (V : I → Set Space) (R : I → I → Prop) (F : I → Space → Point)
    (valid : I → Prop) :=
  MotionBetween (fun i : Subtype valid => V i.val)
    (admissible (fun i : Subtype valid => V i.val) (fun i j : Subtype valid => R i.val j.val))
    (fun _ => id) (fun i p => lift 0 (F i.val p))

theorem level_isometry : Isometry (Spec.level 0) := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨p,rfl⟩ := xy.surjective p
  obtain ⟨q,rfl⟩ := xy.surjective q
  rw [← xyz_lift,← xyz_lift,dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [xy_sub,xyz_sub,xy_sq,xyz_sq]
  simp [square,lift]

def tableEmbedding : Spec.Plane →ᵃⁱ[ℝ] Spec.Space :=
  level_isometry.affineIsometryOfStrictConvexSpace

theorem restore_dist_sq (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (p q : Space) :
    dist (Layout.restore g p) (Layout.restore g q) ^ 2 = square (p-q) := by
  change dist (g (xyz p)) (g (xyz q)) ^ 2 = _
  rw [g.dist_map,dist_eq_norm,xyz_sub,xyz_sq]

theorem to_plane_isometry {E : Point → Space}
    (hE : ∀ p q, square (E p-E q) = FanMotion.sq (p-q)) :
    Isometry (xyz ∘ E ∘ xy.symm) := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨p,rfl⟩ := xy.surjective p
  obtain ⟨q,rfl⟩ := xy.surjective q
  simp only [Function.comp_apply,Homeomorph.symm_apply_apply,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [xyz_sub,xy_sub,xyz_sq,xy_sq]
  exact hE p q

theorem layout_blooms_in (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (E : Point → Space) (hE : ∀ p q, square (E p-E q) = FanMotion.sq (p-q))
    (m : MotionBetween (fun i : Subtype valid => V i.val)
      (admissible (fun i : Subtype valid => V i.val) (fun i j : Subtype valid => R i.val j.val))
      (fun _ => id) (fun i p => E (F i.val p))) :
    (M.graphNet g).Blooms := by
  let embed := (to_plane_isometry hE).affineIsometryOfStrictConvexSpace
  let J := M.index g
  let S := Layout.restore g
  let f (t : ℝ) (i : Spec.Faces (S '' K)) (p : Spec.Space) :=
    S (m.position t (J i) (S.symm p))
  refine ⟨f,g.toAffineIsometry.comp embed,?_,?_,?_,?_,?_⟩
  · intro i
    exact S.continuous.comp_continuousOn ((m.continuous (J i)).comp
      (continuous_fst.prodMk (S.symm.continuous.comp continuous_snd)).continuousOn
      (fun _ hz => ⟨hz.1,M.present g hz.2⟩))
  · intro t ht i p hp q hq
    change dist (S (m.position t (J i) (S.symm p))) (S (m.position t (J i) (S.symm q))) = dist p q
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [restore_dist_sq,← S.apply_symm_apply p,← S.apply_symm_apply q]
    rw [S.symm_apply_apply,S.symm_apply_apply,restore_dist_sq]
    exact (m.allowed t ht).1 _ _ (M.present g hp) _ (M.present g hq)
  · intro t ht i j he p hp
    change S (m.position t (J i) (S.symm p)) = S (m.position t (J j) (S.symm p))
    apply congrArg S
    rcases (M.hinge_iff g).mp he with ha | ha
    · exact (m.allowed t ht).2 _ _ ha _ ⟨M.present g hp.1,M.present g hp.2⟩
    · exact ((m.allowed t ht).2 _ _ ha _ ⟨M.present g hp.2,M.present g hp.1⟩).symm
  · intro i p hp
    have hx := M.present g hp
    constructor
    · change S (m.position 0 (J i) (S.symm p)) = p
      rw [m.start _ _ hx,id_eq,S.apply_symm_apply]
    · change S (m.position 1 (J i) (S.symm p)) = _
      rw [m.finish _ _ hx]
      change g (xyz (E (F (J i).val (S.symm p)))) =
        g (xyz (E (xy.symm (xy (F (J i).val (S.symm p))))))
      rw [Homeomorph.symm_apply_apply]
  · intro s hs t ht hst i j p hp q hq he
    apply congrArg S
    exact m.contacts s hs t ht hst _ _ _ (M.present g hp) _ (M.present g hq) (S.injective he)

theorem layout_blooms (M : Layout K valid V R r F) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (m : LayoutOpening V R F valid) : (M.graphNet g).Blooms := by
  apply layout_blooms_in M g (lift 0) _ m
  intro p q
  simp [lift,square]

end Prismatoid.Bloom

end

/-! ## PrismatoidLevels -/

/-!
Linear height functions and two finite convex hulls. The input test
on the extreme points is enough, even with redundant generators.
-/

noncomputable section

namespace Prismatoid.Geometry

open Set Topology

variable {K B A : Set Spec.Space} {v : Spec.Space} {c d : ℝ}

def HasNet (K : Set Spec.Space) := ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts

def finiteHull (K : Set Spec.Space) :=
  ∃ S : Set Spec.Space, S.Finite ∧ K = convexHull ℝ S

structure Layers (K B A : Set Spec.Space) : Prop where
  inside : (interior K).Nonempty
  body : K = convexHull ℝ (B ∪ A)
  bottom : finiteHull B
  top : finiteHull A
  planes : ∃ (v : Spec.Space) (c d : ℝ), v ≠ 0 ∧ c ≠ d ∧
    (∀ x ∈ B, inner ℝ v x = c) ∧ (∀ x ∈ A, inner ℝ v x = d)

theorem Layers.swap (hp : Layers K B A) : Layers K A B := by
  obtain ⟨v,c,d,hn,hl,hc,hd⟩ := hp.planes
  exact ⟨hp.inside,by rw [union_comm,hp.body],hp.top,hp.bottom,v,d,c,hn,hl.symm,hd,hc⟩

theorem Layers.orient (hp : Layers K B A) :
    ∃ (v : Spec.Space) (c d : ℝ), v ≠ 0 ∧ c < d ∧
      (∀ x ∈ B, inner ℝ v x = c) ∧ (∀ x ∈ A, inner ℝ v x = d) := by
  obtain ⟨v,c,d,hn,hl,hc,hd⟩ := hp.planes
  rcases hl.lt_or_gt with h | h
  · exact ⟨_,_,_,hn,h,hc,hd⟩
  exact ⟨-v,-c,-d,neg_ne_zero.mpr hn,neg_lt_neg h,
    fun p he => by rw [inner_neg_left,hc _ he],fun p he => by rw [inner_neg_left,hd _ he]⟩

theorem keep_level (h : ∀ x ∈ B, inner ℝ v x = c) :
    ∀ x ∈ convexHull ℝ B, inner ℝ v x = c := by
  suffices convexHull ℝ B ⊆ {x | inner ℝ v x = c} from fun _ hx => this hx
  apply convexHull_min (fun p hp => h p hp)
  intro x hx y hy a b _ _ e
  change inner ℝ v x = c at hx
  change inner ℝ v y = c at hy
  change inner ℝ v (a • x + b • y) = c
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hx,hy,← add_mul,e,one_mul]

theorem one_level_impossible (hi : (interior K).Nonempty) (hn : v ≠ 0)
    (h : ∀ x ∈ K, inner ℝ v x = c) : False := by
  obtain ⟨x,hx⟩ := hi
  let f (t : ℝ) := x + t • v
  have hc : Continuous f := by unfold f; fun_prop
  have hm : f ⁻¹' K ∈ nhds 0 := hc.continuousAt.preimage_mem_nhds
    (by simpa [f] using mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t,ht,hp⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (show f ⁻¹' K ∈ nhdsWithin (0 : ℝ) (Ioi 0) from nhdsWithin_le_nhds hm)
      self_mem_nhdsWithin)
  have he := h (x + t • v) ht
  rw [inner_add_right,real_inner_smul_right,h _ (interior_subset hx)] at he
  exact (lt_add_of_pos_right c (mul_pos (show 0 < t from hp)
    (real_inner_self_pos.mpr hn))).ne he.symm

theorem Layers.nonempty (hp : Layers K B A) : B.Nonempty := by
  obtain ⟨v,c,d,hn,_,_,hd⟩ := hp.planes
  by_contra h
  have he := hp.body
  rw [not_nonempty_iff_eq_empty.mp h,empty_union] at he
  exact one_level_impossible (he ▸ hp.inside) hn (keep_level hd)

theorem levels_of_vertices (hp : Spec.OnTwoPlanes K) :
    ∃ B A : Set Spec.Space, Layers K B A := by
  obtain ⟨hi,⟨f,rfl⟩,v,c,d,hn,hl,hv⟩ := hp
  let S := convexHull ℝ (f : Set Spec.Space)
  let T := S.extremePoints ℝ
  have hf : T.Finite := f.finite_toSet.subset extremePoints_convexHull_subset
  have e : convexHull ℝ T = S := by
    have h := closure_convexHull_extremePoints (f.finite_toSet.isCompact_convexHull ℝ)
      (convex_convexHull ℝ _)
    exact (hf.isCompact_convexHull ℝ).isClosed.closure_eq.symm.trans h
  let U := {p ∈ T | inner ℝ v p = c}
  let V := {p ∈ T | inner ℝ v p = d}
  have he : U ∪ V = T := by
    ext p
    exact ⟨fun h => h.elim And.left And.left,
      fun h => (hv _ h).imp (fun hc => ⟨h,hc⟩) (fun hd => ⟨h,hd⟩)⟩
  refine ⟨convexHull ℝ U,convexHull ℝ V,hi,?_,⟨U,hf.subset (fun _ h => h.1),rfl⟩,
    ⟨V,hf.subset (fun _ h => h.1),rfl⟩,v,c,d,hn,hl.ne,keep_level (fun _ h => h.2),
    keep_level (fun _ h => h.2)⟩
  rw [convexHull_convexHull_union_left,convexHull_convexHull_union_right,he,e]

end Prismatoid.Geometry

end

/-! ## PrismatoidThinChart -/

/-!
Normalization for a point or segment as upper cap. The ordinary split
in every bottom gap suffices. There is no lid edge to select.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Motion Circular Directions

variable {A B : Set Point} {x a : ℝ} {P : Footprint B} {Q : CapSet A}

theorem thin_support (ha : ¬Full A) : ∃ x ∈ Ioc 0 (2*π), exposed A x = A := by
  unfold Full at ha
  push Not at ha
  obtain ⟨y,h⟩ := ha
  obtain ⟨x,hx,r,hr,he⟩ := polar_exists (normal_polar y).ne_zero
  have h' (p : Point) : proj y p = r * proj x p := by
    rw [← dot_proj]
    change frame y 1 0 = _ at he
    rw [← he,dot_proj,one_mul]
  refine ⟨x,hx,Set.ext fun p => ⟨fun hh => hh.1,fun hp => ⟨hp,fun q hq => ?_⟩⟩⟩
  have hm := h _ hp _ hq
  rw [h',h'] at hm
  exact le_of_mul_le_mul_left hm hr

theorem CapSet.flat (Q : CapSet A) (ha : ¬Full A) : ∃ p q, A = segment ℝ p q := by
  obtain ⟨x,_,he⟩ := thin_support ha
  exact ⟨_,_,he.symm.trans (Q.exposed_eq x)⟩

theorem flat_layer {p q : Point} (h : ℝ) (e : A = segment ℝ p q) : Thin (layer A h) := by
  rw [e,layer,(lift_aff _).segment]
  exact thin_segment _ _

theorem CapSet.moved_flat (Q : CapSet A) (ha : ¬Full A) (m : Motion) :
    ¬Full (m.f '' A) := by
  obtain ⟨p,q,rfl⟩ := Q.flat ha
  intro hf
  exact not_thin_layer hf 0 (flat_layer 0 (m.aff.segment _ _))

namespace Footprint

/-- Here we may minimize over every base edge, since there is no
second two-dimensional cap to connect. -/
structure AllEdges (P : Footprint B) (Q : CapSet A) (a : ℝ) : Prop where
  edge : a ∈ P.edges
  low : ∀ x ∈ P.edges, score B A a ≤ score B A x

theorem AllEdges.spun (h : AllEdges P Q a) : AllEdges (P.spun a) (rotate_set Q a) (2*π) := by
  have hr := P.edge_range h.edge
  have ha : a ∈ Icc 0 (2*π) := ⟨hr.1.le,hr.2⟩
  constructor
  · rw [P.spun_edges ha]
    exact Finset.mem_image.mpr ⟨a,h.edge,wrap_root _⟩
  intro x hx
  rw [P.spun_edges ha] at hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [← wrap_root a,P.spun_score Q,P.spun_score Q]
  exact h.low y hy

theorem AllEdges.bound (h : AllEdges P Q (2*π)) (hx : x ∈ closed P.edges) :
    score (relative B (Q.rightV 0)) (body Q.edges Q.len) 0 ≤
      score (relative B (Q.rightV 0)) (body Q.edges Q.len) x := by
  rw [Q.recovered,P.relative_score Q,P.relative_score Q]
  obtain ⟨hl,hr⟩ := (closed_ok P.cycle).range _ hx
  rcases hl.eq_or_lt with e | e
  · rw [e]
  rcases hr.eq_or_lt with f | f
  · rw [f,score_end]
  rw [← score_end B A]
  exact h.low _ ((in_closed ⟨e,f⟩).mp hx)

def AllEdges.chart (h : AllEdges P Q (2*π)) : Chart where
  B := relative B (Q.rightV 0)
  t := closed P.edges
  base := P.as_base h.edge _
  s := Q.edges
  ℓ := Q.len
  cap := Q.cycle
  guard := Or.inr fun _ => h.bound
  best := fun _ hx => h.bound hx.1

theorem side_chart (P : Footprint B) (Q : CapSet A) :
    ∃ (m : Motion) (c : Chart), m.f '' B = c.B ∧ m.f '' A = c.A := by
  obtain ⟨a,ha,hm⟩ := P.edges.exists_min_image (score B A) P.edges_nonempty
  have h : AllEdges P Q a := ⟨ha,hm⟩
  let d := rotate_set Q a
  let t := (Motion.shift (d.rightV 0)).comp (spin a)
  refine ⟨t,h.spun.chart,?_,?_⟩
  · change ((Motion.shift (d.rightV 0)).f ∘ (spin a).f) '' B = _
    rw [image_comp,shift_image]
    rfl
  · change ((Motion.shift (d.rightV 0)).f ∘ (spin a).f) '' A = _
    rw [image_comp,shift_image,← d.recovered]
    rfl

theorem flat_chart (P : Footprint B) (Q : CapSet A) (ha : ¬Full A) :
    ∃ (m : Motion) (c : Chart), m.f '' B = c.B ∧ m.f '' A = c.A ∧ ¬Full c.A ∧ Nonempty (Plan c) := by
  obtain ⟨m,c,hb,he⟩ := P.side_chart Q
  have hc : ¬Full c.A := he ▸ Q.moved_flat ha m
  obtain ⟨_,b,_,h,_⟩ := (c.base.edge 0 c.base.list.start).endpoints
  exact ⟨m,c,hb,he,hc,⟨0,b,h,Or.inl ⟨rfl,fun hh => (hc hh).elim⟩⟩⟩

end Footprint

end Prismatoid

end

/-! ## PrismatoidLidless -/

/-!
Remove the lid leaf and its hinge. All contacts of the remaining
faces are still explained by chains of retained edges.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid

variable {c : Chart} {w : Plan c} {i j : FaceId} {p q : Space} {h : ℝ}

def sideLabel (c : Chart) (i : FaceId) : Prop := c.valid i ∧ i ≠ .lid

def sideParent (w : Plan c) (j i : FaceId) : Prop := w.parent j i ∧ i ≠ .lid

theorem parent_ne_top (h : w.parent j i) : j ≠ .lid := by
  obtain ⟨_,h⟩ := h
  exact h.not_lid

theorem side_reaches (h : Relation.ReflTransGen w.parent .base i) (hi : i ≠ .lid) :
    Relation.ReflTransGen w.sideParent .base i := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail (ih (parent_ne_top step)) ⟨step,hi⟩

theorem side_tree (w : Plan c) : Tree (sideLabel c) w.sideParent .base := by
  refine ⟨w.tree.finite.subset (fun _ hi => hi.1),⟨trivial,by intro e; cases e⟩,?_,
    fun j he => w.root_no_parent j he.1,?_,
    fun _ hi => side_reaches (w.reaches hi.1) hi.2,?_⟩
  · intro j i h
    have hv := w.tree.endpoints h.1
    exact ⟨⟨hv.1,parent_ne_top h.1⟩,hv.2,h.2⟩
  · intro i hi hn
    obtain ⟨j,hj,hu⟩ := w.unique_parent hi.1 hn
    exact ⟨j,⟨hj,hi.2⟩,fun _ he => hu _ he.1⟩
  · exact Subrelation.wf (fun he => he.1) w.wellFounded

/-- Contract the extra leaf onto its unique neighbor in every
identification chain. -/
def away (w : Plan c) (i : FaceId) :=
  match i with
  | .lid => w.socket
  | _ => i

theorem away_fixed (w : Plan c) (hi : i ≠ .lid) : w.away i = i := by
  cases i <;> first | rfl | contradiction

theorem side_connection (hl : Linked (c.source h) w.parent p i j) :
    Linked (c.source h) w.sideParent p (w.away i) (w.away j) := by
  induction hl with
  | rel i j e =>
    rw [w.away_fixed (parent_ne_top e.1)]
    by_cases hi : i = .lid
    · subst i
      have hj := w.one_cap_hinge.unique (Or.inl e.1)
        (Or.inl (show w.parent w.socket .lid from ⟨_,.cap⟩))
      rw [hj]
      exact .refl _
    rw [w.away_fixed hi]
    exact .rel i j ⟨⟨e.1,hi⟩,e.2⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij

theorem side_embedded (w : Plan c) (hh : 0 < h) :
    Embedded (sideLabel c) (c.source h) w.sideParent (w.placeMap h) := by
  have hu : ∀ ⦃j i⦄, w.sideParent j i → EdgeSegment (c.source h i ∩ c.source h j) ∧
      EqOn (w.placeMap h i) (w.placeMap h j) (c.source h i ∩ c.source h j) := by
    rintro j i ⟨⟨_,e⟩,hi⟩
    exact ⟨(e.incidence hh).1 (Or.inl hi),(e.incidence hh).2.1⟩
  refine ⟨fun i hi => ⟨(w.develops hh hi.1).1,(w.develops hh hi.1).2.1⟩,hu,?_⟩
  intro i j hi hj p q hp hq
  constructor
  · intro he
    obtain ⟨rfl,hl⟩ := exact_identification (w := w) hh hi.1 hj.1 hp hq he
    have e := side_connection hl
    rw [w.away_fixed hi.2,w.away_fixed hj.2] at e
    exact ⟨rfl,e⟩
  · rintro ⟨rfl,hl⟩
    exact linked_agree (V := c.source h) (F := w.placeMap h) (R := w.sideParent)
      (fun _ _ e => (hu e).2) hl

end Prismatoid.Plan

end

/-! ## PrismatoidThinLayout -/

/-!
The base and side walls are precisely the facets for a point or
segment as the upper cap. Transfer their layout back to the input.
-/

noncomputable section

namespace Prismatoid

open Set Real Petals Sectors ArcTest FanMotion Polygon Reversal Coordinates Events Native FanChain Solid Motion Circular Directions

variable {A B : Set Point} {h : ℝ} {p : Space} {c : Chart} {i : FaceId}

namespace Chart

theorem thin_end (ha : ¬Full c.A) (h : ℝ) : Thin (c.source h .lid) := by
  obtain ⟨x,hx,he⟩ := thin_support ha
  have ht : c.A = segment ℝ (before c.s c.ℓ x) (Assembly.afterVertex c.s c.ℓ x) :=
    he.symm.trans (Set.ext fun _ => c.cap.face hx)
  exact flat_layer h ht

theorem side_catalog (ha : ¬Full c.A) (hh : 0 < h) :
    Catalog (hull c.B c.A h) (Plan.sideLabel c) (c.source h) := by
  refine ⟨fun _ hi => c.facet_of_present hh hi.1 (fun e => (hi.2 e).elim),?_⟩
  intro S hs
  obtain ⟨i,hi,rfl⟩ := c.enumerate hh hs
  have hn : i ≠ .lid := fun e => hs.1 (e.symm ▸ thin_end ha h)
  exact ⟨i,⟨⟨hi,hn⟩,rfl⟩,fun _ hj => c.injective hh hj.1.1 hi hj.2⟩

theorem side_boundary (ha : ¬Full c.A) (hh : 0 < h)
    (hi : (interior (hull c.B c.A h)).Nonempty) :
    (⋃ i ∈ {i | Plan.sideLabel c i}, c.source h i) = frontier (hull c.B c.A h) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
    exact ((side_catalog ha hh).facets hi).frontier hp
  intro hp
  obtain ⟨i,hi,hp'⟩ := c.boundary_member hi hp
  by_cases hn : i = .lid
  · subst i
    obtain ⟨x,hx,he⟩ := thin_support ha
    obtain ⟨y,hy,hw⟩ := c.event_after hx
    obtain ⟨b,hb⟩ := c.base_pt x
    obtain ⟨a,he',rfl⟩ := hp'
    have hs : Supports c.A x a := show a ∈ exposed c.A x by rwa [he]
    refine mem_iUnion₂.mpr ⟨c.label y,⟨c.genuine hy,?_⟩,?_⟩
    · unfold label
      split <;> simp
    rw [c.label_source]
    exact hw h (wall_high hb hs h)
  exact mem_iUnion₂.mpr ⟨_,⟨hi,hn⟩,hp'⟩

end Chart

namespace Motion

def spatial (m : Motion) : Space ≃ₜ Space :=
  let e : Space ≃ Space := Equiv.ofBijective _ ⟨m.over_inj,m.over_onto⟩
  ⟨e,m.over_aff.continuous_space,(m.over_aff.inverse e.left_inv e.right_inv).continuous_space⟩

variable (m : Motion) {K : Set Space} {I : Type*} {valid : I → Prop}
  {V : I → Set Space} {R : I → I → Prop} {r : I} {F : I → Space → Point}

theorem layout_pull (M : Layout K valid V R r F) :
    Layout (m.over ⁻¹' K) valid (fun i => m.over ⁻¹' V i) R r (fun i => F i ∘ m.over) := by
  refine ⟨m.spatial.isCompact_preimage.mpr M.compact,m.over_aff.convex_preimage M.convex,?_,
    M.tree,M.faces.pull m.over_aff m.over_inj m.over_onto,?_,m.embedded_pull M.embedded⟩
  · change (interior (m.spatial ⁻¹' K)).Nonempty
    rw [← m.spatial.preimage_interior]
    exact M.inside.preimage m.spatial.surjective
  · rw [← frontier_preimage,← M.boundary]
    simp only [preimage_iUnion]

end Motion

/-- Use one choice of hinges at all heights even if there is no lid. -/
theorem open_layout (hb : Footprint B) (ha : CapSet A) (ht : ¬Full A) :
    ∃ (valid : FaceId → Prop) (V : FaceId → Set Space) (R : FaceId → FaceId → Prop),
      ∀ h : ℝ, 0 < h → (interior (hull B A h)).Nonempty →
        ∃ F : FaceId → Space → Point, Layout (hull B A h) valid
          (fun i => stretch h '' V i) R .base F := by
  obtain ⟨m,c,eb,ea,hs,⟨w⟩⟩ := hb.flat_chart ha ht
  refine ⟨Plan.sideLabel c,fun i => m.over ⁻¹' c.source 1 i,w.sideParent,?_⟩
  intro h hh hi
  have inside : (interior (hull c.B c.A h)).Nonempty := by
    rw [← eb,← ea,← m.hull_image]
    change (interior (m.spatial '' hull B A h)).Nonempty
    rw [← m.spatial.image_interior]
    exact hi.image _
  have M : Layout (hull c.B c.A h) (Plan.sideLabel c) (c.source h) w.sideParent
      .base (w.placeMap h) :=
    ⟨hull_compact c.base.compact (Polygon.compact _ _) h,
      hull_convex c.base.convex (Polygon.convex _ _) h,inside,w.side_tree,
      Chart.side_catalog hs hh,Chart.side_boundary hs hh inside,w.side_embedded hh⟩
  refine ⟨fun i => w.placeMap h i ∘ m.over,?_⟩
  simp only [stretch_pull,stretch_source]
  have M' := m.layout_pull M
  rw [← eb,← ea,m.hull_preimage] at M'
  exact M'

end Prismatoid

end

/-! ## PrismatoidFrame -/

/-!
Move two polygons on parallel support planes to heights zero and h.
A single Euclidean reflection and translation suffice.
-/

noncomputable section

namespace Prismatoid.Geometry

open Set Spec

variable {B A K : Set Spec.Space}

theorem axis (v : Spec.Space) (hn : v ≠ 0) (c : ℝ) :
    ∃ g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space, ∀ x : Spec.Space, (g x) 2 = (inner ℝ v x - c) / ‖v‖ := by
  let e : Spec.Space := EuclideanSpace.single 2 1
  have he : ‖v‖ = ‖‖v‖ • e‖ := by
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg v)]
    simp [e]
  let R := (Submodule.span ℝ ({v - ‖v‖ • e} : Set Spec.Space))ᗮ.reflection
  have hv : R v = ‖v‖ • e := Submodule.reflection_sub he
  let t := level (-c / ‖v‖) 0
  refine ⟨R.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Spec.Space t),?_⟩
  intro x
  change -c / ‖v‖ + (R x) 2 = _
  have eq : inner ℝ v x = ‖v‖ * (R x) 2 := by
    rw [← R.inner_map_map,hv,real_inner_smul_left]
    simp [e,EuclideanSpace.inner_single_left]
  rw [eq,sub_div,mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hn)]
  ring

theorem level_aff (t : ℝ) : Solid.Aff (level t) := by
  have h := Euclid.xyz_aff.comp ((Solid.lift_aff t).comp Euclid.plane_aff)
  exact h

theorem level_injective (t : ℝ) : Function.Injective (level t) := by
  intro x y e
  apply Euclid.xy.symm.injective
  exact congrArg Prod.fst (congrArg Euclid.xyz.symm e)

theorem image_hull (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (K : Set Spec.Space) :
    g '' convexHull ℝ K = convexHull ℝ (g '' K) :=
  g.toAffineEquiv.toAffineMap.image_convexHull _

theorem cap_to_plane (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (hf : ∃ s : Finset Spec.Space, B = convexHull ℝ (s : Set Spec.Space))
    (hd : affineDimension B = 2) (t : ℝ) (ht : ∀ p ∈ B, (g p) 2 = t) :
    ∃ b : Finset Spec.Plane, (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty ∧
      g '' B = cap b t := by
  obtain ⟨s,rfl⟩ := hf
  let project : Spec.Space → Spec.Plane := fun p => !₂[(g p) 0,(g p) 1]
  have hfin := (Finset.finite_toSet s).image project
  let b := hfin.toFinset
  have h : g '' convexHull ℝ (s : Set Spec.Space) = cap b t := by
    rw [image_hull,cap,(level_aff t).convex_hull,show (b : Set Spec.Plane) = _ from hfin.coe_toFinset,
      image_image]
    apply congrArg (convexHull ℝ)
    apply Set.image_congr
    intro p hp
    have e := ht p (subset_convexHull ℝ _ hp)
    exact (Euclid.inverse3 (g p)).symm.trans (by rw [← e]; rfl)
  have e : affineDimension (cap b t) = 2 := by rw [← h,dimension_motion,hd]
  refine ⟨b,rank_plane (convex_convexHull ℝ _) ?_,h⟩
  exact (dimension_image (level_aff t).map (level_injective t) _).symm.trans e

theorem frame (hp : IsPrismatoid K B A) :
    ∃ (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) (b a : Finset Spec.Plane) (h : ℝ),
      (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty ∧
      (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty ∧ 0 < h ∧
      K = g '' prism b a h ∧ B = g '' cap b 0 ∧ A = g '' cap a h := by
  obtain ⟨hk,hb,ha,db,da,v,c,d,hn,hl,hc,hd⟩ := hp
  obtain ⟨g,hg⟩ := axis v hn c
  let h := (d-c)/‖v‖
  obtain ⟨b,ib,eb⟩ := cap_to_plane g hb db 0 (fun p hp => by rw [hg,hc _ hp,sub_self,zero_div])
  obtain ⟨a,ia,ea⟩ := cap_to_plane g ha da h (fun p hp => by rw [hg,hd _ hp])
  have ek : g '' K = prism b a h := by
    rw [hk,image_hull,image_union,eb,ea,cap,cap,(level_aff _).convex_hull,
      (level_aff _).convex_hull,convexHull_convexHull_union_left,
      convexHull_convexHull_union_right]
    rfl
  have back (S : Set Spec.Space) : S = g.symm '' (g '' S) := by
    rw [image_image]
    simp
  exact ⟨g.symm,b,a,h,ib,ia,div_pos (sub_pos.mpr hl) (norm_pos_iff.mpr hn),
    ek ▸ back K,eb ▸ back B,ea ▸ back A⟩

end Prismatoid.Geometry

end

/-! ## PrismatoidRealize -/

/-!
Conclude all the Euclidean assertions about the individual
uncut cap edges, the cut set and the net.
-/

noncomputable section

namespace Prismatoid.Solid.Layout

open Set Euclid

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)

theorem boundary_xy (x : ↥(net valid V F)) :
    ((xy.image (net valid V F)) x).val ∈ frontier (paper valid V F) ↔
      x.val ∈ frontier (net valid V F) := by
  rw [paper,← xy.image_frontier]
  exact mem_xy _ _

theorem refold_boundary :
    M.refold '' {x | x.val ∈ frontier (paper valid V F)} =
      ⋃₀ ((fun E => xyz '' E) '' cutSet valid V R) := by
  rw [← image_sUnion,← M.cuts_boundary]
  ext p
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,rfl⟩ := (xy.image (net valid V F)).surjective u
    exact ⟨_,⟨x,(boundary_xy x).mp hu,rfl⟩,(M.refold_xy x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,(boundary_xy x).mpr hx,M.refold_xy x⟩

theorem refold_split {E : Set Space} (h : E ∈ cutSet valid V R) :
    ∃ p q : Spec.Space, p ≠ q ∧ xyz '' E = segment ℝ p q ∧
      ∀ z ∈ openSegment ℝ p q, ∃ x y : ↥(paper valid V F), x ≠ y ∧
        x.val ∈ frontier (paper valid V F) ∧ y.val ∈ frontier (paper valid V F) ∧
        M.refold x = z ∧ M.refold y = z := by
  obtain ⟨p,q,hn,he,hs⟩ := M.two_copies h
  refine ⟨xyz p,xyz q,fun e => hn (xyz.injective e),by rw [he,xyz_segment],?_⟩
  rw [← xyz_open]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,y,hn,hx,hy,he,hf⟩ := hs z hz
  exact ⟨(xy.image _) x,(xy.image _) y,fun e => hn ((xy.image _).injective e),
    (boundary_xy x).mpr hx,(boundary_xy y).mpr hy,
    (M.refold_xy x).trans (congrArg xyz he),(M.refold_xy y).trans (congrArg xyz hf)⟩

theorem to_spec {l : I} (ht : CapTree valid R r l)
    (hb : ∀ ⦃i⦄, valid i → (R r i ↔ EdgeSegment (V i ∩ V r))) :
    Spec.Petal (xyz '' K) (xyz '' V r) (xyz '' V l)
      ((fun E => xyz '' E) '' cutSet valid V R) (paper valid V F) M.refold := by
  refine ⟨M.is_net,M.refold_unique,M.whole,?_,M.refold_boundary,?_,?_,?_⟩
  · rintro _ ⟨S,hs,rfl⟩
    exact edge_iff.mpr (M.cut_edge hs)
  · rintro _ ⟨S,hs,rfl⟩
    exact M.refold_split hs
  · rintro _ ⟨S,hs,rfl⟩ h
    exact M.base_whole hb hs ((image_subset_image_iff xyz.injective).mp h)
  · obtain ⟨E,⟨he,hs,hc⟩,hu⟩ := M.lid_one ht
    refine ⟨xyz '' E,⟨edge_iff.mpr he,image_mono hs,mt (set_member _ _).mp hc⟩,?_⟩
    rintro T ⟨h₁,h₂,h₃⟩
    obtain ⟨T,rfl⟩ := xyz_all T
    exact congrArg (Set.image xyz) (hu T ⟨edge_iff.mp h₁,
      (image_subset_image_iff xyz.injective).mp h₂,mt (set_member _ _).mpr h₃⟩)

end Prismatoid.Solid.Layout

end

/-! ## PrismatoidVertices -/

/-!
Vertices are the extreme points of the solid. Every cut segment has
vertices as endpoints, and every vertex belongs to a cut segment.
In fact every copy of an extreme point is on the net's perimeter.
-/

noncomputable section

namespace Prismatoid.Solid

open Set AffineMap

variable {D E : Type*} [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]
  {f : D → E} {S : Set D} {a b : D}

theorem Aff.extreme_image (hf : Aff f) (hc : Convex ℝ S) (hi : InjOn f S) :
    (f '' S).extremePoints ℝ = f '' S.extremePoints ℝ := by
  ext x
  rw [mem_extremePoints_iff_forall_segment]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,h⟩
    refine ⟨p,mem_extremePoints_iff_forall_segment.mpr ⟨hp,?_⟩,rfl⟩
    intro a ha b hb hs
    have he : f p ∈ _root_.segment ℝ (f a) (f b) := by rw [← hf.segment]; exact mem_image_of_mem _ hs
    exact (h _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) he).imp
      (hi ha hp) (hi hb hp)
  · rintro ⟨p,hp,rfl⟩
    refine ⟨mem_image_of_mem _ hp.1,?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hs
    rw [← hf.segment] at hs
    obtain ⟨q,hq,hq'⟩ := hs
    have he := hi (hc.segment_subset ha hb hq) hp.1 hq'
    exact ((mem_extremePoints_iff_forall_segment.mp hp).2 a ha b hb (he ▸ hq)).imp
      (congrArg f) (congrArg f)

theorem segment_vertex (a b : D) : a ∈ (segment ℝ a b).extremePoints ℝ := by
  by_cases hn : a = b
  · subst b
    rw [segment_same,extremePoints_singleton]
    exact mem_singleton _
  refine ⟨left_mem_segment _ _ _,?_⟩
  intro x hx y hy h
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  rw [openSegment_eq_image_lineMap] at h
  obtain ⟨u,hu,he⟩ := h
  rw [← (lineMap a b).apply_lineMap] at he
  have hz := lineMap_injective ℝ hn (he.trans (lineMap_apply_zero _ _).symm)
  rw [lineMap_apply_ring] at hz
  have hs' : s = 0 := by
    by_contra h'
    exact (add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hu.2) (hs.1.lt_of_ne (Ne.symm h')))
      (mul_nonneg hu.1.le ht.1)).ne' hz
  rw [hs',lineMap_apply_zero]

theorem segment_vertex_cases (h : a ∈ S) (h' : b ∈ S)
    {x : D} (hx : x ∈ S.extremePoints ℝ) (hp : x ∈ segment ℝ a b) :
    x = a ∨ x = b :=
  ((mem_extremePoints_iff_forall_segment.mp hx).2 a h b h' hp).imp Eq.symm Eq.symm

variable {I : Type*} {valid : I → Prop} {V : I → Set Space} {R : I → I → Prop}
  {F : I → Space → Point} {r i j k : I} {K : Set Space} {p q z : Space} {x y : Point}
  (M : Layout K valid V R r F)
variable {W : Set Space}

theorem SupportPlane.isExtreme {g : Space → ℝ} (h : SupportPlane K W g) : IsExtreme ℝ K W :=
  ⟨fun _ hp => (h.zero.mp hp).1,fun _ hp _ hq _ hz h' => (h.open_edge hp hq h' hz).1⟩

theorem Facet.isExtreme (h : Facet K W) : IsExtreme ℝ K W := by
  obtain ⟨g,hg⟩ := h.support
  exact hg.isExtreme

namespace Layout

include M

theorem end_vertex (he : Ridge K (segment ℝ p q)) : p ∈ K.extremePoints ℝ := by
  obtain ⟨_,hg⟩ := M.ridge_support he
  exact hg.isExtreme.extremePoints_subset_extremePoints (segment_vertex p q)

theorem vertex_frontier (hi : valid i) (hv : p ∈ K.extremePoints ℝ) (hp : p ∈ V i) :
    F i p ∈ frontier (net valid V F) := by
  refine ⟨subset_closure (part hi (mem_image_of_mem _ hp)),fun hx => ?_⟩
  rcases M.interior_iff.mp hx with ⟨j,hj,hz⟩ | ⟨j,k,h,a,b,hn,hs,z,hz,hz'⟩
  · obtain ⟨q,hq,e⟩ := interior_subset hz
    have h := ((M.embedded.exact_contact hj hi hq hp).mp e).1
    subst q
    have he : p ∈ (V j).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset (M.subset hj) ⟨hq,hv⟩
    apply Set.disjoint_left.mp (disjoint_interior_extremePoints _) hz
    rw [← e,placed,(M.panel hj).aff.extreme_image
      ((M.faces.facets hj).convex M.convex) (M.panel hj).rigid.inj]
    exact mem_image_of_mem _ he
  · have hk := (M.tree.endpoints h).2
    have ht : segment ℝ a b ⊆ V k := hs.symm.subset.trans inter_subset_left
    have h₁ := ht (openSegment_subset_segment ℝ _ _ hz)
    have e := ((M.embedded.exact_contact hk hi h₁ hp).mp hz').1
    subst z
    have h₂ := ht.trans (M.subset hk)
    obtain ⟨h₃,h₄⟩ := (mem_extremePoints.mp hv).2 _ (h₂ (left_mem_segment _ _ _))
      _ (h₂ (right_mem_segment _ _ _)) hz
    exact hn (h₃.trans h₄.symm)

theorem vertex_cut (hv : p ∈ K.extremePoints ℝ) : ∃ E ∈ cutSet valid V R, p ∈ E := by
  have hf : p ∈ frontier K :=
    ⟨subset_closure hv.1,fun hi => Set.disjoint_left.mp (disjoint_interior_extremePoints K) hi hv⟩
  rw [← M.boundary] at hf
  obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hf
  apply mem_sUnion.mp
  rw [← M.cuts_boundary]
  exact ⟨_,M.vertex_frontier hi hv hp,M.fold_on hi hp (part hi (mem_image_of_mem _ hp))⟩

end Layout

end Prismatoid.Solid

end

/-! ## PrismatoidSurface -/

/-!
The primal cut graph of a petal unfolding. All solid vertices lie
on the two caps, and a ridge of two lateral facets must join the caps.
This part applies to any embedded petal tree.
-/

noncomputable section

namespace Prismatoid

open Set Real Solid Petals Events Native Polygon

theorem IsPetal.layout {I : Type*} {K B A : Set Space} {valid : I → Prop}
    {V : I → Set Space} {R : I → I → Prop} {r l : I} {F : I → Space → Point}
    (hn : IsPetal K B A valid V R r l F)
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    Layout K valid V R r F :=
  ⟨hk,hc,hi,hn.tree.toTree,hn.faces,hn.boundary,hn.isometries,
    fun _ _ h => ⟨(hn.whole_edges h).1.1,(hn.whole_edges h).2⟩,hn.contact⟩

/-- Data of a petal net, with the two footprints and height available. -/
structure PetalSurface (I : Type*) where
  B : Set Point
  A : Set Point
  h : ℝ
  hb : Footprint B
  ha : Footprint A
  hh : 0 < h
  valid : I → Prop
  V : I → Set Space
  R : I → I → Prop
  r : I
  l : I
  F : I → Space → Point
  net : IsPetal (hull B A h) (layer B 0) (layer A h) valid V R r l F

theorem Footprint.all_directions {A : Set Point} (P : Footprint A) : directions A :=
  fun x _ => ⟨P.leftV x,P.rightV x,P.left_in x,P.right_out x⟩

theorem lift_vertices {A : Set Point} (hc : Convex ℝ A) (z : ℝ) :
    (layer A z).extremePoints ℝ = layer (A.extremePoints ℝ) z :=
  (lift_aff z).extreme_image hc fun _ _ _ _ he => congrArg Prod.fst he

namespace PetalSurface

variable {I : Type*} (P : PetalSurface I) {i j : I} {p q : Space} {E : Set Space}

abbrev K := hull P.B P.A P.h
abbrev C := cutSet P.valid P.V P.R
abbrev L := {i | P.valid i ∧ i ≠ P.r ∧ i ≠ P.l}

def Rib (E : Set Space) := Ridge P.K E ∧ ¬E ⊆ P.V P.r ∧ ¬E ⊆ P.V P.l

theorem layout : Layout P.K P.valid P.V P.R P.r P.F :=
  P.net.layout (hull_compact P.hb.compact P.ha.compact _)
    (hull_convex P.hb.convex P.ha.convex _)
    (hull_inside (Disks.full_inside P.hb.convex P.hb.full)
      (Disks.full_inside P.ha.convex P.ha.full) P.hh)

theorem vr : P.valid P.r := P.net.tree.root_valid
theorem vl : P.valid P.l := P.net.tree.lid_valid

theorem levels (hp : p ∈ P.K.extremePoints ℝ) : p ∈ P.V P.r ∨ p ∈ P.V P.l := by
  obtain ⟨a,ha,b,hb,hs⟩ := mem_hull.mp hp.1
  rcases segment_vertex_cases (in_low ha P.ha.nonempty P.h)
    (in_high P.hb.nonempty hb P.h) hp hs with rfl | rfl
  · rw [P.net.lower]
    exact Or.inl ⟨_,ha,rfl⟩
  · rw [P.net.upper]
    exact Or.inr ⟨_,hb,rfl⟩

theorem disjoint_caps (hp : p ∈ P.V P.r) (hp' : p ∈ P.V P.l) : False := by
  rw [P.net.lower] at hp
  rw [P.net.upper] at hp'
  exact P.hh.ne (((layer_mem.mp hp).2).symm.trans (layer_mem.mp hp').2)

theorem side (hi : i ∈ P.L) :
    ∃ x ∈ Ioc 0 (2*π), P.V i = wall P.B P.A P.h x := by
  rcases facet_cases P.hb.all_directions P.ha.all_directions P.hb.convex P.ha.convex
      (P.net.faces.facets hi.1) with e | e | e
  · exact (P.layout.ne hi.1 P.vr hi.2.1 (e.trans P.net.lower.symm)).elim
  · exact (P.layout.ne hi.1 P.vl hi.2.2 (e.trans P.net.upper.symm)).elim
  · exact e

theorem lateral_pair (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j)
    (hs : EdgeSegment (P.V i ∩ P.V j)) : P.Rib (P.V i ∩ P.V j) := by
  refine ⟨(P.net.faces.facets hi.1).ridge (P.net.faces.facets hj.1) hs,?_,?_⟩
  · intro h
    exact (P.layout.incidence hi.1 hj.1 P.vr hne hs h).elim hi.2.1 hj.2.1
  · intro h
    exact (P.layout.incidence hi.1 hj.1 P.vl hne hs h).elim hi.2.2 hj.2.2

theorem rib_pair (hr : P.Rib E) :
    ∃ i ∈ P.L, ∃ j ∈ P.L, i ≠ j ∧ P.V i ∩ P.V j = E := by
  obtain ⟨i,hi,hs⟩ := P.layout.incident hr.1
  obtain ⟨j,hj,hn,he⟩ := P.layout.mate hi hr.1 hs
  have h (k) (hk : P.valid k) (hs : E ⊆ P.V k) : k ∈ P.L :=
    ⟨hk,fun e => hr.2.1 (e ▸ hs),fun e => hr.2.2 (e ▸ hs)⟩
  exact ⟨i,h i hi hs,j,h j hj (he.symm.subset.trans inter_subset_right),hn,he⟩

theorem rib_ends (hr : P.Rib E) :
    ∃ b ∈ P.V P.r, ∃ a ∈ P.V P.l, E = segment ℝ b a := by
  obtain ⟨p,q,_,he⟩ := hr.1.1
  have hp : p ∈ P.K.extremePoints ℝ := P.layout.end_vertex (he ▸ hr.1)
  have hq : q ∈ P.K.extremePoints ℝ :=
    P.layout.end_vertex ((he.trans (segment_symm ℝ p q)) ▸ hr.1)
  rcases P.levels hp with hp' | hp' <;> rcases P.levels hq with hq' | hq'
  · exact (hr.2.1 (he.subset.trans
      (((P.net.faces.facets P.vr).convex P.layout.convex).segment_subset hp' hq'))).elim
  · exact ⟨p,hp',q,hq',he⟩
  · exact ⟨q,hq',p,hp',he.trans (segment_symm ℝ p q)⟩
  · exact (hr.2.2 (he.subset.trans
      (((P.net.faces.facets P.vl).convex P.layout.convex).segment_subset hp' hq'))).elim

theorem cut_rib (hb : p ∈ P.V P.r) (hp : p ∈ P.K.extremePoints ℝ) :
    ∃ E ∈ P.C, P.Rib E ∧ p ∈ E := by
  obtain ⟨E,hE,hp⟩ := P.layout.vertex_cut hp
  exact ⟨E,hE,⟨P.layout.cut_edge hE,P.layout.base_whole P.net.base_hinges hE,
    fun h => P.disjoint_caps hb (h hp)⟩,hp⟩

end PetalSurface

end Prismatoid

end

/-! ## PrismatoidTwoRibs -/

/-!
Classify the rib shared by two walls. The sign of the sine
between the two supporting directions selects the same end of
both horizontal support faces, including singleton faces. This
gives a two-element bound without assuming a generic normal fan.
-/

noncomputable section

namespace Prismatoid

open Set Real Solid Petals Events Native Polygon Sectors ArcTest

variable {B : Set Point} {x y : ℝ} {p q : Point}

theorem share_side (hx : Supports B x p) (hy : Supports B y p) (hq : Supports B x q) :
    tangent x q * sin (y-x) ≤ tangent x p * sin (y-x) := by
  have h := hy.2 _ hq.1
  have he := (hx.2 _ hq.1).antisymm (hq.2 _ hx.1)
  rwa [proj_rotate y x q,proj_rotate y x p,he,add_le_add_iff_left] at h

theorem share_out (hx : Supports B x p) (hy : Supports B y p) (hs : 0 < sin (y-x)) :
    Outgoing B x p :=
  ⟨hx,fun _ hq => le_of_mul_le_mul_right (share_side hx hy hq) hs⟩

theorem share_in (hx : Supports B x p) (hy : Supports B y p) (hs : sin (y-x) < 0) :
    Incoming B x p := by
  refine ⟨hx,fun q hq => ?_⟩
  have h := share_side hx hy hq
  exact le_of_mul_le_mul_right (by rw [mul_neg,mul_neg,neg_le_neg_iff]; exact h)
    (neg_pos.mpr hs)

theorem share_flat (hx : Supports B x p) (hy : Supports B y p) (hs : sin (y-x) = 0)
    (hq : Supports B x q) : Supports B y q := by
  have he := (hx.2 _ hq.1).antisymm (hq.2 _ hx.1)
  have ht : proj y p = proj y q := by rw [proj_rotate y x p,proj_rotate y x q,he,hs,mul_zero,mul_zero]
  exact ⟨hq.1,fun _ h => (hy.2 _ h).trans_eq ht⟩

namespace Footprint

theorem endpoints_ne (P : Footprint B) (h : Edge B x) : P.leftV x ≠ P.rightV x := by
  intro e
  have ht := P.positive.mpr h
  rw [CapSet.len,e,sub_self] at ht
  exact lt_irrefl _ ht

theorem right_vertex (P : Footprint B) (x : ℝ) : P.rightV x ∈ B.extremePoints ℝ := by
  have he : IsExtreme ℝ B (exposed B x) := by
    refine ⟨fun _ h => h.1,?_⟩
    rintro a ha b hb _ hp ⟨u,v,hu,hv,e,rfl⟩
    have h₁ := hp.2 a ha
    have h₂ := hp.2 b hb
    have h₃ : proj x (u • a+v • b) = proj x a := by
      refine h₁.antisymm' ?_
      have h := mul_le_mul_of_nonneg_left h₂ hv.le
      apply le_of_mul_le_mul_left _ hu
      linarith only [h,proj_linear x u v a b,congrArg (fun t => t*proj x (u • a+v • b)) e]
    exact ⟨ha,fun _ h => (hp.2 _ h).trans_eq h₃⟩
  apply he.extremePoints_subset_extremePoints
  rw [P.exposed_eq,segment_symm]
  exact segment_vertex _ _

theorem right_unique (P : Footprint B) (hx : x ∈ P.edges) (hy : y ∈ P.edges)
    (he : P.rightV x = P.rightV y) : x = y := by
  have h₁ := (P.right_out x).1
  have h₂ := (P.right_out y).1
  rw [← he] at h₂
  rcases lt_trichotomy (sin (y-x)) 0 with hs | hs | hs
  · exact (P.endpoints_ne (P.edge_at hx) (same_incoming (P.left_in x) (share_in h₁ h₂ hs))).elim
  · obtain ⟨a,b⟩ := P.edge_range hx
    obtain ⟨c,d⟩ := P.edge_range hy
    exact normal_unique (edge_normal P.full (P.edge_at hx) (fun _ => share_flat h₁ h₂ hs))
      (by linarith) (by linarith)
  · have h : sin (x-y) < 0 := by rw [← neg_sub y x,sin_neg]; exact neg_lt_zero.mpr hs
    exact (P.endpoints_ne (P.edge_at hy)
      ((same_incoming (P.left_in y) (share_in h₂ h₁ h)).trans he)).elim

end Footprint

namespace PetalSurface

variable {I : Type*} (P : PetalSurface I) {i j : I} {E : Set Space}

def leftRib (x : ℝ) := segment ℝ (Solid.lift 0 (P.hb.leftV x)) (Solid.lift P.h (P.ha.leftV x))
def rightRib (x : ℝ) := segment ℝ (Solid.lift 0 (P.hb.rightV x)) (Solid.lift P.h (P.ha.rightV x))

theorem common_side (hi : i ∈ P.L) (hj : j ∈ P.L) (hn : i ≠ j)
    (hx : P.V i = wall P.B P.A P.h x) (hy : P.V j = wall P.B P.A P.h y)
    (hr : P.Rib (P.V i ∩ P.V j)) :
    P.V i ∩ P.V j = P.leftRib x ∨ P.V i ∩ P.V j = P.rightRib x := by
  obtain ⟨b,hb,a,ha,he⟩ := P.rib_ends hr
  have hb' : b ∈ P.V i ∩ P.V j := he.symm ▸ left_mem_segment ℝ _ _
  have ha' : a ∈ P.V i ∩ P.V j := he.symm ▸ right_mem_segment ℝ _ _
  rw [P.net.lower] at hb
  rw [P.net.upper] at ha
  rw [hx,hy] at hb' ha'
  have h₁ := wall_base P.hh hb'.1 (layer_mem.mp hb).2
  have h₂ := wall_base P.hh hb'.2 (layer_mem.mp hb).2
  have h₃ := wall_top P.hh ha'.1 (layer_mem.mp ha).2
  have h₄ := wall_top P.hh ha'.2 (layer_mem.mp ha).2
  rcases lt_trichotomy (sin (y-x)) 0 with hs | hs | hs
  · have e₁ := same_incoming (P.hb.left_in x) (share_in h₁ h₂ hs)
    have e₂ := same_incoming (P.ha.left_in x) (share_in h₃ h₄ hs)
    left
    rw [he,leftRib,e₁,e₂,show Solid.lift 0 b.1 = b from Prod.ext rfl (layer_mem.mp hb).2.symm,
      show Solid.lift P.h a.1 = a from Prod.ext rfl (layer_mem.mp ha).2.symm]
  · exfalso
    apply P.layout.ne hi.1 hj.1 hn
    apply (P.layout.panel hi.1).maximal (P.layout.panel hj.1)
    rw [hx,hy]
    intro p hp
    obtain ⟨b,a,hb,ha,hp⟩ := mem_wall.mp hp
    exact mem_wall.mpr ⟨b,a,share_flat h₁ h₂ hs hb,share_flat h₃ h₄ hs ha,hp⟩
  · have e₁ := same_outgoing (P.hb.right_out x) (share_out h₁ h₂ hs)
    have e₂ := same_outgoing (P.ha.right_out x) (share_out h₃ h₄ hs)
    right
    rw [he,rightRib,e₁,e₂,show Solid.lift 0 b.1 = b from Prod.ext rfl (layer_mem.mp hb).2.symm,
      show Solid.lift P.h a.1 = a from Prod.ext rfl (layer_mem.mp ha).2.symm]

theorem only_two (hi : i ∈ P.L) :
    ∃ S T : Set Space, ∀ E, P.Rib E → E ⊆ P.V i → E = S ∨ E = T := by
  obtain ⟨x,_,hx⟩ := P.side hi
  refine ⟨P.leftRib x,P.rightRib x,?_⟩
  intro E hr hs
  obtain ⟨j,hj,hn,he⟩ := P.layout.mate hi.1 hr.1 hs
  have hj' : j ∈ P.L := by
    have h := he.symm.subset.trans inter_subset_right
    exact ⟨hj,fun e => hr.2.1 (e ▸ h),fun e => hr.2.2 (e ▸ h)⟩
  obtain ⟨_,_,hy⟩ := P.side hj'
  subst E
  exact P.common_side hi hj' hn hx hy hr

end PetalSurface

end Prismatoid

end

/-! ## PrismatoidRibCount -/

/-!
A prismatoid has at most as many ribs as lateral facets.
An injection in the other direction therefore accounts for every rib.
-/

noncomputable section

namespace Prismatoid.PetalSurface

open Set Real Solid Petals Events Native Polygon

variable {I : Type*} (P : PetalSurface I)

theorem finiteL : P.L.Finite :=
  P.net.tree.finite.subset fun _ h => h.1

def laterals : Finset I := P.finiteL.toFinset

theorem mem_laterals {i : I} : i ∈ P.laterals ↔ i ∈ P.L :=
  Set.Finite.mem_toFinset _

theorem rib_count (s : Finset (Set Space)) (hs : ∀ E ∈ s, P.Rib E) :
    s.card ≤ P.laterals.card := by
  classical
  have h : s.card * 2 ≤ P.laterals.card * 2 := by
    apply Finset.card_mul_le_card_mul (fun E i => E ⊆ P.V i)
    · intro E hE
      obtain ⟨i,hi,j,hj,hn,rfl⟩ := P.rib_pair (hs E hE)
      exact Finset.one_lt_card.mpr ⟨i,(Finset.mem_bipartiteAbove _).mpr
        ⟨P.mem_laterals.mpr hi,inter_subset_left⟩,j,(Finset.mem_bipartiteAbove _).mpr
        ⟨P.mem_laterals.mpr hj,inter_subset_right⟩,hn⟩
    · intro i hi
      obtain ⟨S,T,ht⟩ := P.only_two (P.mem_laterals.mp hi)
      apply le_trans (b := ({S,T} : Finset (Set Space)).card) (Finset.card_le_card ?_)
      · rcases Finset.card_pair_eq_one_or_two (a := S) (b := T) with e | e <;> omega
      intro E hE
      obtain ⟨h₁,h₂⟩ := (Finset.mem_bipartiteBelow _).mp hE
      simpa only [Finset.mem_insert,Finset.mem_singleton] using ht E (hs E h₁) h₂
  omega

theorem all_ribs (Q : I → Set Space) (hq : ∀ i ∈ P.L, P.Rib (Q i))
    (hinj : Set.InjOn Q P.L) {E : Set Space} (he : P.Rib E) :
    ∃ i ∈ P.L, Q i = E := by
  classical
  have hq' : Set.InjOn Q ↑P.laterals :=
    fun _ hi _ hj => hinj (P.mem_laterals.mp hi) (P.mem_laterals.mp hj)
  have hc := P.rib_count (insert E (P.laterals.image Q)) (by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hD
    exact hq i (P.mem_laterals.mp hi))
  by_cases h : E ∈ P.laterals.image Q
  · obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp h
    exact ⟨i,P.mem_laterals.mp hi,hi'⟩
  · rw [Finset.card_insert_of_notMem h,Finset.card_image_of_injOn hq'] at hc
    omega

end Prismatoid.PetalSurface

end

/-! ## PrismatoidAllocation -/

/-!
Give each lateral facet a rib. The children of the root get a
cut at the terminal vertex of their base edge. Every other lateral
facet gets the retained rib joining it to its parent.
-/

noncomputable section

namespace Prismatoid

open Set Real Solid Petals Events Native Polygon

theorem Footprint.edge_of_layer {A : Set Point} (P : Footprint A) {x z : ℝ}
    (he : EdgeSegment (layer (exposed A x) z)) : Edge A x := by
  by_contra hn
  apply edge_not_subsingleton he
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [(P.only hn a).mp ha,(P.only hn b).mp hb]

namespace PetalSurface

variable {I : Type*} (P : PetalSurface I) {i j : I} {E : Set Space} {p q : Space}

theorem no_cycle (hr : P.R i j) : ¬ P.R j i :=
  fun h => lt_asymm ((P.net.tree.wellFounded.apply j).rank_lt_of_rel hr)
    ((P.net.tree.wellFounded.apply i).rank_lt_of_rel h)

theorem no_child (i : I) : ¬ P.R P.l i := by
  intro h
  obtain ⟨j,hj,_⟩ := P.net.tree.short
  have he := P.net.tree.one_hinge.unique (Or.inr h) (Or.inl hj)
  exact P.no_cycle hj (he ▸ h)

theorem rib_inj (hr : P.Rib E) (hp : p ∈ E) (hq : q ∈ E)
    (hz : p.2 = q.2) : p = q := by
  obtain ⟨b,hb,a,ha,rfl⟩ := P.rib_ends hr
  rw [P.net.lower] at hb
  rw [P.net.upper] at ha
  apply height_inj _ hp hq hz
  rw [(layer_mem.mp hb).2,(layer_mem.mp ha).2]
  exact P.hh.ne

theorem base_normal (hi : i ∈ P.L) (hr : P.R P.r i) :
    ∃ x ∈ P.hb.edges, P.V i = wall P.B P.A P.h x := by
  obtain ⟨x,hx,e⟩ := P.side hi
  have h := (P.net.base_hinges hi.1).mp hr
  rw [P.net.lower,e,lower_edge P.hh (P.ha.left_in x).1] at h
  exact ⟨x,P.hb.mem_edges.mpr ⟨hx,P.hb.edge_of_layer h⟩,e⟩

def BaseEnd (i : I) (E : Set Space) :=
    ∃ x ∈ P.hb.edges, P.V i = wall P.B P.A P.h x ∧ Solid.lift 0 (P.hb.rightV x) ∈ E

def Allocation (i : I) (E : Set Space) :=
  P.Rib E ∧ ((E ∈ P.C ∧ P.BaseEnd i E) ∨ ∃ j ∈ P.L, P.R j i ∧ E = P.V i ∩ P.V j)

theorem allocate (i : I) (hi : i ∈ P.L) : ∃ E, P.Allocation i E := by
  by_cases hr : P.R P.r i
  · obtain ⟨x,hx,he⟩ := P.base_normal hi hr
    have hv : Solid.lift 0 (P.hb.rightV x) ∈ (P.V P.r).extremePoints ℝ := by
      rw [P.net.lower,lift_vertices P.hb.convex]
      exact ⟨_,P.hb.right_vertex x,rfl⟩
    obtain ⟨E,hE,hr,hp⟩ := P.cut_rib hv.1
      ((P.net.faces.facets P.vr).isExtreme.extremePoints_subset_extremePoints hv)
    exact ⟨E,hr,Or.inl ⟨hE,x,hx,he,hp⟩⟩
  · obtain ⟨j,hj,_⟩ := P.net.tree.unique_parent hi.1 hi.2.1
    have hj' : j ∈ P.L := ⟨(P.net.tree.endpoints hj).1,fun e => hr (e ▸ hj),
      fun e => P.no_child i (e ▸ hj)⟩
    exact ⟨_,P.lateral_pair hi hj' (P.layout.tree.distinct hj) (P.net.whole_edges hj).1.1,
      Or.inr ⟨_,hj',hj,rfl⟩⟩

theorem base_end_unique {D : Set Space} (hi : i ∈ P.L) (hj : j ∈ P.L)
    (hE : P.Rib E) (hD : P.Rib D) (h₁ : P.BaseEnd i E) (h₂ : P.BaseEnd j D)
    (hp : p ∈ E) (hp' : p ∈ D) (hz : p.2 = 0) : i = j := by
  obtain ⟨x,hx,he,hm⟩ := h₁
  obtain ⟨y,hy,hf,hn⟩ := h₂
  have h := (P.rib_inj hE hp hm hz).symm.trans (P.rib_inj hD hp' hn hz)
  have e := P.hb.right_unique hx hy (congrArg Prod.fst h)
  by_contra hne
  exact P.layout.ne hi.1 hj.1 hne (by rw [he,hf,e])

theorem one_recipient (hi : i ∈ P.L) (hj : j ∈ P.L) (hE : P.Allocation i E)
    (hD : P.Allocation j E) : i = j := by
  rcases hE with ⟨h₁,⟨h₂,h₃⟩ | ⟨k,hk,hr,rfl⟩⟩
  · rcases hD.2 with ⟨_,h₄⟩ | ⟨k,_,hr,rfl⟩
    · obtain ⟨x,hx,he,hp⟩ := h₃
      exact P.base_end_unique hi hj h₁ hD.1 ⟨x,hx,he,hp⟩ h₄ hp hp rfl
    · exact (P.layout.retained hr h₂).elim
  · rcases hD.2 with ⟨h₂,_⟩ | ⟨l,hl,hs,he⟩
    · exact (P.layout.retained hr h₂).elim
    · rcases P.layout.unique_pair hi.1 hk.1 (P.layout.tree.distinct hr) h₁.1.1
        hj.1 hl.1 (P.layout.tree.distinct hs) he with h | ⟨rfl,rfl⟩
      · exact h.1
      · exact (P.no_cycle hr hs).elim

end PetalSurface

end Prismatoid

end

/-! ## PrismatoidLeaves -/

/-!
Every vertex of the prescribed base is a leaf of the primal cut
graph. We identify its unique cut physically, as a whole segment
ending at an extreme point of the other cap.
-/

noncomputable section

namespace Prismatoid.PetalSurface

open Set Real Solid Petals Events Native Polygon

variable {I : Type*} (P : PetalSurface I) {i : I} {E : Set Space} {p q : Space}

theorem cap_vertex (hi : P.valid i) (hp : p ∈ P.V i) (hv : p ∈ P.K.extremePoints ℝ) :
    p ∈ (P.V i).extremePoints ℝ :=
  inter_extremePoints_subset_extremePoints_of_subset (P.layout.subset hi) ⟨hp,hv⟩

theorem vertices_eq :
    P.K.extremePoints ℝ = (P.V P.r).extremePoints ℝ ∪ (P.V P.l).extremePoints ℝ := by
  ext p
  exact ⟨fun h => (P.levels h).imp (fun hp => P.cap_vertex P.vr hp h)
    (fun hp => P.cap_vertex P.vl hp h),fun h => h.elim
      (fun hx => (P.net.faces.facets P.vr).isExtreme.extremePoints_subset_extremePoints hx)
      (fun hx => (P.net.faces.facets P.vl).isExtreme.extremePoints_subset_extremePoints hx)⟩

theorem is_rib (hc : E ∈ P.C) (hp : p ∈ P.V P.r) (he : p ∈ E) : P.Rib E :=
  ⟨P.layout.cut_edge hc,P.layout.base_whole P.net.base_hinges hc,
    fun h => P.disjoint_caps hp (h he)⟩

theorem allocated_cut (h : P.Allocation i E) (hc : E ∈ P.C) : P.BaseEnd i E := by
  rcases h.2 with h | ⟨_,_,hr,rfl⟩
  · exact h.2
  exact (P.layout.retained hr hc).elim

theorem leaf_unique {D : Set Space} (hp : p ∈ P.V P.r)
    (hc : E ∈ P.C) (he : p ∈ E) (hd : D ∈ P.C) (hd' : p ∈ D) : E = D := by
  classical
  choose! Q hQ using P.allocate
  have hinj : Set.InjOn Q P.L := by
    intro i hi j hj h
    exact P.one_recipient hi hj (hQ i hi) (h.symm ▸ hQ j hj)
  have hall := fun {E} (h : P.Rib E) =>
    P.all_ribs Q (fun i hi => (hQ i hi).1) hinj h
  obtain ⟨i,hi,rfl⟩ := hall (P.is_rib hc hp he)
  obtain ⟨j,hj,rfl⟩ := hall (P.is_rib hd hp hd')
  rw [P.net.lower] at hp
  exact congrArg Q (P.base_end_unique hi hj (hQ i hi).1 (hQ j hj).1
    (P.allocated_cut (hQ i hi) hc) (P.allocated_cut (hQ j hj) hd)
    he hd' (layer_mem.mp hp).2)

theorem rib_vertices (hr : P.Rib E) :
    ∃ b ∈ (P.V P.r).extremePoints ℝ, ∃ a ∈ (P.V P.l).extremePoints ℝ,
      E = segment ℝ b a := by
  obtain ⟨b,hb,a,ha,rfl⟩ := P.rib_ends hr
  have ht := hr.1
  rw [segment_symm] at ht
  exact ⟨b,P.cap_vertex P.vr hb (P.layout.end_vertex hr.1),
    a,P.cap_vertex P.vl ha (P.layout.end_vertex ht),rfl⟩

theorem leaf (p : Space) (hp : p ∈ (P.V P.r).extremePoints ℝ) :
    ∃ a ∈ (P.V P.l).extremePoints ℝ, segment ℝ p a ∈ P.C := by
  obtain ⟨E,hc,hr,he⟩ := P.cut_rib hp.1
    ((P.net.faces.facets P.vr).isExtreme.extremePoints_subset_extremePoints hp)
  obtain ⟨b,hb,a,ha,rfl⟩ := P.rib_vertices hr
  have e := P.rib_inj hr he (left_mem_segment ℝ b a)
    (show p.2 = b.2 from (layer_mem.mp (P.net.lower ▸ hp.1)).2.trans
      (layer_mem.mp (P.net.lower ▸ hb.1)).2.symm)
  exact ⟨a,ha,e.symm ▸ hc⟩

theorem cut_decomposition :
    ∃ f : Space → Space, (∀ b ∈ (P.V P.r).extremePoints ℝ, f b ∈ (P.V P.l).extremePoints ℝ) ∧
      P.C = {E ∈ P.C | E ⊆ P.V P.l} ∪
        (fun b => segment ℝ b (f b)) '' (P.V P.r).extremePoints ℝ := by
  classical
  choose! f hf using P.leaf
  refine ⟨f,fun b hb => (hf b hb).1,Set.Subset.antisymm ?_ ?_⟩
  · intro E he
    by_cases h : E ⊆ P.V P.l
    · exact Or.inl ⟨he,h⟩
    have hr : P.Rib E := ⟨P.layout.cut_edge he,P.layout.base_whole P.net.base_hinges he,h⟩
    obtain ⟨b,hb,a,_,rfl⟩ := P.rib_vertices hr
    exact Or.inr ⟨b,hb,P.leaf_unique hb.1 (hf b hb).2 (left_mem_segment _ _ _)
      he (left_mem_segment _ _ _)⟩
  · rintro _ (h | ⟨b,hb,rfl⟩)
    · exact h.1
    · exact (hf b hb).2

end Prismatoid.PetalSurface

end

/-! ## PrismatoidRim -/

/-!
The horizontal edges of the solid in the upper plane are
exactly the exposed edges of the lid. Exactly one is omitted
from the set of cuts, and it has a unique normal.
-/

noncomputable section

namespace Prismatoid.PetalSurface

open Set Real Solid Petals Events Native Polygon ArcTest Sectors

variable {I : Type*} (P : PetalSurface I) {E : Set Space} {x y : ℝ}

def rim (x : ℝ) := layer (exposed P.A x) P.h

theorem rim_pair (x : ℝ) :
    P.rim x = P.V P.l ∩ wall P.B P.A P.h x := by
  rw [P.net.upper,higher_edge P.hh (P.hb.left_in x).1]
  rfl

theorem rim_subset (x : ℝ) : P.rim x ⊆ P.V P.l := by
  rw [P.rim_pair x]
  exact inter_subset_left

theorem rim_edge (hx : x ∈ P.ha.edges) : Ridge P.K (P.rim x) := by
  have h := P.ha.edge_at hx
  have he : EdgeSegment (P.rim x) := exposed_edge P.ha.convex h _
  have hb := (P.hb.left_in x).1
  rw [P.rim_pair x] at he ⊢
  exact (P.net.faces.facets P.vl).ridge (wall_facet P.hh P.hb.full hb
    (P.ha.left_in x).1 (thick_wall_high P.hh h hb)) he

theorem rim_normal (hr : Ridge P.K E) (he : E ⊆ P.V P.l) :
    ∃ x ∈ P.ha.edges, P.rim x = E := by
  obtain ⟨j,hj,hn,heq⟩ := P.layout.mate P.vl hr he
  have hne : j ≠ P.r := by
    rintro rfl
    obtain ⟨p,q,_,h⟩ := hr.1
    have hp : p ∈ P.V P.l ∩ P.V P.r := by rw [heq,h]; exact left_mem_segment _ _ _
    exact P.disjoint_caps hp.2 hp.1
  obtain ⟨x,hx,hw⟩ := P.side (show j ∈ P.L from ⟨hj,hne,hn.symm⟩)
  have he' : P.rim x = E := by rw [P.rim_pair,← hw,heq]
  exact ⟨x,P.ha.mem_edges.mpr ⟨hx,P.ha.edge_of_layer (show EdgeSegment (P.rim x)
    from he'.symm ▸ hr.1)⟩,he'⟩

theorem rim_inj (hx : x ∈ P.ha.edges) (hy : y ∈ P.ha.edges)
    (he : P.rim x = P.rim y) : x = y := by
  obtain ⟨a,b⟩ := P.ha.edge_range hx
  obtain ⟨c,d⟩ := P.ha.edge_range hy
  refine normal_unique (edge_normal P.ha.full (P.ha.edge_at hx) ?_) (by linarith) (by linarith)
  intro p hp
  have hh : Solid.lift P.h p ∈ P.rim y := he ▸ show Solid.lift P.h p ∈ P.rim x from ⟨p,hp,rfl⟩
  exact (layer_mem.mp hh).1

theorem omitted :
    ∃ u ∈ P.ha.edges, ∀ E, E ∈ P.C ∧ E ⊆ P.V P.l ↔
      ∃ x ∈ P.ha.edges, x ≠ u ∧ P.rim x = E := by
  obtain ⟨D,⟨hd,hs,hn⟩,hu⟩ := P.layout.lid_one P.net.tree
  obtain ⟨u,he,rfl⟩ := P.rim_normal hd hs
  refine ⟨u,he,fun E => ⟨?_,?_⟩⟩
  · rintro ⟨hc,ht⟩
    obtain ⟨x,hx,rfl⟩ := P.rim_normal (P.layout.cut_edge hc) ht
    exact ⟨x,hx,fun e => hn (e ▸ hc),rfl⟩
  · rintro ⟨x,hx,hne,rfl⟩
    refine ⟨?_,P.rim_subset x⟩
    by_contra h
    exact hne (P.rim_inj hx he (hu _ ⟨P.rim_edge hx,P.rim_subset x,h⟩))

end Prismatoid.PetalSurface

end

/-! ## PrismatoidVertexList -/

/-!
Cyclically consecutive edges have matching endpoints. The initial
endpoints enumerate exactly the extreme points of the footprint.
-/

noncomputable section

namespace Prismatoid.Footprint

open Set Real Solid Petals Events Native Polygon Circular Directions

variable {A : Set Point} (P : Footprint A) {x y : ℝ}

theorem circular_end (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π)) (hn : x ≠ y)
    (hc : clear P.edges x y) : P.rightV x = P.leftV y := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact P.adjacent hx.1.le h hy.2 fun z hz hzy =>
      le_of_not_gt fun hxz => hc z hz (Or.inl ⟨hxz,hzy⟩)
  have h₁ : P.rightV x = P.rightV (2*π) := by
    rcases hx.2.eq_or_lt with e | h'
    · rw [e]
    have hh : ∀ z ∈ P.edges, z ≤ x :=
      fun z hz => le_of_not_gt fun hzx => hc z hz (Or.inr (Or.inr ⟨h,hzx⟩))
    have he : ¬Edge A (2*π) :=
      fun he => h'.not_ge (hh _ (P.mem_edges.mpr ⟨⟨two_pi_pos,le_rfl⟩,he⟩))
    rw [P.adjacent hx.1.le h' le_rfl (fun z hz _ => hh z hz),
      (P.only he _).mp (P.right_out _).1]
  rw [h₁,P.seam]
  exact P.adjacent le_rfl hy.1 hy.2 fun z hz hzy =>
    (hc z hz (Or.inr (Or.inl ⟨hzy,h⟩))).elim

theorem vertex_after (hx : x ∈ Ioc 0 (2*π)) :
    ∃ y ∈ P.edges, P.leftV y = P.leftV x := by
  by_cases he : Edge A x
  · exact ⟨x,P.mem_edges.mpr ⟨hx,he⟩,rfl⟩
  obtain ⟨y,hy,hm⟩ := P.edges.exists_min_image (wrap x) P.edges_nonempty
  have hn : x ≠ y := fun e => he (e.symm ▸ P.edge_at hy)
  have hc : clear P.edges x y := by
    intro z hz hm'
    have h := wrap_middle (a := x) hx (P.edge_range hz) (P.edge_range hy) hm'
    rw [wrap_root] at h
    have h₁ := (wrap_range (Ioc_subset_Icc_self hx) (P.edge_range hz)).2
    rcases h with h | h | h
    · exact h₁.not_gt h.1
    · exact (hm z hz).not_gt h.1
    · exact h₁.not_gt h.2
  exact ⟨y,hy,(P.circular_end hx (P.edge_range hy) hn hc).symm.trans
    ((P.only he _).mp (P.right_out x).1)⟩

theorem vertices_subset : A.extremePoints ℝ ⊆ P.leftV '' (P.edges : Set ℝ) := by
  let S := P.leftV '' (P.edges : Set ℝ)
  have hS : S.Finite := P.edges.finite_toSet.image _
  have he : A = convexHull ℝ S := by
    apply equal_supports P.convex P.compact.isClosed (convex_convexHull _ _)
      (hS.isCompact_convexHull _).isClosed
    intro x hx
    have hs := (P.left_in x).1
    refine ⟨_,hs,subset_convexHull ℝ S (P.vertex_after hx),fun _ h => hull_le h ?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact hs.2 _ (P.left_in y).1.1
  intro a ha
  rw [he] at ha
  exact extremePoints_convexHull_subset ha

theorem vertex_bijection :
    P.leftV '' (P.edges : Set ℝ) = A.extremePoints ℝ ∧
    Set.InjOn P.leftV (P.edges : Set ℝ) := by
  classical
  have h : P.rightV '' (P.edges : Set ℝ) ⊆ A.extremePoints ℝ := by
    rintro _ ⟨x,_,rfl⟩
    exact P.right_vertex x
  have hi : Set.InjOn P.rightV (P.edges : Set ℝ) :=
    fun _ hx _ hy => P.right_unique hx hy
  have hs : P.edges.image P.rightV ⊆ P.edges.image P.leftV := by
    rw [← Finset.coe_subset,Finset.coe_image,Finset.coe_image]
    exact h.trans P.vertices_subset
  have hq := Finset.card_image_of_injOn hi
  have he := Finset.eq_of_subset_of_card_le hs (Finset.card_image_le.trans_eq hq.symm)
  refine ⟨Set.Subset.antisymm ?_ P.vertices_subset,Finset.card_image_iff.mp (he.symm ▸ ?_)⟩
  · rw [← Finset.coe_image,← he,Finset.coe_image]
    exact h
  · exact hq

end Prismatoid.Footprint

end

/-! ## PrismatoidOrder -/

/-!
Cutting the polygon boundary at one chosen edge gives a simple path
through every vertex. Use the outgoing normal of the chosen edge as
the seam, so that this edge comes last.
-/

noncomputable section

namespace Prismatoid.Footprint

open Set Real Solid Petals Events Native Polygon Circular

variable {A : Set Point} (P : Footprint A) {u : ℝ}

theorem normal_order (hu : u ∈ P.edges) :
    ∃ n : ℕ, ∃ f : Fin (n+1) → ℝ,
      Function.Injective f ∧ range f = (P.edges : Set ℝ) ∧ f (Fin.last n) = u ∧
      ∀ i : Fin n, P.rightV (f i.castSucc) = P.leftV (f i.succ) := by
  classical
  let T := P.edges.image (wrap u)
  have hu' := Ioc_subset_Icc_self (P.edge_range hu)
  have ht : wrap u u ∈ T := Finset.mem_image_of_mem _ hu
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_pos.mpr (show T.Nonempty from ⟨_,ht⟩)).ne'
  let g : Fin (n+1) ≃o T := T.orderIsoOfFin hn
  have h (i) := Finset.mem_image.mp (show (g i).val ∈ P.edges.image (wrap u) from (g i).property)
  choose f hf hw using h
  have hinj : Function.Injective f := by
    intro i j e
    apply g.injective
    exact Subtype.ext ((hw i).symm.trans ((congrArg (wrap u) e).trans (hw j)))
  have hall : range f = (P.edges : Set ℝ) := by
    ext x
    refine ⟨?_,fun hx => ?_⟩
    · rintro ⟨i,rfl⟩
      exact hf i
    obtain ⟨i,hi⟩ := g.surjective ⟨wrap u x,Finset.mem_image_of_mem _ hx⟩
    exact ⟨i,wrap_inj hu' (P.edge_range (hf i)) (P.edge_range hx)
      ((hw i).trans (congrArg Subtype.val hi))⟩
  refine ⟨n,f,hinj,hall,?_,?_⟩
  · obtain ⟨k,hk⟩ := show u ∈ range f by rw [hall]; exact hu
    have e : Fin.last n ≤ k := by
      apply g.le_iff_le.mp
      change (g (Fin.last n)).val ≤ (g k).val
      rw [← hw,← hw,hk,wrap_root]
      exact (wrap_range hu' (P.edge_range (hf _))).2
    rw [e.antisymm (Fin.le_last _),hk]
  · intro i
    have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ_iff.mpr le_rfl
    have h₁ := P.edge_range (hf i.castSucc)
    have h₂ := P.edge_range (hf i.succ)
    apply P.circular_end h₁ h₂ (mt (@hinj _ _) hi.ne)
    apply (wrap_clear hu' (fun _ => P.edge_range) h₁ h₂).mp
    rw [hw,hw]
    intro z hz hmid
    have ho : (g i.castSucc).val < (g i.succ).val := g.strictMono hi
    have hz' : (g i.castSucc).val < z ∧ z < (g i.succ).val := by
      rcases hmid with h | h | h
      · exact h
      · exact (ho.not_gt h.2).elim
      · exact (ho.not_gt h.1).elim
    obtain ⟨k,hk⟩ := g.surjective ⟨z,hz⟩
    have h₃ : i.castSucc < k := g.lt_iff_lt.mp (by rw [hk]; exact hz'.1)
    have h₄ : k < i.succ := g.lt_iff_lt.mp (by rw [hk]; exact hz'.2)
    exact (Fin.succ_le_or_le_castSucc k i).elim h₄.not_ge h₃.not_ge

end Prismatoid.Footprint

end

/-! ## PrismatoidSpine -/

/-!
The cut edges of the lid form a spanning simple path.
-/

noncomputable section

namespace Prismatoid.PetalSurface

open Set Real Solid Petals Events Native Polygon

variable {I : Type*} (P : PetalSurface I)

theorem spine :
    ∃ n : ℕ, ∃ path : Fin (n+1) → Space, Function.Injective path ∧
      range path = (P.V P.l).extremePoints ℝ ∧
      {E ∈ P.C | E ⊆ P.V P.l} =
        range (fun i : Fin n => segment ℝ (path i.castSucc) (path i.succ)) := by
  obtain ⟨u,hu,ho⟩ := P.omitted
  obtain ⟨n,f,hf,hr,hl,hs⟩ := P.ha.normal_order hu
  have hm : ∀ i, f i ∈ P.ha.edges := fun i => show f i ∈ (P.ha.edges : Set ℝ) by
    rw [← hr]
    exact mem_range_self i
  let path := fun i => Solid.lift P.h (P.ha.leftV (f i))
  have hseg (i : Fin n) :
      P.rim (f i.castSucc) = segment ℝ (path i.castSucc) (path i.succ) := by
    rw [rim,P.ha.exposed_eq,layer,(lift_aff _).segment,hs i]
  refine ⟨n,path,?_,?_,?_⟩
  · intro i j h
    exact hf (P.ha.vertex_bijection.2 (hm i) (hm j) (congrArg Prod.fst h))
  · rw [P.net.upper,lift_vertices P.ha.convex,layer,← P.ha.vertex_bijection.1,
      ← hr,← range_comp,← range_comp]
    rfl
  · ext E
    change (E ∈ P.C ∧ E ⊆ P.V P.l) ↔ _
    rw [ho]
    constructor
    · rintro ⟨x,hx,hne,rfl⟩
      obtain ⟨k,rfl⟩ := show x ∈ range f by rw [hr]; exact hx
      obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last (show k ≠ Fin.last n from
        fun e => hne ((congrArg f e).trans hl))
      exact ⟨i,(hseg i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,hm i.castSucc,fun e => i.castSucc_ne_last (hf (e.trans hl.symm)),hseg i⟩

end Prismatoid.PetalSurface

end

/-! ## PrismatoidCaterpillar -/

/-!
Transfer the description of the primal cuts directly to
Euclidean three-space.
-/

noncomputable section

namespace Prismatoid.PetalSurface

open Set Real Solid Petals Events Native Polygon Euclid

variable {I : Type*} (P : PetalSurface I)

theorem caterpillar :
    Spec.Caterpillar (xyz '' P.K) (xyz '' P.V P.r) (xyz '' P.V P.l)
      ((fun E => xyz '' E) '' P.C) := by
  have hb := xyz_aff.extreme_image ((P.net.faces.facets P.vr).convex P.layout.convex)
    xyz.injective.injOn
  have ha := xyz_aff.extreme_image ((P.net.faces.facets P.vl).convex P.layout.convex)
    xyz.injective.injOn
  constructor
  · apply Set.disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ h
    exact P.disjoint_caps hp ((mem_xyz _ _).mp h)
  · rw [hb,ha,xyz_aff.extreme_image P.layout.convex xyz.injective.injOn,
      P.vertices_eq,image_union]
  · obtain ⟨n,path,hp,hr,hs⟩ := P.spine
    obtain ⟨f,hf,hc⟩ := P.cut_decomposition
    rw [hb,ha]
    refine ⟨n,xyz ∘ path,xyz.injective.comp hp,by rw [range_comp,hr],
      xyz ∘ f ∘ xyz.symm,?_,?_⟩
    · rintro _ ⟨p,he,rfl⟩
      simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
      exact mem_image_of_mem _ (hf p he)
    · rw [hc,hs,image_union,← range_comp,image_image,image_image]
      simp only [Function.comp_def,xyz_segment,Homeomorph.symm_apply_apply]

end Prismatoid.PetalSurface

end

/-! ## PrismatoidAbstract -/

/-!
The prismatoid theorem in the independent Euclidean formulation
from PrismatoidSpec. The set C consists of actual edges at height 1,
specified as closed subsets of Euclidean three-space.
-/

noncomputable section

namespace Prismatoid

open Set Solid Euclid

theorem points_of_euclidean (b : Finset Spec.Plane)
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty) :
    ∃ s : Finset Point, xy '' (s : Set Point) = (b : Set Spec.Plane) ∧
      (interior (convexHull ℝ (s : Set Point))).Nonempty := by
  have hf : (xy.symm '' (b : Set Spec.Plane)).Finite := (Finset.finite_toSet b).image _
  have he : xy '' (hf.toFinset : Set Point) = (b : Set Spec.Plane) := by
    rw [hf.coe_toFinset,image_image]
    simp
  refine ⟨hf.toFinset,he,?_⟩
  rw [← he,← xy_aff.convex_hull,← xy.image_interior] at hb
  exact image_nonempty.mp hb

/-- The same cut tree, a spanning caterpillar of physical edges,
gives a prescribed-base petal net at every positive height. -/
theorem caterpillar_unfolding (b a : Finset Spec.Plane)
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty) :
    Spec.UniformCaterpillar b a := by
  obtain ⟨s,hs,hs'⟩ := points_of_euclidean b hb
  obtain ⟨t,ht,ht'⟩ := points_of_euclidean a ha
  have hB := Footprint.of_interior s hs'
  have hA := Footprint.of_interior t ht'
  obtain ⟨valid,V,R,tree,hnet⟩ := edge_unfolding s t hs' ht'
  have hc : (cuts valid V R).Finite :=
    (tree.finite.prod tree.finite).subset (fun _ h => ⟨h.1.1,h.1.2.1⟩)
  have hC : (cutSet valid V R).Finite := hc.image _
  refine ⟨(fun E => xyz '' E) '' cutSet valid V R,hC.image _,fun h hh => ?_⟩
  obtain ⟨F,hn⟩ := hnet h hh
  have he := hull_points (convexHull_nonempty_iff.mp hB.nonempty)
    (convexHull_nonempty_iff.mp hA.nonempty) h
  rw [← he] at hn
  let P : PetalSurface FaceId := ⟨_,_,_,hB,hA,hh,_,_,_,_,_,_,hn⟩
  have e := And.intro P.caterpillar (P.layout.to_spec tree hn.base_hinges)
  dsimp only [P,PetalSurface.K,PetalSurface.C] at e
  rw [hn.lower,hn.upper,xyz_cuts hh,xyz_layer,xyz_layer,xy_aff.convex_hull,xy_aff.convex_hull,
    hs,ht] at e
  have hk : xyz '' hull (convexHull ℝ (s : Set Point)) (convexHull ℝ (t : Set Point)) h =
      Spec.prism b a h := by
    rw [he,xyz_aff.convex_hull,image_union,xyz_layer,xyz_layer,hs,ht]
    rfl
  rw [← hk]
  exact ⟨e.1,_,_,e.2⟩

/-- Every convex prismatoid has an edge unfolding. The lower cap is
prescribed, the other one retains exactly one hinge, and the same
physical cuts suffice simultaneously at every positive height. -/
theorem all_prismatoids (b a : Finset Spec.Plane)
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty) :
    Spec.UniformPetal b a :=
  (caterpillar_unfolding b a hb ha).petal

/-- The usual net conclusion for a specified height. -/
theorem prismatoid_net (b a : Finset Spec.Plane)
    (hb : (interior (convexHull ℝ (b : Set Spec.Plane))).Nonempty)
    (ha : (interior (convexHull ℝ (a : Set Spec.Plane))).Nonempty) (h : ℝ) (hh : 0 < h) :
    ∃ U : Set Spec.Plane, ∃ fold : U → Spec.Space,
      Spec.IsNetOf (frontier (Spec.prism b a h)) U fold :=
  (all_prismatoids b a hb ha).net hh

end Prismatoid

end

/-! ## PrismatoidParallel -/

/-!
Edge unfolding in arbitrary parallel planes, with the actual two-dimensional
supporting sections as the vertices of the dual tree.
-/

noncomputable section

namespace Prismatoid

open Set Solid Euclid

/-- A prismatoid in any spatial orientation has an edge unfolding.
All hinges on the first polygon are retained, the second has just one,
and the very same planar layout is a disk folding onto the boundary.
Contacts are exactly the required hinge identifications.
Applying this to hp.swap prescribes the opposite base. -/
theorem parallel_planes {K B A : Set Spec.Space} (hp : Spec.IsPrismatoid K B A) :
    ∃ D : Spec.EdgeUnfolding K, D.PetalChoice B A ∧ D.Folds ∧ D.NoExtraContacts := by
  obtain ⟨g,b,a,h,hb,ha,hh,rfl,rfl,rfl⟩ := Geometry.frame hp
  obtain ⟨s,hs,hs'⟩ := points_of_euclidean b hb
  obtain ⟨t,ht,ht'⟩ := points_of_euclidean a ha
  have hB := Footprint.of_interior s hs'
  have hA := Footprint.of_interior t ht'
  obtain ⟨valid,V,R,tree,hnet⟩ := edge_unfolding s t hs' ht'
  obtain ⟨F,hn⟩ := hnet h hh
  have he := hull_points (convexHull_nonempty_iff.mp hB.nonempty)
    (convexHull_nonempty_iff.mp hA.nonempty) h
  rw [← he] at hn
  let P : PetalSurface FaceId := ⟨_,_,_,hB,hA,hh,_,_,_,_,_,_,hn⟩
  have e : ∃ D : Spec.EdgeUnfolding (Layout.restore g '' P.K),
      D.PetalChoice (Layout.restore g '' (P.V P.r)) (Layout.restore g '' (P.V P.l)) ∧ D.Folds ∧ D.NoExtraContacts :=
    ⟨P.layout.graphNet g,P.layout.choice g tree hn.base_hinges,P.layout.folds g,P.layout.exact_contacts g⟩
  dsimp only [P,PetalSurface.K] at e
  rw [hn.lower,hn.upper,Layout.restore_image,Layout.restore_image,Layout.restore_image,
    xyz_layer,xyz_layer,xy_aff.convex_hull,xy_aff.convex_hull,hs,ht] at e
  have hk : xyz '' hull (convexHull ℝ (s : Set Point)) (convexHull ℝ (t : Set Point)) h =
      Spec.prism b a h := by
    rw [he,xyz_aff.convex_hull,image_union,xyz_layer,xyz_layer,hs,ht]
    rfl
  rw [hk] at e
  exact e

end Prismatoid

end

/-! ## PrismatoidSpatialLayers -/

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

end

/-! ## PrismatoidTwoPlanes -/

/-!
The vertex formulation includes full-dimensional hulls of two segments.
Convert that last case to a pyramid over a triangle.
-/

noncomputable section

namespace Prismatoid

open Set

namespace Geometry

variable {K B A : Set Spec.Space} {p q r s : Spec.Space}

theorem common_plane (p q r : Spec.Space) :
    ∃ (v : Spec.Space) (c : ℝ), v ≠ 0 ∧ ∀ x ∈ ({p,q,r} : Set Spec.Space), inner ℝ v x = c := by
  let S : Set Spec.Space := {q-p,r-p}
  have hs : S.Finite := (Set.finite_singleton _).insert _
  have ht : Submodule.span ℝ S < ⊤ := by
    apply span_lt_top_of_ncard_lt_finrank hs
    rw [finrank_euclideanSpace_fin]
    exact (ncard_insert_le _ _).trans_lt (by rw [ncard_singleton]; decide)
  have hn : (Submodule.span ℝ S)ᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp ht.ne
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have eq (x : Spec.Space) (hx : x-p ∈ S) : inner ℝ v x = inner ℝ v p := by
    have he := (Submodule.mem_orthogonal' _ _).mp hv _ (Submodule.subset_span hx)
    rwa [inner_sub_right,sub_eq_zero] at he
  refine ⟨v,inner ℝ v p,hn,?_⟩
  intro x hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · rfl
  · exact eq _ (by simp [S])
  · exact eq _ (by simp [S])

theorem three_flat (hi : (interior K).Nonempty)
    (he : K = convexHull ℝ (segment ℝ p q ∪ {r})) : False := by
  obtain ⟨v,c,hn,hc⟩ := common_plane p q r
  rw [he,← convexHull_pair,convexHull_convexHull_union_left,
    show ({p,q} : Set Spec.Space) ∪ {r} = {p,q,r} by ext; simp; tauto] at hi
  exact one_level_impossible hi hn (keep_level hc)

theorem single_apex (hp : Layers K B {s}) : HasNet K := by
  rcases hp.unfold_or_segment with h | ⟨p,q,he⟩
  · exact h
  exact (three_flat (p := p) (q := q) (r := s) hp.inside (by rw [hp.body,he])).elim

/-- A solid which is a join of two segments is a pyramid over three
of their endpoints. Interior rules out coincidence or coplanarity. -/
theorem two_segments (hp : Layers K (segment ℝ p q) (segment ℝ r s)) : HasNet K := by
  have he : K = convexHull ℝ (({p,q,r} : Set Spec.Space) ∪ {s}) := by
    rw [hp.body,← convexHull_pair,← convexHull_pair,
      convexHull_convexHull_union_left,convexHull_convexHull_union_right]
    congr 1
    ext; simp; tauto
  obtain ⟨v,c,hn,hc⟩ := common_plane p q r
  have hne : c ≠ inner ℝ v s := by
    intro e
    have hi := hp.inside
    rw [he] at hi
    apply one_level_impossible hi hn (c := c)
    apply keep_level
    rintro x (hx | hx)
    · exact hc _ hx
    · exact (mem_singleton_iff.mp hx).symm ▸ e.symm
  apply single_apex (B := convexHull ℝ ({p,q,r} : Set Spec.Space)) (s := s)
  refine ⟨hp.inside,by rw [convexHull_convexHull_union_left,← he],
    ⟨_,((finite_singleton _).insert _).insert _,rfl⟩,
    ⟨{s},finite_singleton _,(convexHull_singleton _).symm⟩,v,c,inner ℝ v s,hn,hne,
    keep_level hc,?_⟩
  intro x hx
  rw [mem_singleton_iff.mp hx]

end Geometry

/-- Every full-dimensional convex polytope whose vertices lie on two
parallel planes has an edge unfolding. This includes the cases in which
one or both of the two sections are points or segments. -/
theorem two_planes {K : Set Spec.Space} (hp : Spec.OnTwoPlanes K) :
    ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts := by
  obtain ⟨B,A,h⟩ := Geometry.levels_of_vertices hp
  rcases h.unfold_or_segment with e | ⟨p,q,rfl⟩
  · exact e
  rcases h.swap.unfold_or_segment with e | ⟨r,s,rfl⟩
  · exact e
  exact Geometry.two_segments h

end Prismatoid

end

/-! ## PrismatoidBloomPyramid -/

/-!
The native-face sweep gives a complete continuous edge unfolding
of pyramids. We identify the actual supporting faces with the
native sides and use the checked disk construction for the endpoint.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Euclid Petals Sectors ArcTest Coordinates Events

theorem apex_is_thin (a : Point) : ¬Full ({a} : Set Point) := by
  intro h
  obtain ⟨p,hp,q,hq,hne⟩ := h 0
  rw [mem_singleton_iff.mp hp,mem_singleton_iff.mp hq] at hne
  exact (lt_irrefl _ hne)

theorem no_upper_edges (c : Chart) {a : Point} (ha : c.A = {a}) :
    c.s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he : exposed c.A x =
      segment ℝ (Polygon.before c.s c.ℓ x) (Assembly.afterVertex c.s c.ℓ x) :=
    Set.ext fun _ => c.cap.face (Reversal.full c.cap hx)
  have hx₁ : Polygon.before c.s c.ℓ x ∈ exposed c.A x := by
    rw [he]; exact left_mem_segment _ _ _
  have hx₂ : Assembly.afterVertex c.s c.ℓ x ∈ exposed c.A x := by
    rw [he]; exact right_mem_segment _ _ _
  have h₁ : Polygon.before c.s c.ℓ x = a := by
    apply mem_singleton_iff.mp
    rw [← ha]; exact hx₁.1
  have h₂ : Assembly.afterVertex c.s c.ℓ x = a := by
    apply mem_singleton_iff.mp
    rw [← ha]; exact hx₂.1
  rw [Polygon.step hx,h₁] at h₂
  have hne := c.cap.strict x hx
  have hz : frame x 0 (c.ℓ x) = 0 := add_left_cancel (h₂.trans (add_zero a).symm)
  have hz' := congrArg (tangent x) hz
  simp only [tangent_frame,sub_self,sin_zero,cos_zero,mul_zero,mul_one,zero_add,
    show tangent x 0 = 0 by simp [tangent,proj]] at hz'
  exact hne.2.ne' hz'

namespace NativeIndex

variable (c : Chart)

def normals := c.t.image normal
abbrev N := {y : Point // y ∈ c.t.image normal}
abbrev count := Fintype.card (N c)
def enumerate : N c ≃ Fin (count c) := Fintype.equivFin _
def atAngle (i : Fin (count c)) : ℝ := c.angleOf ((enumerate c).symm i).val

theorem atAngle_spec (i : Fin (count c)) :
    atAngle c i ∈ c.t ∧ normal (atAngle c i) = ((enumerate c).symm i).val := by
  obtain ⟨x,hx,h⟩ := Finset.mem_image.mp ((enumerate c).symm i).property
  rw [atAngle,← h]
  exact c.angle_of hx

theorem distinct : Function.Injective (normal ∘ atAngle c) := by
  intro i j h
  apply (enumerate c).symm.injective
  apply Subtype.ext
  exact (atAngle_spec c i).2.symm.trans (h.trans (atAngle_spec c j).2)

variable {c} (ha : c.s = ∅)

def label (f : Subtype (Plan.sideLabel c)) : Option (Fin (count c)) := by
  obtain ⟨f,hf⟩ := f
  cases f with
  | base => exact none
  | bottom y => exact some (enumerate c ⟨y,Finset.mem_image.mpr hf.1⟩)
  | upper x => exact (by simpa only [ha,Finset.notMem_empty] using hf.1.1 : False).elim
  | lid => exact (hf.2 rfl).elim

theorem label_bottom {x : ℝ} (hx : x ∈ c.t) (h : Plan.sideLabel c (.bottom (normal x))) :
    label ha ⟨.bottom (normal x),h⟩ =
      some (enumerate c ⟨normal x,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩) := by
  rfl

theorem atAngle_bottom {y : Point} (hy : y ∈ c.t.image normal) :
    atAngle c (enumerate c ⟨y,hy⟩) = c.angleOf y := by
  rw [atAngle,Equiv.symm_apply_apply]

variable (w : Plan c) (h : ℝ)

theorem sources (i : Subtype (Plan.sideLabel c)) :
    starFaces c.B c.A h (atAngle c) (label ha i) = c.source h i.val := by
  obtain ⟨i,hi⟩ := i
  cases i with
  | base => rfl
  | bottom y =>
    obtain ⟨x,hx,e⟩ := hi.1
    subst y
    rw [label_bottom ha hx]
    change wall c.B c.A h (atAngle c _) = _
    rw [atAngle_bottom]
    rfl
  | upper x => exact (by simpa only [ha,Finset.notMem_empty] using hi.1.1 : False).elim
  | lid => exact (hi.2 rfl).elim

theorem developments (i : Subtype (Plan.sideLabel c)) {p : Space}
    (hp : p ∈ c.source h i.val) :
    starDevelopment c.B c.A h (atAngle c) (label ha i) p = lift 0 (w.placeMap h i.val p) := by
  obtain ⟨i,hi⟩ := i
  cases i with
  | base =>
    change p = (p.1,0)
    exact Prod.ext rfl (layer_mem.mp hp).2
  | bottom y =>
    obtain ⟨x,hx,e⟩ := hi.1
    subst y
    rw [label_bottom ha hx]
    change lift 0 (nativeMap c.B c.A h (atAngle c _) p) = lift 0 (w.placeMap h (.bottom (normal x)) p)
    rw [atAngle_bottom]
    rfl
  | upper x => exact (by simpa only [ha,Finset.notMem_empty] using hi.1.1 : False).elim
  | lid => exact (hi.2 rfl).elim

theorem hinge_to_base {i j : Subtype (Plan.sideLabel c)} (hr : w.sideParent i.val j.val) :
    label ha i = none ∧ ∃ k, label ha j = some k := by
  obtain ⟨⟨S,he⟩,hn⟩ := hr
  rcases i with ⟨i,hi⟩
  rcases j with ⟨j,hj⟩
  change w.Retain j i S at he
  change j ≠ .lid at hn
  cases he with
  | bottom x hx => exact ⟨rfl,_,label_bottom ha hx hj⟩
  | start u y hy hf =>
    exact (by simpa only [ha,Finset.notMem_empty] using (u.upper_triangle hy).1 : False).elim
  | next u x y hf =>
    exact (by simpa only [ha,Finset.notMem_empty] using (u.upper_triangle hf.next).1 : False).elim
  | cap => exact (hn rfl).elim

end NativeIndex

theorem chart_pyramid_blooms (c : Chart) (w : Plan c) {a : Point} (ha : c.A = {a}) (hh : 0 < h)
    (hi : (interior (hull c.B c.A h)).Nonempty) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    ∃ D : Spec.EdgeUnfolding (Layout.restore g '' hull c.B c.A h),
      D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  classical
  let valid := Plan.sideLabel c
  let M : Layout (hull c.B c.A h) valid (c.source h) w.sideParent .base (w.placeMap h) := by
    have hf : ¬Full c.A := ha ▸ apex_is_thin a
    exact ⟨hull_compact c.base.compact (Polygon.compact _ _) h,
      hull_convex c.base.convex (Polygon.convex _ _) h,hi,w.side_tree,
      c.side_catalog hf hh,c.side_boundary hf hh hi,w.side_embedded hh⟩
  let he := no_upper_edges c ha
  let x := NativeIndex.atAngle c
  let index : Subtype valid → Option (Fin (NativeIndex.count c)) := NativeIndex.label he
  let b : Fin (NativeIndex.count c) → Point := fun i => (c.base_pt (x i)).choose
  have hb (i) : Supports c.B (x i) (b i) := (c.base_pt (x i)).choose_spec
  have hs (i : Fin (NativeIndex.count c)) : Supports c.A (x i) a := by
    rw [ha]
    exact ⟨by simp,fun _ hq => le_of_eq (congrArg _ (mem_singleton_iff.mp hq))⟩
  let m := star_motion hh hb hs (NativeIndex.distinct c)
  have hv (i : Subtype valid) : starFaces c.B c.A h x (index i) = c.source h i.val :=
    NativeIndex.sources he h i
  let motion : LayoutOpening (c.source h) w.sideParent (w.placeMap h) valid := {
    position := fun t i => m.position t (index i)
    continuous := fun i => by rw [← hv i]; exact m.continuous (index i)
    allowed := fun t ht => by
      obtain ⟨rigid,joined⟩ := m.allowed t ht
      constructor
      · intro i p hp q hq
        exact rigid (index i) p ((hv i).symm ▸ hp) q ((hv i).symm ▸ hq)
      · intro i j hr p hp
        obtain ⟨e,k,f⟩ := NativeIndex.hinge_to_base he w hr
        have hq : p ∈ starFaces c.B c.A h x none ∩ starFaces c.B c.A h x (some k) := by
          rw [← e,← f,hv i,hv j]; exact hp
        change index i = none at e
        change index j = some k at f
        simpa only [e,f] using joined k p hq
    start := fun i p hp => m.start (index i) p ((hv i).symm ▸ hp)
    finish := fun i p hp => (m.finish (index i) p ((hv i).symm ▸ hp)).trans
      (NativeIndex.developments he w h i hp)
    contacts := by
      intro s hs t ht hst i j p hp q hq h
      exact m.contacts s hs t ht hst (index i) (index j) p ((hv i).symm ▸ hp)
        q ((hv j).symm ▸ hq) h }
  exact ⟨M.graphNet g,M.folds g,M.exact_contacts g,layout_blooms M g motion⟩

theorem chart_motion_isometry (m : Motion) :
    Isometry (xyz ∘ m.over ∘ xyz.symm) := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨p,rfl⟩ := xyz.surjective p
  obtain ⟨q,rfl⟩ := xyz.surjective q
  simp only [Function.comp_apply,Homeomorph.symm_apply_apply,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [xyz_sub,xyz_sub,xyz_sq,xyz_sq,m.over_sq]

def chartIso (m : Motion) : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space :=
  let isom := chart_motion_isometry m
  let f := isom.affineIsometryOfStrictConvexSpace
  let e := AffineEquiv.ofBijective (φ := f.toAffineMap)
    ⟨isom.injective,xyz.surjective.comp (m.over_onto.comp xyz.symm.surjective)⟩
  ⟨e,f.norm_map⟩

theorem chartIso_apply (m : Motion) (p : Space) : chartIso m (xyz p) = xyz (m.over p) := by
  change xyz (m.over (xyz.symm (xyz p))) = _
  rw [Homeomorph.symm_apply_apply]

theorem horizontal_pyramid {B : Set Point} {a : Point} (hb : Footprint B) (hh : 0 < h)
    (hi : (interior (hull B {a} h)).Nonempty) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    ∃ D : Spec.EdgeUnfolding (Layout.restore g '' hull B {a} h),
      D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  let Q : CapSet ({a} : Set Point) := ⟨⟨{a},by simp⟩,⟨a,rfl⟩⟩
  obtain ⟨m,c,eB,eA,_,⟨w⟩⟩ := hb.flat_chart Q (apex_is_thin a)
  have e : m.spatial '' hull B {a} h = hull c.B c.A h := by
    change m.over '' hull B {a} h = _
    rw [m.hull_image,eB,eA]
  have hi' : (interior (hull c.B c.A h)).Nonempty := by
    rw [← e,← Homeomorph.image_interior]
    exact hi.image _
  have ha : c.A = {m.f a} := by rw [← eA,image_singleton]
  let g' := (chartIso m).symm.trans g
  have hg : Layout.restore g' '' hull c.B c.A h = Layout.restore g '' hull B {a} h := by
    rw [← e,image_image]
    apply image_congr
    intro p hp
    change g ((chartIso m).symm (xyz (m.over p))) = g (xyz p)
    rw [← chartIso_apply,AffineIsometryEquiv.symm_apply_apply]
  rw [← hg]
  exact chart_pyramid_blooms c w ha hh hi' g'

theorem pyramid_of_layers {K B : Set Spec.Space} {s : Spec.Space}
    (hp : Geometry.Layers K B {s}) :
    ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  obtain ⟨g,b,a,h,hb,ha,hh,ek,eb,ea⟩ := hp.position
  obtain ⟨p,hp₁⟩ := ha.nonempty
  have ha' : a = {p} := by
    ext q
    constructor
    · intro hq
      apply mem_singleton_iff.mpr
      have eq (z) (hz : z ∈ a) : Layout.restore g (lift h z) = s := by
        have h : Layout.restore g (lift h z) ∈ Layout.restore g '' layer a h :=
          mem_image_of_mem _ ⟨z,hz,rfl⟩
        rw [← ea] at h
        exact h
      exact congrArg Prod.fst ((Layout.restore g).injective ((eq q hq).trans (eq p hp₁).symm))
    · intro hq
      exact (mem_singleton_iff.mp hq).symm ▸ hp₁
  have hb' : Full b := by
    by_contra hn
    obtain ⟨u,v,heb⟩ := hb.flat hn
    have eB : B = segment ℝ (Layout.restore g (lift 0 u)) (Layout.restore g (lift 0 v)) := by
      rw [eb,heb,layer,(lift_aff 0).segment,Layout.restore_segment]
    exact Geometry.three_flat hp.inside (by rw [hp.body,eB])
  have hi := hp.inside
  rw [ek,← (Layout.restore g).image_interior,image_nonempty,ha'] at hi
  rw [ek,ha']
  exact horizontal_pyramid ⟨hb,hb'⟩ hh hi g

end Prismatoid.Bloom

end

/-! ## PrismatoidBloomWing -/

/-!
Transfer the moving-fan collision checks to the actual short
fans of the prescribed-base cut tree. Arc labels are measured
in the common footprint coordinates, even for a backward fan.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Events FanChain

variable {c : Chart} {w : Plan c} (u : Wing w)
variable {x y h : ℝ} {p : Space}

def swingInward (h x y : ℝ) (p : Space) : Space :=
  u.over (Bloom.traveling u.fan u.chart.B h x y (u.over p))

theorem swingInward_continuous (hh : 0 < h) (y : ℝ) :
    Continuous (fun z : ℝ × Space => u.swingInward h z.1 y z.2) := by
  have hc := u.over_aff.continuous_space
  have h := Bloom.traveling_continuous u.fan u.chart.B hh y
  exact hc.comp (h.comp (continuous_fst.prodMk (hc.comp continuous_snd)))

theorem swingInward_rigid (hh : 0 < h) {q : Space}
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (u.angle y)) :
    square (u.swingInward h x y p - u.swingInward h x y q) = square (p-q) := by
  rw [swingInward,swingInward,u.over_sq]
  exact (Bloom.traveling_rigid u.fan hh _ _ (u.local_wall.mp hp)
    (u.local_wall.mp hq)).trans (u.over_sq _ _)

theorem swingInward_native (hh : 0 < h) (hy : u.fan.takes y)
    (hp : p ∈ wall c.B c.A h (u.angle y)) :
    u.swingInward h y y p = p := by
  rw [swingInward,Bloom.traveling_native u.fan hh ((u.pivot_only hy _).mpr rfl)
    (u.local_wall.mp hp),u.over_twice]

theorem angle_is_assigned (hy : u.fan.takes y) (hx : u.fan.L ≤ x)
    {t : ℝ} (ht : t ∈ Ioc x y) : u.assigns (u.angle t) := by
  rw [assigns,angle_twice]
  refine ⟨hx.trans_lt ht.1,?_⟩
  rcases ht.2.eq_or_lt with he | he
  · exact he.symm ▸ hy.2.2
  · exact Or.inl (he.trans_le (u.fan.within hy))

theorem support_travel (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxy : x ≤ y) :
    Supports u.chart.B x u.fan.b := by
  rcases hx.eq_or_lt with he | he
  · exact he ▸ u.first.1
  · exact (u.pivot.inside _ ⟨he,hxy.trans_lt (u.travel_at hy).2⟩ _).mpr rfl

/-- Any contact with the table away from the base pivot has a
normal assigned to the moving fan. -/
theorem swingInward_table (hh : 0 < h) (hn : ¬u.leads)
    (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxy : x < y)
    (hp : p ∈ wall c.B c.A h (u.angle y))
    (hz : (u.swingInward h x y p).2 = 0) (hb : (u.swingInward h x y p).1 ≠ u.o.b) :
    u.AssignedTo h (u.swingInward h x y p).1 := by
  let q := Bloom.traveling u.fan u.chart.B h x y (u.over p)
  have hB : exposed u.chart.B y = {u.fan.b} := Set.ext (u.pivot_only hy)
  have hP : u.over p ∈ wall u.chart.B u.chart.A h y := u.local_wall.mp hp
  have hb' : q.1 ≠ u.fan.b := by
    intro e
    apply hb
    change u.atPoint q.1 = u.o.b
    rw [e,show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
  obtain ⟨t,ht,hl⟩ := Bloom.traveling_table_label u.fan hh hx hxy hy (u.regular hh hn hy).1
    (u.support_travel hy hx hxy.le) hB hP hz hb'
  refine ⟨u.angle t,u.angle_is_assigned hy hx ht,u.tag ?_⟩
  change located u.chart.B u.chart.A h t (u.atPoint (u.atPoint q.1))
  rw [u.point_twice]
  exact hl

theorem AssignedTo.off_base {q : Point} (hl : u.AssignedTo h q) (hh : 0 < h) : q ∉ c.B := by
  obtain ⟨_,_,h⟩ := hl
  exact h.outside hh

theorem AssignedTo.avoids_other_fan {v : Wing w} {q : Point} (hl : u.AssignedTo h q)
    (hh : 0 < h) (he : u ≠ v) (hv : ¬v.wide) (hy : v.fan.takes y) :
    q ∉ v.panel h y := by
  intro hq
  have hB := hl.off_base u hh
  have hn : q ≠ v.o.b := fun e => hB (e.symm ▸ v.base_vertex.1)
  rcases v.position hh hy hq hn with h | h | h
  · exact (hl.avoids_home hh v.anchor_mem) h.native
  · exact he (hl.same h hh)
  · exact hv h.wide

/-- A completed ordinary petal on the table can meet an inward
fan only at its base pivot, away from the event where the next
triangle first becomes part of the flat tail. -/
theorem swingInward_avoids_completed (hh : 0 < h) (hn : ¬u.leads)
    (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxy : x < y)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hz : (u.swingInward h x y p).2 = 0)
    {v : Wing w} (hv : ¬v.wide) (hv' : u ≠ v) {z : ℝ} (hz' : v.fan.takes z)
    (hc : (u.swingInward h x y p).1 ∈ v.panel h z) : (u.swingInward h x y p).1 = u.o.b := by
  by_contra he
  exact (u.swingInward_table hh hn hy hx hxy hp hz he).avoids_other_fan u hh hv' hv hz' hc

/-- The sweep exposes a face to the already flattened tail when
the comparison direction reaches that face. Before then the face
retains its original pose. Time in this chart runs backwards. -/
def inwardTrace (h x y : ℝ) (p : Space) : Space :=
  if y ≤ x then p else u.swingInward h x y p

theorem inwardTrace_continuous (hh : 0 < h) (hy : u.fan.takes y)
    (hW : IsClosed (wall c.B c.A h (u.angle y))) :
    ContinuousOn (fun z : ℝ × Space => u.inwardTrace h z.1 y z.2)
      (univ ×ˢ wall c.B c.A h (u.angle y)) := by
  let W := wall c.B c.A h (u.angle y)
  let L : Set (ℝ × Space) := Iic y ×ˢ W
  let R : Set (ℝ × Space) := Ici y ×ˢ W
  have hl := (u.swingInward_continuous hh y).continuousOn (s := L)
  have hr := continuous_snd.continuousOn (s := R)
  have hl' := hl.congr (fun z (hz : z ∈ L) => show
      u.inwardTrace h z.1 y z.2 = u.swingInward h z.1 y z.2 by
    have hz' : z.1 ≤ y := hz.1
    rcases hz'.eq_or_lt with e | e
    · rw [e,inwardTrace,ite_eq_left le_rfl,u.swingInward_native hh hy hz.2]
    · rw [inwardTrace,ite_eq_right e.not_ge])
  have hr' := hr.congr (fun z (hz : z ∈ R) => show
      u.inwardTrace h z.1 y z.2 = z.2 by
    rw [inwardTrace,ite_eq_left (show y ≤ z.1 from hz.1)])
  apply (hl'.union_of_isClosed hr' (isClosed_Iic.prod hW) (isClosed_Ici.prod hW)).mono
  intro z hz
  rcases le_or_gt z.1 y with e | e
  · exact Or.inl ⟨e,hz.2⟩
  · exact Or.inr ⟨e.le,hz.2⟩

theorem inwardTrace_rigid (hh : 0 < h) {q : Space}
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (u.angle y)) :
    square (u.inwardTrace h x y p - u.inwardTrace h x y q) = square (p-q) := by
  by_cases he : y ≤ x
  · simp only [inwardTrace,ite_eq_left he]
  · simpa only [inwardTrace,ite_eq_right he] using u.swingInward_rigid (x := x) hh hp hq

theorem swingInward_contacts (hh : 0 < h) (z : ℝ) (p q : Space) :
    u.swingInward h x y p = u.swingInward h x z q ↔
      Bloom.planeDevelopment u.fan u.chart.B h u.fan.L y (u.over p) =
        Bloom.planeDevelopment u.fan u.chart.B h u.fan.L z (u.over q) := by
  have hinj : Function.Injective u.over := fun a b he => by
    have he' := congrArg u.over he
    rwa [u.over_twice,u.over_twice] at he'
  rw [swingInward,swingInward,hinj.eq_iff,Bloom.traveling_contacts u.fan hh]

theorem base_development (hy : u.fan.takes y) (p : Space) :
    u.atPoint (Bloom.planeDevelopment u.fan u.chart.B h u.fan.L y (u.over p)) =
      w.placeMap h (.upper (u.angle y)) p := by
  rw [w.place_upper h u hy]
  simp only [worldMap,fanMap,Function.comp_apply,Bloom.planeDevelopment,
    Fan.γ,ite_eq_right (not_le.mpr hy.2.1)]
  rfl

theorem inwardTrace_flat_pair (hh : 0 < h) {z : ℝ} (hy : u.fan.takes y) (hz : u.fan.takes z)
    (hx : x < y) (hx' : x < z) (p q : Space) :
    u.inwardTrace h x y p = u.inwardTrace h x z q ↔
      w.placeMap h (.upper (u.angle y)) p = w.placeMap h (.upper (u.angle z)) q := by
  simp only [inwardTrace,ite_eq_right hx.not_ge,ite_eq_right hx'.not_ge]
  rw [u.swingInward_contacts hh,← u.base_development hy,← u.base_development hz]
  exact ⟨congrArg u.atPoint,fun he => by
    have h := congrArg u.atPoint he
    rwa [u.point_twice,u.point_twice] at h⟩

/-- A rib with the same upper support at the moving direction
and at the original face is fixed throughout that rotation. -/
theorem swingInward_fixes_hinge (hh : 0 < h) (hy : u.fan.takes y) (hl : u.fan.L ≤ x)
    (hx : x ≤ y) {a : Point} (ha : Supports u.chart.A x a) (ha' : Supports u.chart.A y a)
    (hp : p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint a))) :
    u.swingInward h x y p = p := by
  have hP := mem_image_of_mem u.over hp
  rw [u.over_aff.segment,u.over_lift,u.over_lift,u.point_twice] at hP
  rw [swingInward,Bloom.traveling_fix_rib u.fan hh hx (by linarith [u.fan.width,u.fan.within hy])
    ((u.pivot_only hy _).mpr rfl) ha ha' hP,u.over_twice]

theorem support_before_sweep (hy : u.fan.takes y) (hx : u.fan.L ≤ x)
    (hxy : x < y) (hg : ∀ i ∈ u.fan.s, i < y → i ≤ x) :
    Supports u.chart.A x (u.startVertex y) := by
  rw [startVertex,← Polygon.after_eq_before hxy hg]
  have he := orig_support (u.fan.outgoing hx (hxy.le.trans (u.fan.within hy))).1
  change Supports u.chart.A x (u.fan.b + (Assembly.afterVertex u.fan.s u.fan.ℓ x-u.fan.b)) at he
  rwa [add_sub_cancel] at he

theorem support_at_start (hy : u.fan.takes y) : Supports u.chart.A y (u.startVertex y) := by
  change u.startVertex y ∈ exposed u.chart.A y
  rw [u.segment_top hy]
  exact left_mem_segment _ _ _

theorem inwardTrace_hinge (hh : 0 < h) {l r : ℝ} (hf : u.Follows r l)
    (hp : p ∈ wall c.B c.A h (u.angle l) ∩ wall c.B c.A h (u.angle r)) :
    u.inwardTrace h x l p = u.inwardTrace h x r p := by
  rcases lt_or_ge x l with hl | hl
  · exact (u.inwardTrace_flat_pair hh hf.prev hf.next hl (hl.trans hf.order) p p).mpr
      ((u.next_seam hh hf).2.1 ⟨hp.2,hp.1⟩).symm
  · rcases lt_or_ge x r with hr | hr
    · simp only [inwardTrace,ite_eq_left hl,ite_eq_right hr.not_ge]
      have hseg := u.common_wall hh hf.next hf.prev.2.1.le hf.order hf.gap
      have hP : p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint (u.startVertex r))) := by
        rw [← hseg]
        exact ⟨hp.2,hp.1⟩
      have hL := hf.prev.2.1.le.trans hl
      have hg (i) (hi : i ∈ u.fan.s) (hr' : i < r) : i ≤ x := (hf.gap i hi hr').trans hl
      exact (u.swingInward_fixes_hinge hh hf.next hL hr.le
        (u.support_before_sweep hf.next hL hr hg) (u.support_at_start hf.next) hP).symm
    · simp only [inwardTrace,ite_eq_left hl,ite_eq_left hr]

theorem inwardTrace_first_hinge (hh : 0 < h) (hy : u.fan.takes y) (hf : u.firstAt y)
    (hl : u.fan.L ≤ x) (hp : p ∈ wall c.B c.A h u.anchor ∩ wall c.B c.A h (u.angle y)) :
    u.inwardTrace h x y p = p := by
  rcases lt_or_ge x y with he | he
  · have hs := u.common_wall hh hy le_rfl hy.2.1 hf
    rw [u.at_left] at hs
    have hP : p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint (u.startVertex y))) := by
      rw [← hs]
      exact ⟨hp.2,hp.1⟩
    rw [inwardTrace,ite_eq_right he.not_ge]
    exact u.swingInward_fixes_hinge hh hy hl he.le
      (u.support_before_sweep hy hl he (fun z hz hez => (hf z hz hez).trans hl))
      (u.support_at_start hy) hP
  · rw [inwardTrace,ite_eq_left he]

/-- A contact with the solid in the open interval of a fan
rotation is an original point on its fixed hinge. Here `z` is
the first face of the tail. The two singleton supports are
the section of the solid between consecutive face normals. -/
theorem inwardTrace_original_contact (hh : 0 < h) {z : ℝ} {a : Point}
    (hx : u.fan.L ≤ x) (hxz : x < z) (hzy : z ≤ y)
    (hy : u.fan.takes y) (hz : u.fan.takes z)
    (hb : exposed u.chart.B x = {u.fan.b}) (ha : exposed u.chart.A x = {a})
    (ha' : Supports u.chart.A z a)
    (hp : p ∈ wall c.B c.A h (u.angle y))
    (hq : u.inwardTrace h x y p ∈ hull c.B c.A h) :
    u.inwardTrace h x y p = p ∧
      p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint a)) := by
  have hxy : x < y := hxz.trans_le hzy
  rw [inwardTrace,ite_eq_right hxy.not_ge] at hq ⊢
  let q := u.swingInward h x y p
  have hC : u.over '' hull c.B c.A h = hull u.chart.B u.chart.A h := by
    rw [hull,u.over_aff.join,u.chart_B,u.chart_A]
    simp only [layer,image_image,u.over_lift]
    rw [hull,layer,layer,image_image,image_image]
  have hq' : Bloom.traveling u.fan u.chart.B h x y (u.over p) ∈
      hull u.chart.B u.chart.A h := by
    rw [← hC,← u.over_twice (Bloom.traveling u.fan u.chart.B h x y (u.over p))]
    exact mem_image_of_mem _ hq
  have hseg := Bloom.traveling_hull_contact u.fan hh hb ha hq'
  have hQ : q ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint a)) := by
    have hm := mem_image_of_mem u.over hseg
    rw [u.over_aff.segment,u.over_lift,u.over_lift,show u.fan.b = u.atPoint u.o.b from rfl,
      u.point_twice] at hm
    exact hm
  have hs : Supports u.chart.A x a := show a ∈ exposed _ _ by rw [ha]; exact mem_singleton _
  have hfixed := u.swingInward_fixes_hinge hh hz hx hxz.le hs ha' hQ
  have hQ' : q ∈ wall c.B c.A h (u.angle z) := by
    apply u.local_wall.mpr
    have hp' := mem_image_of_mem u.over hQ
    rw [u.over_aff.segment,u.over_lift,u.over_lift,u.point_twice] at hp'
    exact mem_wall.mpr ⟨_,_,(u.pivot_only hz _).mpr rfl,ha',hp'⟩
  have eq : u.inwardTrace h x y p = u.inwardTrace h x z q := by
    rw [inwardTrace,ite_eq_right hxy.not_ge,inwardTrace,ite_eq_right hxz.not_ge,hfixed]
  have e := (u.inwardTrace_flat_pair hh hy hz hxy hxz p q).mp eq
  have ep := (w.exact_identification (i := .upper (u.angle y)) (j := .upper (u.angle z))
    hh (u.upper_triangle hy) (u.upper_triangle hz) hp hQ' e).1
  exact ⟨ep.symm,ep.symm ▸ hQ⟩

end Prismatoid.Wing

end

/-! ## PrismatoidBloomPetals -/

/-!
Both fans on a bottom face use the same supporting plane after
their inward sweeps. Express that plane in either fan's travel
coordinates, with the tangential coordinate reversed for the
opposite fan.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Native

theorem mirror_sub (k : ℝ) (a b : Point) : mirror k a - mirror k b = mirror 0 (a-b) := by
  ext <;> simp [mirror]

theorem onPlane_flip (h g x k : ℝ) (b p : Point) :
    onPlane h g (back x) (mirror k b) (mirror k p) =
      (mirror k (onPlane h g x b p).1,(onPlane h g x b p).2) := by
  simp only [onPlane,mirror_sub,projection,tangent_projection,zero_mul,sub_zero,zero_sub]
  ext <;> simp [mirror,frame,back_cos,back_sin]
  ring

theorem onPlane_horizontal (h g x : ℝ) (b p : Point) :
    (onPlane h g x b p).1 = p + frame x ((g / H h g - 1) * proj x (p-b)) 0 := by
  let u := proj x (p-b)
  let v := tangent x (p-b)
  change b + frame x (g / H h g * u) v = p + frame x ((g / H h g-1)*u) 0
  calc
    _ = (b + frame x u v) + frame x ((g / H h g-1)*u) 0 := by
      ext <;> simp only [frame,Prod.fst_add,Prod.snd_add] <;> ring
    _ = _ := by rw [show frame x u v = p-b from point_frame _ _,add_sub_cancel]

theorem onPlane_change_pivot (h g x : ℝ) (b c p : Point) (he : proj x b = proj x c) :
    onPlane h g x b p = onPlane h g x c p := by
  apply Prod.ext
  · rw [onPlane_horizontal,onPlane_horizontal,proj_sub,proj_sub,he]
  · change h / H h g * proj x (p-b) = h / H h g * proj x (p-c)
    rw [proj_sub,proj_sub,he]

theorem same_normal_proj {x y : ℝ} (he : normal x = normal y) (p : Point) :
    proj x p = proj y p := by
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  simp only [normal,frame,one_mul,zero_mul,sub_zero,add_zero] at hc hs
  simp only [proj,hc,hs]

theorem same_normal_tangent {x y : ℝ} (he : normal x = normal y) (p : Point) :
    tangent x p = tangent y p := by
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  simp only [normal,frame,one_mul,zero_mul,sub_zero,add_zero] at hc hs
  simp only [tangent,proj,cos_add_pi_div_two,sin_add_pi_div_two,hc,hs]

theorem onPlane_same_normal (h g : ℝ) {x y : ℝ} (he : normal x = normal y) (b p : Point) :
    onPlane h g x b p = onPlane h g y b p := by
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  simp only [normal,frame,one_mul,zero_mul,sub_zero,add_zero] at hc hs
  simp only [onPlane,same_normal_proj he,same_normal_tangent he,frame,hc,hs]

theorem same_normal_score (B A : Set Point) {x y : ℝ} (he : normal x = normal y) :
    score B A x = score B A y := by
  have hfun : proj x = proj y := funext (same_normal_proj he)
  simp only [score,FanMotion.support,hfun]

end Prismatoid.Bloom

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events FanChain Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w)
variable {h x y : ℝ} {p : Space}

theorem tangent_atPoint_diff (p q : Point) :
    tangent u.fan.L (u.atPoint p-u.atPoint q) = u.sign (tangent u.anchor (p-q)) := by
  have he : u.fan.L = u.angle u.anchor := rfl
  rw [he]
  unfold atPoint angle sign
  cases e : u.revSide
  · rfl
  · simp only [ite_true,Chart.swap,mirror_sub,tangent_projection,zero_mul,zero_sub]

theorem local_score_anchor :
    score u.chart.B u.chart.A u.fan.L = score c.B c.A u.anchor := by
  have he : u.fan.L = u.angle u.anchor := rfl
  rw [he]
  obtain ⟨b,hb⟩ := c.base_pt u.anchor
  obtain ⟨a,ha⟩ := c.upper_pt u.anchor
  unfold chart angle
  cases e : u.revSide
  · rfl
  · simpa only [ite_true,Chart.flip_B,Chart.flip_A,Chart.swap] using Reversal.score_eq c.k hb ha

/-- At the end of the inward sweep the fan is the prescribed
planar development placed back in the native bottom plane. -/
theorem swingInward_at_anchor (hy : u.fan.takes y) :
    u.swingInward h u.fan.L y p =
      onPlane h (score c.B c.A u.anchor) u.anchor u.o.b
        (w.placeMap h (.upper (u.angle y)) p) := by
  have he : u.fan.L = u.angle u.anchor := rfl
  have hscore : FanMotion.support u.fan.upper u.fan.L = score c.B c.A u.anchor :=
    (support_relative u.fan u.first.1).trans u.local_score_anchor
  rw [swingInward,traveling,hscore,← u.base_development hy]
  let q := planeDevelopment u.fan u.chart.B h u.fan.L y (u.over p)
  change u.over (onPlane h (score c.B c.A u.anchor) u.fan.L u.fan.b q) =
    onPlane h (score c.B c.A u.anchor) u.anchor u.o.b (u.atPoint q)
  rw [he,show u.fan.b = u.atPoint u.o.b from rfl]
  unfold over angle atPoint
  cases e : u.revSide
  · rfl
  · change (mirror c.k (onPlane h (score c.B c.A u.anchor) (back u.anchor)
        (mirror c.k u.o.b) q).1,
      (onPlane h (score c.B c.A u.anchor) (back u.anchor) (mirror c.k u.o.b) q).2) = _
    have hq : q = mirror c.k (mirror c.k q) := (twice _ _).symm
    conv_lhs => rw [hq]
    rw [onPlane_flip,twice]
    rfl

theorem opposing_tangent {v : Wing w} (hs : u.revSide ≠ v.revSide)
    (hn : normal u.anchor = normal v.anchor) (p q : Point) :
    tangent u.fan.L (u.atPoint p-u.atPoint q) =
      -tangent v.fan.L (v.atPoint p-v.atPoint q) := by
  rw [u.tangent_atPoint_diff,v.tangent_atPoint_diff,same_normal_tangent hn]
  unfold sign
  cases hu : u.revSide <;> cases hv : v.revSide <;> simp_all

theorem placed_below_own_side (hh : 0 < h) (hn : ¬u.leads) (hy : u.fan.takes y)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hz : (u.swingInward h u.fan.L y p).2 ≤ 0) :
    0 ≤ tangent u.fan.L (u.atPoint (u.swingInward h u.fan.L y p).1-u.fan.b) := by
  let r := restart u.fan u.fan.L y le_rfl hy.2.1 (u.fan.within hy)
  let q := planeDevelopment u.fan u.chart.B h u.fan.L y (u.over p)
  have hq : q ∈ r.triangleAt h y := by
    rw [show r = restart u.fan u.fan.L y le_rfl hy.2.1 (u.fan.within hy) from rfl,
      ← planeDevelopment_image u.fan hh le_rfl hy.2.1 hy (Set.ext (u.pivot_only hy))]
    exact mem_image_of_mem _ (u.local_wall.mp hp)
  have hr : r.takes y := restart_takes u.fan le_rfl hy.2.1 (u.fan.within hy) hy.1
  have he : (u.atPoint (u.swingInward h u.fan.L y p).1,(u.swingInward h u.fan.L y p).2) =
      fanInSpace r h q := by
    have ht : FanMotion.support u.fan.upper u.fan.L = proj r.L r.initial :=
      show FanMotion.support r.upper r.L = _ from FanMotion.support_eq r.initial_support.1
    change u.over (u.swingInward h u.fan.L y p) = _
    rw [swingInward,u.over_twice,traveling,ht]
    rfl
  have hs : (fanInSpace r h q).2 ≤ 0 := congrArg Prod.snd he ▸ hz
  change 0 ≤ tangent r.L (u.atPoint (u.swingInward h u.fan.L y p).1-r.b)
  have eqPos : u.atPoint (u.swingInward h u.fan.L y p).1 = (fanInSpace r h q).1 :=
    congrArg Prod.fst he
  rw [eqPos]
  by_cases eq : q = r.b
  · rw [eq,fanInSpace,onPlane_pivot]
    simp [lift,tangent,proj]
  · exact (fan_below_tangent hh le_rfl (u.regular hh hn hy).1 hr hq eq hs).le

theorem over_plane_embedding (g : ℝ) (b p : Point) :
    u.over (onPlane h g u.anchor b p) =
      onPlane h g u.fan.L (u.atPoint b) (u.atPoint p) := by
  have he : u.fan.L = u.angle u.anchor := rfl
  rw [he]
  unfold over angle atPoint
  cases e : u.revSide
  · rfl
  · exact (onPlane_flip h g u.anchor c.k b p).symm

theorem Supports.change_normal {A : Set Point} {q : Point} {x y : ℝ}
    (hs : Supports A x q) (hn : normal x = normal y) : Supports A y q := by
  refine ⟨hs.1,fun r hr => ?_⟩
  simpa only [same_normal_proj hn] using hs.2 r hr

theorem neighbor_support_in_frame {v : Wing w} (hn : normal u.anchor = normal v.anchor) :
    Supports u.chart.B u.fan.L (u.atPoint v.o.b) := by
  rw [u.chart_B]
  apply (u.over_support c.B).mpr
  rw [u.at_left,u.point_twice]
  exact Supports.change_normal v.base_vertex hn.symm

theorem other_fan_in_bottom_plane {v : Wing w} {z : ℝ} {q : Space}
    (hn : normal u.anchor = normal v.anchor) (hz : v.fan.takes z) :
    ∃ a, u.over (v.swingInward h v.fan.L z q) =
      onPlane h (score u.chart.B u.chart.A u.fan.L) u.fan.L u.fan.b a := by
  refine ⟨u.atPoint (w.placeMap h (.upper (v.angle z)) q),?_⟩
  rw [v.swingInward_at_anchor hz,← same_normal_score c.B c.A hn,
    ← onPlane_same_normal h _ hn,u.over_plane_embedding, u.local_score_anchor]
  apply onPlane_change_pivot
  exact ((u.first.1.2 _ (u.neighbor_support_in_frame hn).1).antisymm
    ((u.neighbor_support_in_frame hn).2 _ u.first.1.1))

theorem other_fan_side_below {v : Wing w} {z : ℝ} {q : Space}
    (hh : 0 < h) (hv : ¬v.leads) (hs : u.revSide ≠ v.revSide)
    (hn : normal u.anchor = normal v.anchor) (hz : v.fan.takes z)
    (hq : q ∈ wall c.B c.A h (v.angle z))
    (hZ : (v.swingInward h v.fan.L z q).2 ≤ 0) :
    tangent u.fan.L ((u.over (v.swingInward h v.fan.L z q)).1-u.fan.b) ≤ 0 := by
  let Q := (v.swingInward h v.fan.L z q).1
  have hu : tangent u.fan.L (u.atPoint Q-u.atPoint v.o.b) ≤ 0 := by
    rw [u.opposing_tangent hs hn]
    exact neg_nonpos.mpr (v.placed_below_own_side hh hv hz hq hZ)
  have hv' : tangent u.fan.L (u.atPoint v.o.b-u.fan.b) ≤ 0 := by
    rw [tangent_sub]
    exact sub_nonpos.mpr (u.first.2 _ (u.neighbor_support_in_frame hn))
  change tangent u.fan.L (u.atPoint Q-u.fan.b) ≤ 0
  rw [← sub_add_sub_cancel (u.atPoint Q) (u.atPoint v.o.b) u.fan.b,tangent_plus]
  exact add_nonpos hu hv'

/-- If a triangle rotating inward meets the other, already flat
fan, it is at the hinge. This statement is in the actual chart of
the prescribed-base construction and uses its short-fan bounds. -/
theorem inward_contact_other_fan {v : Wing w} {z : ℝ} {q : Space}
    (hh : 0 < h) (hu : ¬u.leads) (hv : ¬v.leads)
    (hs : u.revSide ≠ v.revSide) (hn : normal u.anchor = normal v.anchor)
    (hy : u.fan.takes y) (hz : v.fan.takes z) (hx : u.fan.L < x) (hxy : x < y)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (v.angle z))
    (he : u.swingInward h x y p = v.swingInward h v.fan.L z q) :
    u.swingInward h x y p ∈ hull c.B c.A h := by
  let r := restart u.fan x y hx.le hxy (u.fan.within hy)
  let Q := planeDevelopment u.fan u.chart.B h x y (u.over p)
  let D := u.over (v.swingInward h v.fan.L z q)
  let g₀ := score u.chart.B u.chart.A u.fan.L
  have ht : FanMotion.support u.fan.upper x = proj r.L r.initial :=
    show FanMotion.support r.upper r.L = _ from FanMotion.support_eq r.initial_support.1
  have hEq : u.over (u.swingInward h x y p) = fanInSpace r h Q := by
    rw [swingInward,u.over_twice,traveling,ht]
    rfl
  have hd : fanInSpace r h Q = D := hEq.symm.trans (congrArg u.over he)
  by_cases haxis : Q-r.b ∈ rib (tip h r.L r.initial)
  · let a := Assembly.afterVertex u.fan.s u.fan.ℓ x
    have he' : r.initial = a-u.fan.b := rfl
    have htip : tip h r.L r.initial =
        frame x (H h (proj x (a-u.fan.b))) (tangent x (a-u.fan.b)) := by
      change tip h x r.initial = _
      rw [he',← tip_normal h x (a-u.fan.b),← tip_tangent h x (a-u.fan.b),point_frame]
    have hseg : Q ∈ segment ℝ r.b (r.b + tip h r.L r.initial) := by
      rw [← rib_eq,add_sub_cancel_left]
      exact haxis
    have heq : fanInSpace r h Q ∈ segment ℝ (lift 0 u.fan.b) (lift h a) := by
      have hw := mem_image_of_mem (onPlane h (proj r.L r.initial) r.L r.b) hseg
      rw [(onPlane_affine _ _ _ _).segment,onPlane_pivot,htip,
        show r.L = x from rfl,show r.b = u.fan.b from rfl,he'] at hw
      rw [onPlane_rib hh (a := a) (b := u.fan.b) rfl] at hw
      exact hw
    have hP := mem_image_of_mem u.over heq
    rw [u.over_aff.segment,u.over_lift,u.over_lift,show u.fan.b = u.atPoint u.o.b from rfl,
      u.point_twice,← hEq,u.over_twice] at hP
    have hAx : Supports u.chart.A x a := by
      have h := orig_support r.initial_support.1
      change Supports u.chart.A x (u.fan.b + (a-u.fan.b)) at h
      rwa [add_sub_cancel] at h
    have hB := u.support_travel hy hx.le hxy.le
    rw [u.chart_A,u.over_support _] at hAx
    rw [u.chart_B,u.over_support _] at hB
    rw [show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice] at hB
    exact in_hull (mem_wall.mpr ⟨_,_,hB,hAx,hP⟩)
  · exfalso
    have hQ : Q ∈ r.triangleAt h y := by
      rw [show r = restart u.fan x y hx.le hxy (u.fan.within hy) from rfl,
        ← planeDevelopment_image u.fan hh hx.le hxy hy (Set.ext (u.pivot_only hy))]
      exact mem_image_of_mem _ (u.local_wall.mp hp)
    have hr : r.takes y := restart_takes u.fan hx.le hxy (u.fan.within hy) hy.1
    have hproj : proj u.fan.L r.initial ≤ g₀ := by
      change proj u.fan.L r.initial ≤ score u.chart.B (Polygon.body u.fan.s u.fan.ℓ) u.fan.L
      rw [← support_relative u.fan u.first.1]
      exact FanMotion.support_ge u.fan.compact r.initial_support.1.1 u.fan.L
    obtain ⟨a,ha⟩ := u.other_fan_in_bottom_plane (h := h) (q := q) hn hz
    have ha' : proj u.fan.L (D.1-r.b) = D.2/h*g₀ := by
      change proj u.fan.L ((u.over (v.swingInward h v.fan.L z q)).1-u.fan.b) = _
      rw [show D = u.over (v.swingInward h v.fan.L z q) from rfl,ha]
      simpa only [g₀,mul_comm (score u.chart.B u.chart.A u.fan.L)] using
        (onPlane_equation (g := g₀) (x := u.fan.L) (b := u.fan.b) (p := a) hh)
    have hside : D.2 ≤ 0 → tangent u.fan.L (D.1-r.b) ≤ 0 :=
      u.other_fan_side_below hh hv hs hn hz hq
    have hc := fan_clears_predecessor_patch (K := {D}) hh
      (show u.fan.L < r.L from hx) (u.regular hh hu hy).1 hproj hr hQ haxis
      (fun _ he => mem_singleton_iff.mp he ▸ ha')
      (fun _ he => mem_singleton_iff.mp he ▸ hside)
    exact hc (mem_singleton_iff.mpr hd)

end Prismatoid.Wing

end

/-! ## PrismatoidBloomFanMotion -/

/-!
Contacts of an inward fan with the remaining solid persist
backwards through the sweep. Any such point is an original
point in both the moving support plane and its own face.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events FanChain Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w) {h x y : ℝ} {p : Space}

theorem swingInward_support_section (hh : 0 < h) (hy : u.fan.takes y) (hx : u.fan.L ≤ x)
    (hxy : x ≤ y) (hp : u.swingInward h x y p ∈ hull c.B c.A h) :
    u.swingInward h x y p ∈ wall c.B c.A h (u.angle x) := by
  have hB := u.support_travel hy hx hxy
  obtain ⟨a,ha⟩ := u.chart.upper_pt x
  have hC : u.over '' hull c.B c.A h = hull u.chart.B u.chart.A h := by
    rw [hull,u.over_aff.join,u.chart_B,u.chart_A,hull]
    congr 1 <;> simp only [layer,image_image,u.over_lift]
  have he := mem_image_of_mem u.over hp
  change u.over (u.over (traveling u.fan u.chart.B h x y (u.over p))) ∈ _ at he
  rw [u.over_twice,hC] at he
  apply u.local_wall.mpr
  rw [swingInward,u.over_twice]
  exact traveling_in_wall u.fan hh hB ha he

theorem swingInward_anchor_original (hh : 0 < h) (hy : u.fan.takes y)
    (hp : p ∈ wall c.B c.A h (u.angle y))
    (hq : u.swingInward h u.fan.L y p ∈ hull c.B c.A h) :
    u.swingInward h u.fan.L y p = p := by
  let q := u.swingInward h u.fan.L y p
  have hQ : q ∈ wall c.B c.A h u.anchor := by
    have h := u.swingInward_support_section hh hy le_rfl hy.2.1.le hq
    rwa [u.at_left] at h
  have hEq := u.swingInward_at_anchor (h := h) (p := p) hy
  have hQ' : q ∈ c.source h (.bottom (normal u.anchor)) := by
    rwa [c.source_bottom h u.anchor_mem]
  have he := (native_inverse hh u.base_vertex hQ).trans hEq
  have equality := onPlane_injective hh _ _ _ he
  rw [← w.place_bottom h u.anchor_mem] at equality
  have e := (w.exact_identification (i := .bottom (normal u.anchor)) (j := .upper (u.angle y))
    hh ⟨_,u.anchor_mem,rfl⟩ (u.upper_triangle hy) hQ' hp equality).1
  exact e

theorem swingInward_event_original (hh : 0 < h) (hy : u.fan.takes y) (hx : u.fan.takes x)
    (hxy : x < y) (hp : p ∈ wall c.B c.A h (u.angle y))
    (hq : u.swingInward h x y p ∈ hull c.B c.A h) : u.swingInward h x y p = p := by
  let q := u.swingInward h x y p
  have hQ : q ∈ wall c.B c.A h (u.angle x) :=
    u.swingInward_support_section hh hy hx.2.1.le hxy.le hq
  have e : u.swingInward h x y p = u.swingInward h x x q :=
    (u.swingInward_native hh hx hQ).symm
  have e' := (u.swingInward_contacts hh x p q).mp e
  have he := congrArg u.atPoint e'
  rw [u.base_development hy,u.base_development hx] at he
  exact ((w.exact_identification (i := .upper (u.angle y)) (j := .upper (u.angle x))
    hh (u.upper_triangle hy) (u.upper_triangle hx) hp hQ he).1).symm

/-- At every comparison direction, including both types of event
where the supporting section grows from a rib to a facet, a contact
of the moving fan with the original solid is an original point. -/
theorem swingInward_preserves_original_contact (hh : 0 < h) (hy : u.fan.takes y)
    (hx : u.fan.L ≤ x) (hxy : x < y) (hp : p ∈ wall c.B c.A h (u.angle y))
    (hq : u.swingInward h x y p ∈ hull c.B c.A h) : u.swingInward h x y p = p := by
  rcases hx.eq_or_lt with e | hL
  · subst x
    exact u.swingInward_anchor_original hh hy hp hq
  by_cases hs : x ∈ u.fan.s
  · exact u.swingInward_event_original hh hy (u.fan.prior_arc hy hs hL hxy.le) hxy hp hq
  let U := u.fan.s.filter (fun i => x < i ∧ i ≤ y)
  have hU : U.Nonempty := ⟨y,Finset.mem_filter.mpr ⟨hy.1,hxy,le_rfl⟩⟩
  let z := U.min' hU
  obtain ⟨hz,hxz,hzy⟩ := Finset.mem_filter.mp (U.min'_mem hU)
  have htake : u.fan.takes z := u.fan.prior_arc hy hz (hL.trans hxz) hzy
  have hg (i) (hi : i ∈ u.fan.s) (hiz : i < z) : i ≤ x := by
    by_contra! h
    exact hiz.not_ge (U.min'_le _ (Finset.mem_filter.mpr ⟨hi,h,hiz.le.trans hzy⟩))
  have hbase : exposed u.chart.B x = {u.fan.b} :=
    Set.ext (u.pivot.inside _ ⟨hL,hxy.trans (u.travel_at hy).2⟩)
  have hcap : exposed u.chart.A x = {u.startVertex z} := by
    change exposed (Polygon.body u.fan.s u.fan.ℓ) x = _
    have e : exposed (Polygon.body u.fan.s u.fan.ℓ) x =
        segment ℝ (Polygon.before u.fan.s u.fan.ℓ x) (Assembly.afterVertex u.fan.s u.fan.ℓ x) :=
      Set.ext fun _ => u.fan.cap.face ⟨u.fan.start.trans_lt hL,
        hxy.le.trans ((u.fan.within hy).trans u.fan.stop)⟩
    rw [e,← Polygon.no_step hs,segment_same,startVertex,← Polygon.after_eq_before hxz hg]
  have hQ : u.inwardTrace h x y p ∈ hull c.B c.A h := by
    rwa [inwardTrace,ite_eq_right hxy.not_ge]
  have e := (u.inwardTrace_original_contact hh hx hxz hzy hy htake hbase hcap
    (u.support_at_start htake) hp hQ).1
  rwa [inwardTrace,ite_eq_right hxy.not_ge] at e

/-- An original point on two travel support planes stays fixed
as the moving direction varies anywhere between them. -/
theorem swingInward_fixed_between (hh : 0 < h) {z : ℝ}
    (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxz : x ≤ z) (hzy : z ≤ y)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hpx : p ∈ wall c.B c.A h (u.angle x)) :
    u.swingInward h z y p = p := by
  let b := u.fan.b
  have hB : Supports u.chart.B x b := u.support_travel hy hx (hxz.trans hzy)
  have hP := u.local_wall.mp hp
  have hX := u.local_wall.mp hpx
  obtain ⟨b',a,hb',ha,u₀,v,hu,hv,huv,e⟩ := mem_wall.mp hP
  have eB := (u.pivot_only hy b').mp hb'
  change b' = b at eB
  rw [eB] at e
  have hwidth : y-x < π := by linarith [u.fan.width,u.fan.within hy]
  by_cases hv' : v = 0
  · have eP : p = lift 0 u.o.b := by
      have e' : u.over p = lift 0 b := by
        simpa [hv',show u₀ = 1 by linarith] using e.symm
      have h := congrArg u.over e'
      simpa only [u.over_twice,u.over_lift,show b = u.atPoint u.o.b from rfl,u.point_twice] using h
    have hr : u.swingInward h z y (lift 0 u.o.b) = lift 0 u.o.b := by
      rw [swingInward,u.over_lift,traveling,planeDevelopment,native_zero,
        ← show u.fan.b = u.atPoint u.o.b from rfl,twist_center,
        onPlane_pivot,u.over_lift,show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]
    rwa [eP]
  · have ht := wall_plane hh hX
    rw [← e,height_coord _ _ hh,FanMotion.support_eq hB,score,FanMotion.support_eq hB] at ht
    change proj x (u₀ • b + v • a) =
      proj x b + v * (FanMotion.support u.chart.A x-proj x b) at ht
    rw [proj_linear] at ht
    have hEq : proj x a = FanMotion.support u.chart.A x := by
      apply mul_left_cancel₀ hv'
      linear_combination ht - proj x b * huv
    have haX : Supports u.chart.A x a := by
      refine ⟨ha.1,fun d hd => ?_⟩
      rw [hEq]
      exact FanMotion.support_ge (Polygon.compact _ _) hd _
    have haZ : Supports u.chart.A z a := by
      rcases (hxz.trans hzy).eq_or_lt with eq | hx'
      · have e : z = y := hzy.antisymm (eq.symm ▸ hxz)
        rwa [e]
      · exact FanMotion.exposed_between haX ha hx' hwidth ⟨hxz,hzy⟩
    have hP' : u.over p ∈ segment ℝ (lift 0 b) (lift h a) := ⟨u₀,v,hu,hv,huv,e⟩
    have he := mem_image_of_mem u.over hP'
    rw [u.over_aff.segment,u.over_lift,u.over_lift,show b = u.atPoint u.o.b from rfl,
      u.point_twice,u.over_twice] at he
    exact u.swingInward_fixes_hinge hh hy (hx.trans hxz) hzy haZ ha he

/-- All contacts with a point stationary on the original solid
are nonincreasing over the entire inward sweep, rather than just
on each individual rotation interval. -/
theorem inwardTrace_solid_contacts (hh : 0 < h) (hy : u.fan.takes y)
    (hx : u.fan.L ≤ x) {z : ℝ} (hz : x ≤ z)
    (hp : p ∈ wall c.B c.A h (u.angle y)) {q : Space} (hq : q ∈ hull c.B c.A h)
    (he : u.inwardTrace h x y p = q) : u.inwardTrace h z y p = q := by
  rcases le_or_gt y z with hzy | hzy
  · rw [inwardTrace,ite_eq_left hzy]
    rcases le_or_gt y x with hx' | hx'
    · rwa [inwardTrace,ite_eq_left hx'] at he
    · rw [inwardTrace,ite_eq_right hx'.not_ge] at he
      exact (u.swingInward_preserves_original_contact hh hy hx hx' hp (he.symm ▸ hq)).symm.trans he
  · have hxy := hz.trans_lt hzy
    rw [inwardTrace,ite_eq_right hzy.not_ge]
    rw [inwardTrace,ite_eq_right hxy.not_ge] at he
    have hQ : u.swingInward h x y p ∈ hull c.B c.A h := he.symm ▸ hq
    have eq := u.swingInward_preserves_original_contact hh hy hx hxy hp hQ
    have hW := u.swingInward_support_section hh hy hx hxy.le hQ
    rw [eq] at hW
    exact (u.swingInward_fixed_between hh hy hx hz hzy.le hp hW).trans (eq.symm.trans he)

theorem inwardTrace_pair_contacts (hh : 0 < h) {z : ℝ} {q : Space}
    (hy : u.fan.takes y) (hz : u.fan.takes z)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (u.angle z))
    (hx : u.fan.L ≤ x) {t : ℝ} (ht : x ≤ t)
    (he : u.inwardTrace h x y p = u.inwardTrace h x z q) :
    u.inwardTrace h t y p = u.inwardTrace h t z q := by
  rcases le_or_gt y x with hyx | hyx
  · have h₁ := hyx.trans ht
    rw [inwardTrace,ite_eq_left hyx] at he
    rw [inwardTrace,ite_eq_left h₁]
    exact (u.inwardTrace_solid_contacts hh hz hx ht hq (in_hull hp) he.symm).symm
  · rcases le_or_gt z x with hzx | hzx
    · have h₂ := hzx.trans ht
      simp only [inwardTrace,ite_eq_left hzx] at he
      simp only [inwardTrace,ite_eq_left h₂]
      exact u.inwardTrace_solid_contacts hh hy hx ht hp (in_hull hq) he
    · have e := (u.inwardTrace_flat_pair hh hy hz hyx hzx p q).mp he
      have ep := (w.exact_identification (i := .upper (u.angle y)) (j := .upper (u.angle z))
        hh (u.upper_triangle hy) (u.upper_triangle hz) hp hq e).1
      rcases le_or_gt y t with hyt | hyt
      · rw [inwardTrace,ite_eq_left hyt]
        rcases le_or_gt z t with hzt | hzt
        · rw [inwardTrace,ite_eq_left hzt,ep]
        · rw [inwardTrace,ite_eq_right hzt.not_ge]
          exact ep.trans (u.swingInward_fixed_between hh hz hy.2.1.le hyt hzt.le hq (ep ▸ hp)).symm
      · rcases le_or_gt z t with hzt | hzt
        · rw [inwardTrace,ite_eq_right hyt.not_ge,inwardTrace,ite_eq_left hzt]
          exact (u.swingInward_fixed_between hh hy hz.2.1.le hzt hyt.le hp (ep.symm ▸ hq)).trans ep
        · exact (u.inwardTrace_flat_pair hh hy hz hyt hzt p q).mpr e

theorem swingInward_pivot : u.swingInward h x y (lift 0 u.o.b) = lift 0 u.o.b := by
  rw [swingInward,u.over_lift,traveling,planeDevelopment,native_zero,
    ← show u.fan.b = u.atPoint u.o.b from rfl,twist_center,
    onPlane_pivot,u.over_lift,show u.fan.b = u.atPoint u.o.b from rfl,u.point_twice]

theorem inwardTrace_pivot : u.inwardTrace h x y (lift 0 u.o.b) = lift 0 u.o.b := by
  by_cases h : y ≤ x
  · rw [inwardTrace,ite_eq_left h]
  · rw [inwardTrace,ite_eq_right h,u.swingInward_pivot]

theorem pivot_in_wall (hy : u.fan.takes y) :
    lift 0 u.o.b ∈ wall c.B c.A h (u.angle y) := by
  apply u.local_wall.mpr
  rw [u.over_lift]
  exact wall_low ((u.pivot_only hy _).mpr rfl) (u.support_at_start hy) _

theorem inwardTrace_table_contacts (hh : 0 < h) (hu : ¬u.leads) (hy : u.fan.takes y)
    (hx : u.fan.L ≤ x) {t : ℝ} (ht : x ≤ t)
    (hp : p ∈ wall c.B c.A h (u.angle y)) {q : Point}
    (hQ : q ∈ c.B ∨ (∃ z ∈ c.t, q ∈ c.home h z) ∨
      ∃ (v : Wing w) (z : ℝ), u ≠ v ∧ ¬v.wide ∧ v.fan.takes z ∧ q ∈ v.panel h z)
    (he : u.inwardTrace h x y p = lift 0 q) : u.inwardTrace h t y p = lift 0 q := by
  rcases le_or_gt y x with e | e
  · rw [inwardTrace,ite_eq_left (e.trans ht)]
    rwa [inwardTrace,ite_eq_left e] at he
  rw [inwardTrace,ite_eq_right e.not_ge] at he
  have hEq : (u.swingInward h x y p).1 = q := congrArg Prod.fst he
  have hZ : (u.swingInward h x y p).2 = 0 := congrArg Prod.snd he
  have hb : q = u.o.b := by
    by_contra hn
    have hw := u.swingInward_table hh hu hy hx e hp hZ (hEq.symm ▸ hn)
    rw [hEq] at hw
    rcases hQ with hB | ⟨z,hz,h⟩ | ⟨v,z,hne,hv,hz,h⟩
    · exact hw.off_base u hh hB
    · exact hw.avoids_home hh hz h
    · exact hw.avoids_other_fan u hh hne hv hz h
  rw [hb,← u.swingInward_pivot (h := h) (x := x) (y := y)] at he
  have hr := u.swingInward_rigid (x := x) hh hp (u.pivot_in_wall hy)
  rw [he,sub_self,show square 0 = 0 by simp [square,FanMotion.sq]] at hr
  rw [sub_eq_zero.mp (square_zero.mp hr.symm),u.inwardTrace_pivot,hb]

theorem onPlane_of_home (hh : 0 < h) {q : Point} (hq : q ∈ c.home h u.anchor) :
    onPlane h (score c.B c.A u.anchor) u.anchor u.o.b q ∈ hull c.B c.A h := by
  change q ∈ face c.B c.A h u.anchor at hq
  rw [← native_image c.B c.A hh] at hq
  obtain ⟨p,hp,rfl⟩ := hq
  rw [native_inverse hh u.base_vertex hp]
  exact in_hull hp

theorem settled_contact_other (hh : 0 < h) {v : Wing w} {z : ℝ} {q : Space}
    (hs : u.revSide ≠ v.revSide) (hn : normal u.anchor = normal v.anchor)
    (hy : u.fan.takes y) (hz : v.fan.takes z)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (v.angle z))
    (he : u.swingInward h u.fan.L y p = v.swingInward h v.fan.L z q) :
    u.swingInward h u.fan.L y p ∈ hull c.B c.A h := by
  have ep := u.swingInward_at_anchor (p := p) (h := h) hy
  have eq := v.swingInward_at_anchor (p := q) (h := h) hz
  rw [ep,eq,← same_normal_score c.B c.A hn,← onPlane_same_normal h _ hn] at he
  have hV := v.base_vertex
  have hV' : Supports c.B u.anchor v.o.b := Supports.change_normal hV hn.symm
  have hshift := onPlane_change_pivot h (score c.B c.A u.anchor) u.anchor v.o.b u.o.b
    (w.placeMap h (.upper (v.angle z)) q)
    ((u.base_vertex.2 _ hV'.1).antisymm (hV'.2 _ u.base_vertex.1))
  rw [hshift] at he
  have hpair := onPlane_injective hh _ _ _ he
  let o := w.placeMap h (.upper (u.angle y)) p
  have hP : o ∈ u.panel h y := by
    rw [← u.world_image hh hy,← w.place_upper h u hy]
    exact mem_image_of_mem _ hp
  have hQ : o ∈ v.panel h z := by
    rw [show o = w.placeMap h (.upper (v.angle z)) q from hpair,← v.world_image hh hz,
      ← w.place_upper h v hz]
    exact mem_image_of_mem _ hq
  by_cases hB : o ∈ c.B
  · have e := u.off_base hh hy hP hB
    rw [ep,show w.placeMap h (.upper (u.angle y)) p = u.o.b from e,onPlane_pivot]
    exact in_hull (wall_low u.base_vertex (c.upper_pt u.anchor).choose_spec _)
  · have hneq : u ≠ v := fun e => hs (congrArg (fun a : Wing w => a.revSide) e)
    have hm := (u.distinct_contact hh hy hP hz hQ hB hneq).1.native
    rw [ep]
    exact u.onPlane_of_home hh hm

theorem inwardTrace_opposing_contacts (hh : 0 < h) {v : Wing w} {z : ℝ} {q : Space}
    (hu : ¬u.leads) (hv : ¬v.leads) (hs : u.revSide ≠ v.revSide)
    (hn : normal u.anchor = normal v.anchor) (hy : u.fan.takes y) (hz : v.fan.takes z)
    (hx : u.fan.L ≤ x) {t : ℝ} (ht : x ≤ t)
    (hp : p ∈ wall c.B c.A h (u.angle y)) (hq : q ∈ wall c.B c.A h (v.angle z))
    (he : u.inwardTrace h x y p = v.swingInward h v.fan.L z q) :
    u.inwardTrace h t y p = v.swingInward h v.fan.L z q := by
  rcases le_or_gt y x with eq | eq
  · rw [inwardTrace,ite_eq_left (eq.trans ht)]
    rwa [inwardTrace,ite_eq_left eq] at he
  have eh := he
  rw [inwardTrace,ite_eq_right eq.not_ge] at eh
  have hK : v.swingInward h v.fan.L z q ∈ hull c.B c.A h := by
    rw [← eh]
    rcases hx.eq_or_lt with eq₀ | eq₀
    · subst x
      exact u.settled_contact_other hh hs hn hy hz hp hq eh
    · exact u.inward_contact_other_fan hh hu hv hs hn hy hz eq₀ eq hp hq eh
  exact u.inwardTrace_solid_contacts hh hy hx ht hp hK he

end Prismatoid.Wing

end

/-! ## PrismatoidBloomPhase -/

/-!
A full inward fan phase, including every event along its normal
interval. All other faces remain stationary. The collision tests
allow these stationary faces to be on the original solid, in
completed petals on the table, or in the opposite flat fan.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w) {h : ℝ}

def owns (i : FaceId) : Prop := ∃ x, u.fan.takes x ∧ i = .upper (u.angle x)

theorem owns_unique {i : FaceId} {x y : ℝ}
    (hx : i = .upper (u.angle x)) (hy : i = .upper (u.angle y)) : x = y := by
  have he := FaceId.upper.inj (hx.symm.trans hy)
  simpa only [u.angle_twice] using congrArg u.angle he

def phaseAngle (t : ℝ) := u.fan.R + t*(u.fan.L-u.fan.R)

theorem phaseAngle_zero : u.phaseAngle 0 = u.fan.R := by simp [phaseAngle]
theorem phaseAngle_one : u.phaseAngle 1 = u.fan.L := by unfold phaseAngle; ring

theorem phaseAngle_decreasing : Antitone u.phaseAngle := by
  intro a b hab
  unfold phaseAngle
  linarith only [mul_le_mul_of_nonpos_right hab (sub_nonpos.mpr u.fan.order.le)]

def phasePlacement (still : FaceId → Space → Space) (h t : ℝ) (i : FaceId) (p : Space) : Space := by
  classical
  exact if e : u.owns i then u.inwardTrace h (u.phaseAngle t) e.choose p else still i p

theorem phasePlacement_still (still : FaceId → Space → Space) {i : FaceId} (hi : ¬u.owns i)
    (t : ℝ) (p : Space) : u.phasePlacement still h t i p = still i p := by
  classical
  rw [phasePlacement,dite_eq_right hi]

theorem phasePlacement_move (still : FaceId → Space → Space) {i : FaceId} {y : ℝ}
    (hy : u.fan.takes y) (hi : i = .upper (u.angle y)) (t : ℝ) (p : Space) :
    u.phasePlacement still h t i p = u.inwardTrace h (u.phaseAngle t) y p := by
  classical
  have he : u.owns i := ⟨y,hy,hi⟩
  rw [phasePlacement,dite_eq_left he,u.owns_unique he.choose_spec.2 hi]

theorem phasePlacement_initial (still : FaceId → Space → Space) {i : FaceId}
    (hi : u.owns i) (p : Space) : u.phasePlacement still h 0 i p = p := by
  obtain ⟨y,hy,e⟩ := hi
  rw [u.phasePlacement_move still hy e,u.phaseAngle_zero,inwardTrace,ite_eq_left (u.fan.within hy)]

theorem phasePlacement_final (still : FaceId → Space → Space) {i : FaceId} {y : ℝ}
    (hy : u.fan.takes y) (hi : i = .upper (u.angle y)) (p : Space) :
    u.phasePlacement still h 1 i p =
      onPlane h (score c.B c.A u.anchor) u.anchor u.o.b (w.placeMap h i p) := by
  rw [u.phasePlacement_move still hy hi,u.phaseAngle_one,inwardTrace,ite_eq_right hy.2.1.not_ge,hi,
    u.swingInward_at_anchor hy]

def TablePoint (h : ℝ) (q : Point) : Prop :=
  q ∈ c.B ∨ (∃ z ∈ c.t, q ∈ c.home h z) ∨
    ∃ (v : Wing w) (z : ℝ), u ≠ v ∧ ¬v.wide ∧ v.fan.takes z ∧ q ∈ v.panel h z

/-- A stationary point allowed during an inward fan phase. -/
def StationaryPoint (h : ℝ) (q : Space) : Prop :=
  q ∈ hull c.B c.A h ∨ (∃ p, u.TablePoint h p ∧ q = lift 0 p) ∨
    ∃ (v : Wing w) (z : ℝ) (p : Space), ¬v.leads ∧ u.revSide ≠ v.revSide ∧
      normal u.anchor = normal v.anchor ∧ v.fan.takes z ∧
      p ∈ wall c.B c.A h (v.angle z) ∧ q = v.swingInward h v.fan.L z p

theorem inwardTrace_stationary_contacts (hh : 0 < h) (hu : ¬u.leads)
    {y x t : ℝ} {p q : Space} (hy : u.fan.takes y)
    (hx : u.fan.L ≤ x) (ht : x ≤ t) (hp : p ∈ wall c.B c.A h (u.angle y))
    (hq : u.StationaryPoint h q) (he : u.inwardTrace h x y p = q) :
    u.inwardTrace h t y p = q := by
  rcases hq with h | ⟨r,hr,rfl⟩ | ⟨v,z,r,hv,hs,hn,hz,hr,rfl⟩
  · exact u.inwardTrace_solid_contacts hh hy hx ht hp h he
  · exact u.inwardTrace_table_contacts hh hu hy hx ht hp hr he
  · exact u.inwardTrace_opposing_contacts hh hu hv hs hn hy hz hx ht hp hr he

theorem phase_owner_of_upper {v : Wing w} {z : ℝ} (hz : v.fan.takes z) :
    u.owns (.upper (v.angle z)) ↔ u = v := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact ((Plan.upper_labels hz hx (FaceId.upper.inj he)).1).symm
  · rintro rfl
    exact ⟨z,hz,rfl⟩

theorem phaseHinge (hh : 0 < h) (hu : ¬u.leads) (still : FaceId → Space → Space)
    (hanchor : ∀ p ∈ c.source h (.bottom (normal u.anchor)), still (.bottom (normal u.anchor)) p = p)
    {i j : FaceId} {T : Patch} (hij : w.Retain j i T) {p : Space}
    (hp : p ∈ c.source h i ∩ c.source h j) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hstart : u.phasePlacement still h 0 i p = u.phasePlacement still h 0 j p) :
    u.phasePlacement still h t i p = u.phasePlacement still h t j p := by
  have htime : u.fan.L ≤ u.phaseAngle t := by
    rw [← u.phaseAngle_one]
    exact u.phaseAngle_decreasing ht.2
  have hsame {i j : FaceId} (hi : ¬u.owns i) (hj : ¬u.owns j) (p : Space)
      (he : u.phasePlacement still h 0 i p = u.phasePlacement still h 0 j p) :
      u.phasePlacement still h t i p = u.phasePlacement still h t j p := by
    rw [u.phasePlacement_still still hi,u.phasePlacement_still still hj] at he ⊢
    exact he
  have hbase : ¬u.owns .base := by rintro ⟨_,_,h⟩; cases h
  have hbottom (n : Point) : ¬u.owns (.bottom n) := by rintro ⟨_,_,h⟩; cases h
  have hlid : ¬u.owns .lid := by rintro ⟨_,_,h⟩; cases h
  cases hij with
  | bottom x hx => exact hsame hbase (hbottom _) p hstart
  | start v y hy hf =>
    by_cases e : u = v
    · subst v
      rw [u.phasePlacement_still still (hbottom _),u.phasePlacement_move still hy rfl,
        hanchor p hp.1]
      have hP := hp
      rw [c.source_bottom h u.anchor_mem] at hP
      exact (u.inwardTrace_first_hinge hh hy hf htime hP).symm
    · exact hsame (hbottom _) ((u.phase_owner_of_upper hy).not.mpr e) p hstart
  | next v x y hf =>
    by_cases e : u = v
    · subst v
      rw [u.phasePlacement_move still hf.prev rfl,u.phasePlacement_move still hf.next rfl]
      exact u.inwardTrace_hinge hh hf hp
    · exact hsame ((u.phase_owner_of_upper hf.prev).not.mpr e)
        ((u.phase_owner_of_upper hf.next).not.mpr e) p hstart
  | cap =>
    have hs : ¬u.owns w.socket := by
      rintro ⟨y,hy,hEq⟩
      unfold Plan.socket at hEq
      split at hEq
      · rename_i hpos
        exact hu (u.of_hinge hpos hy (FaceId.upper.inj hEq).symm)
      · cases hEq
    exact hsame hs hlid p hstart

/-- A complete one-fan phase with the specified stationary
assembly. The continuous path preserves all hinges and never
introduces a contact. The comparison angle decreases through the
sorted normals of the fan. -/
def fanPhase {valid : FaceId → Prop} {R : FaceId → FaceId → Prop} (still : FaceId → Space → Space)
    (hh : 0 < h) (hu : ¬u.leads)
    (hR : ∀ i j, R i j → w.parent i j)
    (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hstill : ∀ i, valid i → ¬u.owns i → ContinuousOn (still i) (c.source h i))
    (hs : ∀ i, valid i → ¬u.owns i → ∀ p ∈ c.source h i, u.StationaryPoint h (still i p))
    (hanchor : ∀ p ∈ c.source h (.bottom (normal u.anchor)), still (.bottom (normal u.anchor)) p = p)
    (h0 : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
      (fun i => u.phasePlacement still h 0 i.val)) :
    MotionBetween (fun i : Subtype valid => c.source h i.val) (admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val)) (fun i => u.phasePlacement still h 0 i.val)
      (fun i => u.phasePlacement still h 1 i.val) where
  position t i := u.phasePlacement still h t i.val
  continuous i := by
    by_cases hi : u.owns i.val
    · obtain ⟨y,hy,e⟩ := hi
      simp only [u.phasePlacement_move still hy e]
      have hf : Continuous (fun z : ℝ × Space => (u.phaseAngle z.1,z.2)) := by
        unfold phaseAngle
        fun_prop
      have hW : IsClosed (wall c.B c.A h (u.angle y)) := by
        have h := hclosed i.val i.property
        rwa [e] at h
      have hC := u.inwardTrace_continuous hh hy hW
      apply hC.comp hf.continuousOn
      intro t ht
      exact ⟨mem_univ _,show t.2 ∈ c.source h (.upper (u.angle y)) from e ▸ ht.2⟩
    · simp only [u.phasePlacement_still still hi]
      exact (hstill _ i.property hi).comp continuous_snd.continuousOn (fun _ h => h.2)
  allowed t ht := by
    constructor
    · intro i p hp q hq
      by_cases hi : u.owns i.val
      · obtain ⟨y,hy,e⟩ := hi
        simp only [u.phasePlacement_move still hy e]
        exact u.inwardTrace_rigid hh (show p ∈ c.source h (.upper (u.angle y)) from e ▸ hp)
          (show q ∈ c.source h (.upper (u.angle y)) from e ▸ hq)
      · simpa only [u.phasePlacement_still still hi] using h0.1 i p hp q hq
    · intro i j hr p hp
      obtain ⟨_,h⟩ := hR i.val j.val hr
      exact u.phaseHinge hh hu still hanchor h hp ht (h0.2 i j hr p hp)
  start _ _ _ := rfl
  finish _ _ _ := rfl
  contacts := by
    intro s hs' t ht hst i j p hp q hq he
    have hL : u.fan.L ≤ u.phaseAngle t := by
      rw [← u.phaseAngle_one]
      exact u.phaseAngle_decreasing ht.2
    have htime := u.phaseAngle_decreasing hst
    by_cases hi : u.owns i.val
    · obtain ⟨y,hy,e⟩ := hi
      simp only [u.phasePlacement_move still hy e] at he ⊢
      by_cases hj : u.owns j.val
      · obtain ⟨z,hz,f⟩ := hj
        simp only [u.phasePlacement_move still hz f] at he ⊢
        exact u.inwardTrace_pair_contacts hh hy hz (show p ∈ c.source h (.upper (u.angle y)) from e ▸ hp)
          (show q ∈ c.source h (.upper (u.angle z)) from f ▸ hq) hL htime he
      · simp only [u.phasePlacement_still still hj] at he ⊢
        exact u.inwardTrace_stationary_contacts hh hu hy hL htime
          (show p ∈ c.source h (.upper (u.angle y)) from e ▸ hp)
          (hs j.val j.property hj q hq) he
    · simp only [u.phasePlacement_still still hi] at he ⊢
      by_cases hj : u.owns j.val
      · obtain ⟨z,hz,f⟩ := hj
        simp only [u.phasePlacement_move still hz f] at he ⊢
        exact (u.inwardTrace_stationary_contacts hh hu hz hL htime
          (show q ∈ c.source h (.upper (u.angle z)) from f ▸ hq)
          (hs i.val i.property hi p hp) he.symm).symm
      · simp only [u.phasePlacement_still still hj] at he ⊢
        exact he

end Prismatoid.Wing

end

/-! ## PrismatoidBloomPetalPhase -/

/-!
Once its two fans are flat in the bottom plane, an ordinary
petal swings as one rigid block onto the base plane.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native Bloom

variable {c : Chart} (w : Plan c) {h x : ℝ} {i : FaceId}

/-- The lateral pieces in the petal rooted at the bottom normal
`n`. The current step concerns a petal without the lid. -/
inductive PetalMember (n : Point) : FaceId → Prop where
  | native : PetalMember n (.bottom n)
  | wing (u : Wing w) (y : ℝ) (hy : u.fan.takes y) (he : normal u.anchor = n) :
      PetalMember n (.upper (u.angle y))

theorem member_upper_iff {n : Point} (u : Wing w) {y : ℝ} (hy : u.fan.takes y) :
    w.PetalMember n (.upper (u.angle y)) ↔ normal u.anchor = n := by
  constructor
  · intro h
    generalize e : FaceId.upper (u.angle y) = i at h
    cases h with
    | native => cases e
    | wing v z hz he =>
      obtain ⟨rfl,_⟩ := upper_labels hy hz (FaceId.upper.inj e)
      exact he
  · exact .wing u y hy

theorem member_lateral {n : Point} (h : w.PetalMember n i) : i ≠ .base ∧ i ≠ .lid := by
  cases h <;> simp

theorem valid_side (hi : c.valid i) (hb : i ≠ .base) (ha : i ≠ .lid) :
    ∃ S, w.Side i S := by
  obtain ⟨S,hS,_⟩ := (w.coverage i).mp hi
  cases hS with
  | base => exact (hb rfl).elim
  | side i S h => exact ⟨_,h⟩
  | lid => exact (ha rfl).elim

theorem member_side {n : Point} {S : Patch} (hs : w.Side i S) (hn : w.PetalMember n i) :
    ∃ x ∈ c.t, normal x = n ∧ ∀ _hh : 0 < h, ∀ p ∈ S h, p ∈ c.B →
      Supports c.B x p := by
  cases hs with
  | home x hx =>
    have he : normal x = n := by cases hn; rfl
    exact ⟨x,hx,he,fun hh p hp hB => Native.base_contact hh hp hB⟩
  | fan u y hy =>
    have he := (w.member_upper_iff u hy).mp hn
    refine ⟨u.anchor,u.anchor_mem,he,fun _hh _p hp hB => ?_⟩
    rw [u.off_base _hh hy hp hB]
    exact u.base_vertex

theorem member_over_base {b : Point} (hh : 0 < h) (hx : Supports c.B x b)
    (hv : c.valid i) (hi : w.PetalMember (normal x) i) {p : Space}
    (hp : p ∈ c.source h i) (hB : w.placeMap h i p ∈ c.B) :
    proj x (w.placeMap h i p-b) = 0 := by
  obtain ⟨S,hS⟩ := w.valid_side hv (w.member_lateral hi).1 (w.member_lateral hi).2
  obtain ⟨a,ha,he,hP⟩ := w.member_side hS hi
  have hP' : w.placeMap h i p ∈ S h := by
    rw [← ((Tile.side i S hS).develop hh).2.2]
    exact mem_image_of_mem _ hp
  have hr := Wing.Supports.change_normal (hP hh _ hP' hB) he
  rw [proj_sub,(hx.2 _ hr.1).antisymm (hr.2 _ hx.1),sub_self]

theorem members_contact_same {n m : Point} {j : FaceId} {S T : Patch}
    (hh : 0 < h) (hi : w.PetalMember n i) (hj : w.PetalMember m j)
    (hS : w.Side i S) (hT : w.Side j T) {q : Point} (hp : q ∈ S h)
    (hq : q ∈ T h) (hB : q ∉ c.B) : n = m := by
  cases hS with
  | home x hx =>
    have hni : n = normal x := by cases hi; rfl
    cases hT with
    | home y hy =>
      have hnj : m = normal y := by cases hj; rfl
      by_contra! he
      exact hB (Native.separate hh hp hq (by simpa only [hni,hnj] using he)).1.1
    | fan v y hy =>
      have he := (w.member_upper_iff v hy).mp hj
      exact hni.trans ((v.home_contact hh hy hq hx hp hB).2.symm.trans he)
  | fan u x hx =>
    have he := (w.member_upper_iff u hx).mp hi
    cases hT with
    | home y hy =>
      have hm : m = normal y := by cases hj; rfl
      exact he.symm.trans ((u.home_contact hh hx hp hy hq hB).2.trans hm.symm)
    | fan v y hy =>
      have hm := (w.member_upper_iff v hy).mp hj
      have hEq : normal u.anchor = normal v.anchor := by
        by_cases e : u = v
        · rw [e]
        · exact (u.distinct_contact hh hx hp hy hq hB e).2.2
      exact he.symm.trans (hEq.trans hm)

def placePetalPhase (h x : ℝ) (b : Point) (still : FaceId → Space → Space)
    (t : ℝ) (i : FaceId) (p : Space) : Space := by
  classical
  exact if w.PetalMember (normal x) i then
    Bloom.swing h (score c.B c.A x) x t b (w.placeMap h i p) else still i p

def PetalStationary (h : ℝ) (i : FaceId) (q : Space) : Prop :=
  q ∈ hull c.B c.A h ∨
    (∃ n p, w.PetalMember n i ∧ p ∈ c.source h i ∧ q = lift 0 (w.placeMap h i p))

theorem petal_cross_contacts {b : Point} (hh : 0 < h) (hb : Supports c.B x b)
    (still : FaceId → Space → Space) {j : FaceId} (hi : w.PetalMember (normal x) i)
    (hj : ¬w.PetalMember (normal x) j) (hvi : c.valid i) (hvj : c.valid j)
    {p q : Space} (hp : p ∈ c.source h i) (hq : w.PetalStationary h j (still j q))
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t)
    (he : w.placePetalPhase h x b still t i p = w.placePetalPhase h x b still t j q) :
    w.placePetalPhase h x b still s i p = w.placePetalPhase h x b still s j q := by
  classical
  simp only [placePetalPhase,ite_eq_left hi,ite_eq_right hj] at he ⊢
  rcases ht.1.eq_or_lt with e | hpos
  · have e' : s = t := hst.antisymm (by rw [← e]; exact hs)
    rwa [e']
  have hfix : proj x (w.placeMap h i p-b) = 0 := by
    rcases ht.2.eq_or_lt with e | e
    · rw [e,swing_one] at he
      apply w.member_over_base hh hb hvi hi hp
      rcases hq with hK | ⟨n,q',hn,hq',eq⟩
      · rw [← he] at hK
        exact hull_on_base hh hK rfl
      · by_contra hB
        obtain ⟨S,hS⟩ := w.valid_side hvi (w.member_lateral hi).1 (w.member_lateral hi).2
        obtain ⟨T,hT⟩ := w.valid_side hvj (w.member_lateral hn).1 (w.member_lateral hn).2
        have hP : w.placeMap h i p ∈ S h := by
          rw [← ((Tile.side i S hS).develop hh).2.2]
          exact mem_image_of_mem _ hp
        have hQ : w.placeMap h i p ∈ T h := by
          have hE : w.placeMap h i p = w.placeMap h j q' := congrArg Prod.fst (he.trans eq)
          rw [hE,← ((Tile.side j T hT).develop hh).2.2]
          exact mem_image_of_mem _ hq'
        have he' := w.members_contact_same hh hi hn hS hT hP hQ hB
        exact hj (he'.symm ▸ hn)
    · obtain ⟨a,ha⟩ := c.upper_pt x
      rcases hq with hK | ⟨_,_,_,_,hQ⟩
      · exact swing_hull_contact hh ⟨hpos,e⟩ hb ha
          (by rw [score_eq hb ha,difference,proj_sub]) (he.symm ▸ hK)
      · exact swing_table_contact hh e (congrArg Prod.snd (he.trans hQ))
  rw [swing_axis_constant hfix]
  rwa [swing_axis_constant hfix] at he

theorem member_bottom_iff {m n : Point} : w.PetalMember n (.bottom m) ↔ m = n := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .native

theorem petalPhase_hinge {b : Point} (hh : 0 < h) (hb : Supports c.B x b)
    (still : FaceId → Space → Space) {j : FaceId} {T : Patch}
    (hedge : w.Retain j i T) (hroot : ¬w.PetalMember (normal x) w.socket)
    (hbase : ∀ p ∈ c.source h .base, still .base p = p)
    {p : Space} (hp : p ∈ c.source h i ∩ c.source h j)
    (t : ℝ)
    (h0 : w.placePetalPhase h x b still 0 i p = w.placePetalPhase h x b still 0 j p) :
    w.placePetalPhase h x b still t i p = w.placePetalPhase h x b still t j p := by
  classical
  by_cases hi : w.PetalMember (normal x) i
  · by_cases hj : w.PetalMember (normal x) j
    · simp only [placePetalPhase,ite_eq_left hi,ite_eq_left hj]
      exact congrArg (Bloom.swing h (score c.B c.A x) x t b) ((hedge.incidence hh).2.1 ⟨hp.2,hp.1⟩).symm
    · exfalso
      cases hedge with
      | bottom _ _ => exact (w.member_lateral hi).1 rfl
      | start _ y hy _ => exact hj (w.member_upper_iff _ hy |>.mpr (w.member_bottom_iff.mp hi))
      | next _ _ _ hf => exact hj (w.member_upper_iff _ hf.next |>.mpr (w.member_upper_iff _ hf.prev |>.mp hi))
      | cap => exact hroot hi
  · by_cases hj : w.PetalMember (normal x) j
    · cases hedge with
      | bottom y hy =>
        simp only [placePetalPhase,ite_eq_right hi,ite_eq_left hj]
        rw [hbase p hp.1]
        have ef := ((w.base_seam hh hy).2.1 ⟨hp.2,hp.1⟩)
        rw [w.place_base] at ef
        have er := (layer_mem.mp hp.1).2
        have hp' : p.1 ∈ c.B := (layer_mem.mp hp.1).1
        have hproj := w.member_over_base (i := .bottom (normal y)) hh hb ⟨y,hy,rfl⟩
          hj hp.2 (ef.symm ▸ hp')
        rw [swing_axis_constant hproj,ef]
        exact Prod.ext rfl er
      | start _ _ hy _ => exact (hi (w.member_bottom_iff.mpr (w.member_upper_iff _ hy |>.mp hj))).elim
      | next _ _ _ hf =>
        exact (hi (w.member_upper_iff _ hf.prev |>.mpr (w.member_upper_iff _ hf.next |>.mp hj))).elim
      | cap => exact ((w.member_lateral hj).2 rfl).elim
    · simpa only [placePetalPhase,ite_eq_right hi,ite_eq_right hj] using h0

def petalPhase {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    {b : Point} (hh : 0 < h) (hb : Supports c.B x b)
    (still : FaceId → Space → Space)
    (hvalid : ∀ i, valid i → c.valid i)
    (hR : ∀ i j, R i j → w.parent i j)
    (hroot : ¬w.PetalMember (normal x) w.socket)
    (hbase : ∀ p ∈ c.source h .base, still .base p = p)
    (hC : ∀ i, valid i → ¬w.PetalMember (normal x) i → ContinuousOn (still i) (c.source h i))
    (hs : ∀ i, valid i → ¬w.PetalMember (normal x) i → ∀ p ∈ c.source h i,
      w.PetalStationary h i (still i p))
    (h0 : admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val) (fun i => w.placePetalPhase h x b still 0 i.val)) :
    MotionBetween (fun i : Subtype valid => c.source h i.val)
      (admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val))
        (fun i => w.placePetalPhase h x b still 0 i.val)
        (fun i => w.placePetalPhase h x b still 1 i.val) := by
  classical
  refine ⟨fun t i => w.placePetalPhase h x b still t i.val,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : w.PetalMember (normal x) i.val
    · simp only [placePetalPhase,ite_eq_left hi]
      exact ((swing_continuous hh).comp
        (continuous_fst.prodMk (((w.develops hh (hvalid i.val i.property)).1.continuous_point).comp
          continuous_snd))).continuousOn
    · simp only [placePetalPhase,ite_eq_right hi]
      exact (hC _ i.property hi).comp continuous_snd.continuousOn (fun _ h => h.2)
  · intro t ht
    constructor
    · intro i p hp q hq
      by_cases hi : w.PetalMember (normal x) i.val
      · simp only [placePetalPhase,ite_eq_left hi]
        rw [swing_rigid hh ht]
        exact (w.develops hh (hvalid i.val i.property)).2.1 _ hp _ hq
      · simpa only [placePetalPhase,ite_eq_right hi] using h0.1 i p hp q hq
    · intro i j hR' p hp
      obtain ⟨_,e⟩ := hR _ _ hR'
      exact w.petalPhase_hinge hh hb still e hroot hbase hp t (h0.2 _ _ hR' p hp)
  · intro i p hp; rfl
  · intro i p hp; rfl
  · intro s hs' t ht hst i j p hp q hq he
    by_cases hi : w.PetalMember (normal x) i.val
    · by_cases hj : w.PetalMember (normal x) j.val
      · simp only [placePetalPhase,ite_eq_left hi,ite_eq_left hj] at he ⊢
        have e := swing_rigid (b := b) (g := score c.B c.A x) (x := x)
          hh ht (w.placeMap h i.val p) (w.placeMap h j.val q)
        rw [he,sub_self,show square 0 = 0 by simp [square,FanMotion.sq]] at e
        rw [sub_eq_zero.mp (sq_zero.mp e.symm)]
      · exact w.petal_cross_contacts hh hb still hi hj (hvalid _ i.property) (hvalid _ j.property)
          hp (hs _ j.property hj q hq) hs'.1 ht hst he
    · by_cases hj : w.PetalMember (normal x) j.val
      · exact (w.petal_cross_contacts hh hb still hj hi (hvalid _ j.property) (hvalid _ i.property)
          hq (hs _ i.property hi p hp) hs'.1 ht hst he.symm).symm
      · simp only [placePetalPhase,ite_eq_right hi,ite_eq_right hj] at he ⊢
        exact he

end Prismatoid.Plan

end

/-! ## PrismatoidBloomOuter -/

/-!
Ordering the ordinary petals. In each step the base and the remaining
solid stay at their original positions. The only stationary pieces
away from the solid are the completed petals on the table and, while
working on one petal, its already flattened fan.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events FanChain Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w)

theorem anchor_leading (h : u.leads) : u.anchor = 0 := by
  simp [anchor,h.2,h.1.1]

theorem same_side_same_anchor {v : Wing w} (hs : u.revSide = v.revSide)
    (hn : normal u.anchor = normal v.anchor) : u = v := by
  have hA : u.anchor = v.anchor := by
    rcases Plan.bottom_labels u.anchor_mem v.anchor_mem hn with eq | ⟨eq,eq'⟩ | ⟨eq,eq'⟩
    · exact eq
    · cases h : u.revSide
      · have hv : v.revSide = false := hs.symm.trans h
        have R := v.o.stop
        have L := v.o.gap.order
        simp only [anchor,hv,Bool.false_eq_true,ite_false] at eq'
        linarith
      · have hL := u.o.start
        have hR := u.o.gap.order
        simp only [anchor,h,ite_true] at eq
        linarith
    · cases h : u.revSide
      · have R := u.o.stop
        have L := u.o.gap.order
        simp only [anchor,h,Bool.false_eq_true,ite_false] at eq
        linarith
      · have hv : v.revSide = true := hs.symm.trans h
        have hL := v.o.start
        have hR := v.o.gap.order
        simp only [anchor,hv,ite_true] at eq'
        linarith
  have ho : u.o = v.o := by
    cases h : u.revSide
    · have hv : v.revSide = false := hs.symm.trans h
      have e : u.o.L = v.o.L := by
        simpa only [anchor,h,hv,Bool.false_eq_true,ite_false] using hA
      let t := (u.o.L+min u.o.R v.o.R)/2
      have ht : u.o.L < min u.o.R v.o.R := lt_min u.o.gap.order (e.symm ▸ v.o.gap.order)
      apply u.o.unique v.o (x := t)
      · exact ⟨by unfold t; linarith,by unfold t; linarith [min_le_left u.o.R v.o.R]⟩
      · exact ⟨by unfold t; linarith,by unfold t; linarith [min_le_right u.o.R v.o.R]⟩
    · have hv : v.revSide = true := hs.symm.trans h
      have e : u.o.R = v.o.R := by simpa only [anchor,h,hv,ite_true] using hA
      let t := (max u.o.L v.o.L+u.o.R)/2
      have ht : max u.o.L v.o.L < u.o.R := max_lt u.o.gap.order (e.symm ▸ v.o.gap.order)
      apply u.o.unique v.o (x := t)
      · exact ⟨by unfold t; linarith [le_max_left u.o.L v.o.L],by unfold t; linarith⟩
      · exact ⟨by unfold t; linarith [le_max_right u.o.L v.o.L],by unfold t; linarith⟩
  cases u
  cases v
  cases ho
  cases hs
  rfl

end Prismatoid.Wing

namespace Prismatoid.Plan

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native Bloom

variable {c : Chart} (w : Plan c) {h x : ℝ}

theorem finite_anchored (n : Point) : Set.Finite {u : Wing w | normal u.anchor = n} := by
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun u : {u : Wing w | normal u.anchor = n} => u.val.revSide)
  intro u v e
  exact Subtype.ext (u.val.same_side_same_anchor e (u.property.trans v.property.symm))

theorem member_unique {n m : Point} {i : FaceId} (hn : w.PetalMember n i)
    (hm : w.PetalMember m i) : n = m := by
  cases hn with
  | native => exact (w.member_bottom_iff.mp hm)
  | wing u y hy he => exact he.symm.trans (w.member_upper_iff u hy |>.mp hm)

theorem socket_not_other {n : Point} (hn : n ≠ normal 0) : ¬w.PetalMember n w.socket := by
  intro h
  unfold socket at h
  split at h
  · rename_i hpos
    generalize e : FaceId.upper w.η = i at h
    cases h with
    | native => cases e
    | wing u y hy he =>
      have hL := u.anchor_leading (u.of_hinge hpos hy (FaceId.upper.inj e).symm)
      rw [hL] at he
      exact hn he.symm
  · exact hn (w.member_bottom_iff.mp h).symm

def settled (h : ℝ) (S : Finset Point) (i : FaceId) (p : Space) : Space := by
  classical
  exact if ∃ n ∈ S, w.PetalMember n i then lift 0 (w.placeMap h i p) else p

def preparing (h x : ℝ) (b : Point) (S : Finset Point) (D : Finset (Wing w)) (i : FaceId)
    (p : Space) : Space := by
  classical
  exact if ∃ u ∈ D, u.owns i then
    onPlane h (score c.B c.A x) x b (w.placeMap h i p) else w.settled h S i p

abbrev FaceMotion (h : ℝ) (valid : FaceId → Prop) (R : FaceId → FaceId → Prop)
    (a b : FaceId → Space → Space) :=
  MotionBetween (fun i : Subtype valid => c.source h i.val) (admissible
    (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val))
    (fun i => a i.val) (fun i => b i.val)

theorem settled_base (S : Finset Point) (p : Space) : w.settled h S .base p = p := by
  classical
  unfold settled
  rw [ite_eq_right]
  exact fun ⟨n,_,h⟩ => (w.member_lateral h).1 rfl

theorem preparing_base (x : ℝ) (b : Point) (S : Finset Point) (D : Finset (Wing w)) (p : Space) :
    w.preparing h x b S D .base p = p := by
  classical
  unfold preparing
  rw [ite_eq_right,w.settled_base]
  rintro ⟨u,_,z,_,e⟩
  cases e

theorem preparing_anchor (x : ℝ) (b : Point) (S : Finset Point) (D : Finset (Wing w))
    (hn : normal x ∉ S) (p : Space) :
    w.preparing h x b S D (.bottom (normal x)) p = p := by
  classical
  unfold preparing settled
  have h₁ : ¬∃ u ∈ D, u.owns (.bottom (normal x)) := by
    rintro ⟨u,_,z,_,e⟩
    cases e
  have h₂ : ¬∃ n ∈ S, w.PetalMember n (.bottom (normal x)) := by
    rintro ⟨n,hn',h⟩
    exact hn ((w.member_bottom_iff.mp h).symm ▸ hn')
  rw [ite_eq_right h₁,ite_eq_right h₂]

theorem prepared_fan (u : Wing w) {i : FaceId} {y : ℝ} {b : Point}
    (hy : u.fan.takes y) (hi : i = .upper (u.angle y)) (he : normal u.anchor = normal x)
    (hb : Supports c.B x b) (p : Space) :
    u.swingInward h u.fan.L y p = onPlane h (score c.B c.A x) x b (w.placeMap h i p) := by
  rw [hi,u.swingInward_at_anchor hy,same_normal_score c.B c.A he,onPlane_same_normal h _ he]
  have hB := Wing.Supports.change_normal u.base_vertex he
  exact onPlane_change_pivot h _ _ _ _ _ ((hb.2 _ hB.1).antisymm (hB.2 _ hb.1))

theorem preparing_continuous (hh : 0 < h) {b : Point} (S : Finset Point) (D : Finset (Wing w))
    (hi : c.valid i) : Continuous (w.preparing h x b S D i) := by
  classical
  change Continuous (fun p => if ∃ u ∈ D, u.owns i then
    onPlane h (score c.B c.A x) x b (w.placeMap h i p) else w.settled h S i p)
  by_cases hd : ∃ u ∈ D, u.owns i
  · simp only [ite_eq_left hd]
    exact ((onPlane_affine _ _ _ _).comp (w.develops hh hi).1).continuous_space
  · by_cases hs : ∃ n ∈ S, w.PetalMember n i
    · simp only [settled,ite_eq_right hd,ite_eq_left hs]
      exact ((lift_aff 0).comp (w.develops hh hi).1).continuous_space
    · simp only [settled,ite_eq_right hd,ite_eq_right hs]
      exact continuous_id

theorem preparing_empty (h x : ℝ) (b : Point) (S : Finset Point) :
    w.preparing h x b S ∅ = w.settled h S := by
  classical
  funext i p
  simp [preparing]

theorem preparing_stationary {u : Wing w} {b : Point} (hh : 0 < h) (hb : Supports c.B x b)
    (S : Finset Point) (D : Finset (Wing w)) (hS : normal 0 ∉ S)
    (hNo : ∀ v ∈ D, ¬v.leads) (hD : ∀ v ∈ D, normal v.anchor = normal x)
    (hU : normal u.anchor = normal x) (hu : u ∉ D) (hi : ¬u.owns i) (hvalid : c.valid i)
    {p : Space} (hp : p ∈ c.source h i) (hK : p ∈ hull c.B c.A h) :
    u.StationaryPoint h (w.preparing h x b S D i p) := by
  classical
  by_cases hd : ∃ v ∈ D, v.owns i
  · obtain ⟨v,hv,⟨y,hy,e⟩⟩ := hd
    have hneq : u ≠ v := fun e => hu (e.symm ▸ hv)
    have hnear : normal u.anchor = normal v.anchor := hU.trans (hD v hv).symm
    have hs : u.revSide ≠ v.revSide := fun e => hneq (u.same_side_same_anchor e hnear)
    have hnv : ¬v.leads := hNo v hv
    have e' := w.prepared_fan v hy e (hD v hv) hb (h := h) p
    rw [preparing,ite_eq_left ⟨v,hv,y,hy,e⟩,← e']
    exact Or.inr (Or.inr ⟨v,y,p,hnv,hs,hnear,hy,show p ∈ c.source h (.upper (v.angle y)) from e ▸ hp,rfl⟩)
  · rw [preparing,ite_eq_right hd]
    by_cases e : ∃ n ∈ S, w.PetalMember n i
    · rw [settled,ite_eq_left e]
      apply Or.inr
      apply Or.inl
      refine ⟨_,?_,rfl⟩
      obtain ⟨n,hn,hmem⟩ := e
      cases hmem with
      | native =>
        obtain ⟨y,hy,he⟩ := hvalid
        have hF := (Tile.side (w := w) (.bottom (normal y)) _ (Side.home y hy)).develop hh
        exact Or.inr (Or.inl ⟨y,hy,by
          rw [← hF.2.2,he]
          exact mem_image_of_mem _ hp⟩)
      | wing v y hy he =>
        have hnv : ¬v.leads := fun h => hS (he.symm.trans (congrArg normal (v.anchor_leading h)) ▸ hn)
        have hneq : u ≠ v := fun e => hi ((u.phase_owner_of_upper hy).mpr e)
        refine Or.inr (Or.inr ⟨v,y,hneq,fun h => hnv h.1,hy,?_⟩)
        rw [← v.world_image hh hy,← w.place_upper h v hy]
        exact mem_image_of_mem _ hp
    · rw [settled,ite_eq_right e]
      exact Or.inl hK

theorem preparing_one_fan {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    [DecidableEq (Wing w)]
    {u : Wing w} {b : Point} (hh : 0 < h) (hb : Supports c.B x b)
    (S : Finset Point) (D : Finset (Wing w)) (hS : normal 0 ∉ S) (hNotDone : normal x ∉ S)
    (hNo : ∀ v ∈ D, ¬v.leads) (hD : ∀ v ∈ D, normal v.anchor = normal x)
    (hU : normal u.anchor = normal x) (hu : u ∉ D) (hnl : ¬u.leads)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hReady : admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val) (fun i => w.preparing h x b S D i.val)) :
    Nonempty (FaceMotion (c := c) h valid R (w.preparing h x b S D) (w.preparing h x b S (insert u D))) := by
  classical
  let old := w.preparing h x b S D
  have hInit (i : FaceId) (p : Space) : u.phasePlacement old h 0 i p = old i p := by
    by_cases hi : u.owns i
    · obtain ⟨y,hy,rfl⟩ := hi
      have hD' : ¬∃ v ∈ D, v.owns (.upper (u.angle y)) := by
        rintro ⟨v,hv,hOwn⟩
        exact hu ((v.phase_owner_of_upper hy).mp hOwn ▸ hv)
      have hS' : ¬∃ n ∈ S, w.PetalMember n (.upper (u.angle y)) := by
        rintro ⟨n,hn,h⟩
        exact hNotDone (w.member_unique h (.wing u y hy hU) ▸ hn)
      rw [u.phasePlacement_initial old ⟨y,hy,rfl⟩]
      simp only [old,preparing,settled,ite_eq_right hD',ite_eq_right hS']
    · exact u.phasePlacement_still old hi 0 p
  have hEnd (i : FaceId) (p : Space) :
      u.phasePlacement old h 1 i p = w.preparing h x b S (insert u D) i p := by
    by_cases hi : u.owns i
    · obtain ⟨y,hy,e⟩ := hi
      rw [u.phasePlacement_final old hy e,preparing,ite_eq_left ⟨u,Finset.mem_insert_self _ _,y,hy,e⟩]
      rw [e,← u.swingInward_at_anchor (p := p) hy,← e]
      exact w.prepared_fan u hy e hU hb p
    · have hstep : (∃ v ∈ insert u D, v.owns i) ↔ ∃ v ∈ D, v.owns i := by
        constructor
        · rintro ⟨v,hv,h⟩
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact (hi h).elim
          · exact ⟨v,hv,h⟩
        · rintro ⟨v,hv,h⟩
          exact ⟨v,Finset.mem_insert_of_mem hv,h⟩
      rw [u.phasePlacement_still old hi]
      unfold old preparing
      simp only [hstep]
  have h0 : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
      (fun i => u.phasePlacement old h 0 i.val) :=
    admissible_congr hReady (fun i _ _ => (hInit i.val _).symm)
  have hAnchor : ∀ p ∈ c.source h (.bottom (normal u.anchor)), old (.bottom (normal u.anchor)) p = p :=
    fun p _ => by rw [hU]; exact w.preparing_anchor x b S D hNotDone p
  let m := u.fanPhase old hh hnl hR hclosed
    (fun i hi _ => (w.preparing_continuous hh S D (hV i hi)).continuousOn)
    (fun i hi h' p hp => w.preparing_stationary hh hb S D hS hNo hD hU hu h' (hV i hi) hp (hin i hi hp))
    hAnchor h0
  exact ⟨m.retarget (fun i p _ => hInit i.val p) (fun i p _ => hEnd i.val p)⟩

theorem preparing_all_fans {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    {b : Point} (hh : 0 < h) (hb : Supports c.B x b) (S : Finset Point) (D : Finset (Wing w))
    (hS : normal 0 ∉ S) (hn : normal x ∉ S) (hNo : ∀ v ∈ D, ¬v.leads)
    (hD : ∀ v ∈ D, normal v.anchor = normal x) (hV : ∀ i, valid i → c.valid i)
    (hR : ∀ i j, R i j → w.parent i j) (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hReady : admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val) (fun i => w.settled h S i.val)) :
    Nonempty (FaceMotion (c := c) h valid R (w.settled h S) (w.preparing h x b S D)) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have cont (i : Subtype valid) : ContinuousOn (w.settled h S i.val) (c.source h i.val) := by
      rw [← w.preparing_empty h x b S]
      exact (w.preparing_continuous hh (b := b) (x := x) S ∅ (hV _ i.property)).continuousOn
    let m := MotionBetween.constant hReady cont
    exact ⟨m.retarget (fun _ _ _ => rfl) (fun _ _ _ => by simp [preparing])⟩
  | insert u D hu ih =>
    have hD' (v) (hv : v ∈ D) : normal v.anchor = normal x := hD v (Finset.mem_insert_of_mem hv)
    have hNo' (v) (hv : v ∈ D) : ¬v.leads := hNo v (Finset.mem_insert_of_mem hv)
    obtain ⟨m⟩ := ih hNo' hD'
    obtain ⟨m'⟩ := w.preparing_one_fan hh hb S D hS hn hNo' hD' (hD u (Finset.mem_insert_self _ _))
      hu (hNo u (Finset.mem_insert_self _ _)) hV hR hclosed hin m.finish_admissible
    exact ⟨m.concatenate m' (fun i => hclosed _ i.property)⟩

theorem settling_petal {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    {b : Point} (hh : 0 < h) (hb : Supports c.B x b) (hx : x ∈ c.t) (S : Finset Point)
    (hS : normal 0 ∉ S) (hn : normal x ∉ S) (hN : normal x ≠ normal 0)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hReady : admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val) (fun i => w.settled h S i.val)) :
    Nonempty (FaceMotion (c := c) h valid R (w.settled h S) (w.settled h (insert (normal x) S))) := by
  classical
  let D := (w.finite_anchored (normal x)).toFinset
  have hD (u : Wing w) : u ∈ D ↔ normal u.anchor = normal x :=
    (w.finite_anchored (normal x)).mem_toFinset
  have hNo (u) (hu : u ∈ D) : ¬u.leads :=
    fun e => hN (((hD u).mp hu).symm.trans (congrArg normal (u.anchor_leading e)))
  obtain ⟨m⟩ := w.preparing_all_fans hh hb S D hS hn hNo (fun u e => (hD u).mp e) hV hR hclosed hin hReady
  have hInit (i : FaceId) (p : Space) (hp : p ∈ c.source h i) :
      w.placePetalPhase h x b (w.settled h S) 0 i p = w.preparing h x b S D i p := by
    by_cases hi : w.PetalMember (normal x) i
    · simp only [placePetalPhase,ite_eq_left hi,swing_zero]
      cases hi with
      | native =>
        have hD' : ¬∃ u ∈ D, u.owns (.bottom (normal x)) := by
          rintro ⟨u,_,y,_,e⟩
          cases e
        simp only [preparing,ite_eq_right hD']
        have he : w.settled h S (.bottom (normal x)) p = p := by
          rw [← w.preparing_empty h x b S]
          exact w.preparing_anchor x b S ∅ hn p
        rw [he]
        rw [w.place_bottom h hx]
        exact native_inverse hh hb (c.source_bottom h hx ▸ hp)
      | wing u y hy he =>
        have hw : ∃ v ∈ D, v.owns (.upper (u.angle y)) :=
          ⟨u,(hD u).mpr he,y,hy,rfl⟩
        simp only [preparing,ite_eq_left hw]
    · have hD' : ¬∃ u ∈ D, u.owns i := by
        rintro ⟨u,hu,y,hy,rfl⟩
        exact hi (.wing u y hy ((hD u).mp hu))
      simp only [placePetalPhase,preparing,ite_eq_right hi,ite_eq_right hD']
  have hEnd (i : FaceId) (p : Space) :
      w.placePetalPhase h x b (w.settled h S) 1 i p = w.settled h (insert (normal x) S) i p := by
    by_cases hi : w.PetalMember (normal x) i
    · have he : ∃ n ∈ insert (normal x) S, w.PetalMember n i :=
        ⟨_,Finset.mem_insert_self _ _,hi⟩
      simp only [placePetalPhase,settled,ite_eq_left hi,swing_one,ite_eq_left he]
    · have hE : (∃ n ∈ insert (normal x) S, w.PetalMember n i) ↔ ∃ n ∈ S, w.PetalMember n i := by
        constructor
        · rintro ⟨n,hn,h⟩
          rcases Finset.mem_insert.mp hn with e | e
          · exact (hi (e ▸ h)).elim
          · exact ⟨n,e,h⟩
        · rintro ⟨n,hn,h⟩
          exact ⟨n,Finset.mem_insert_of_mem hn,h⟩
      simp only [placePetalPhase,settled,ite_eq_right hi,hE]
  have had := admissible_congr m.finish_admissible (fun i p hp => (hInit i.val p hp).symm)
  let m' := w.petalPhase hh hb (w.settled h S) hV hR (w.socket_not_other hN)
    (fun p _ => w.settled_base S p)
    (fun i hv _ => by
      rw [← w.preparing_empty h x b S]
      exact (w.preparing_continuous hh (x := x) (b := b) S ∅ (hV i hv)).continuousOn)
    (fun i hv hi p hp => by
      unfold settled
      split
      · rename_i e
        obtain ⟨n,_,h⟩ := e
        exact Or.inr ⟨n,p,h,hp,rfl⟩
      · exact Or.inl (hin i hv hp)) had
  let m'' := m'.retarget (fun i p hp => hInit i.val p hp) (fun i p _ => hEnd i.val p)
  exact ⟨m.concatenate m'' (fun i => hclosed _ i.property)⟩

theorem settling_petals {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hh : 0 < h) (S : Finset Point) (hS : normal 0 ∉ S)
    (hNormal : ∀ n ∈ S, ∃ x ∈ c.t, normal x = n)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h) :
    Nonempty (FaceMotion (c := c) h valid R (fun _ => id) (w.settled h S)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let m : FaceMotion (c := c) h valid R (fun _ => id) (fun _ => id) :=
      MotionBetween.constant ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
        (fun _ => continuous_id.continuousOn)
    exact ⟨m.retarget (fun _ _ _ => rfl) (fun _ _ _ => by simp [settled])⟩
  | insert n S hn ih =>
    have hS' : normal 0 ∉ S := fun e => hS (Finset.mem_insert_of_mem e)
    obtain ⟨m⟩ := ih hS' (fun n e => hNormal n (Finset.mem_insert_of_mem e))
    obtain ⟨x,hx,rfl⟩ := hNormal n (Finset.mem_insert_self _ _)
    obtain ⟨b,hb⟩ := c.base_pt x
    have hN : normal x ≠ normal 0 := fun e => hS (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨m'⟩ := w.settling_petal hh hb hx S hS' hn hN hV hR hclosed hin m.finish_admissible
    exact ⟨m.concatenate m' (fun i => hclosed _ i.property)⟩

end Prismatoid.Plan

end

/-! ## PrismatoidBloomRootRoll -/

/-!
In the first roll the entire table patch moves from the base
plane to the root plane, in coordinates attached to the solid.
The backward fan can already occupy the root plane. The axis
test uses the original body in the open step and the flat petal
contacts at landing.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native

variable {h g x : ℝ} {b p : Point}

/-- A swinging plane meets its original inclined plane along
the hinge until the return to that plane is complete. -/
theorem swing_contacts_inclined (hh : 0 < h) {t : ℝ} (ht : 0 < t)
    (he : proj x ((swing h g x t b p).1-b) = g*((swing h g x t b p).2/h)) :
    proj x (p-b) = 0 := by
  let d := (1-t)*h
  let v := (1-t)*g+t
  let r := proj x (p-b)
  have hN : H d v ≠ 0 := by
    by_cases ht' : t = 1
    · simp [d,v,ht',H]
    · exact (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht')) hh.ne')) (sq_nonneg _))).ne'
  change proj x (b + frame x (v/H d v*r) (tangent x (p-b))-b) = g*(d/H d v*r/h) at he
  simp only [add_sub_cancel_left,frame_proj,sub_self,cos_zero,sin_zero,mul_one,mul_zero,add_zero] at he
  have h₁ := congrArg (fun q => q * H d v * h) he
  field_simp at h₁
  have h₂ : t*r*h = 0 := by
    unfold d v at h₁
    linear_combination h₁
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hh.ne')).resolve_left ht.ne'

end Prismatoid.Bloom

namespace Prismatoid.Plan

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native Bloom

variable {c : Chart} (w : Plan c) {h x : ℝ} {b : Point}

def rootRollPlace (h x : ℝ) (b : Point) (ready : FaceId → Prop)
    (still : FaceId → Space → Space) (t : ℝ) (i : FaceId) (p : Space) : Space := by
  classical
  exact if ready i then Bloom.swing h (score c.B c.A x) x (1-t) b (w.placeMap h i p) else still i p

theorem root_roll_contacts (hh : 0 < h) {a : Point} (hb : Supports c.B x b) (ha : Supports c.A x a)
    {valid : FaceId → Prop} (ready : FaceId → Prop) (still : FaceId → Space → Space)
    (hs : ∀ i, valid i → ¬ready i → ∀ p ∈ c.source h i,
      still i p ∈ hull c.B c.A h ∨ proj x ((still i p).1-b) = score c.B c.A x*((still i p).2/h))
    (hland : ∀ i j, valid i → valid j → ready i → ¬ready j →
      ∀ p ∈ c.source h i, ∀ q ∈ c.source h j,
      onPlane h (score c.B c.A x) x b (w.placeMap h i p) = still j q →
      proj x (w.placeMap h i p-b) = 0) :
    Spec.ContactsDecrease (P := fun i : Subtype valid => c.source h i.val)
      (fun t i => w.rootRollPlace h x b ready still t i.val) := by
  classical
  intro s hs' t ht hst i j p hp q hq he
  rcases ht.1.eq_or_lt with e | hpos
  · have e' : s = t := hst.antisymm (by rw [← e]; exact hs'.1)
    rwa [e']
  have cross {i j : Subtype valid} {p q : Space} (hi : ready i.val) (hj : ¬ready j.val)
      (hp : p ∈ c.source h i.val) (hq : q ∈ c.source h j.val)
      (he : w.rootRollPlace h x b ready still t i.val p = w.rootRollPlace h x b ready still t j.val q) :
      w.rootRollPlace h x b ready still s i.val p = w.rootRollPlace h x b ready still s j.val q := by
    simp only [rootRollPlace,ite_eq_left hi,ite_eq_right hj] at he ⊢
    have hfix : proj x (w.placeMap h i.val p-b) = 0 := by
      rcases ht.2.eq_or_lt with e | e
      · rw [e,sub_self,swing_zero] at he
        exact hland _ _ i.property j.property hi hj _ hp _ hq he
      · rcases hs j.val j.property hj q hq with hK | hplane
        · exact swing_hull_contact hh ⟨sub_pos.mpr e,by linarith⟩ hb ha
            (by rw [score_eq hb ha,difference,proj_sub]) (he.symm ▸ hK)
        · exact swing_contacts_inclined hh (sub_pos.mpr e) (he.symm ▸ hplane)
    rw [swing_axis_constant hfix]
    rwa [swing_axis_constant hfix] at he
  by_cases hi : ready i.val
  · by_cases hj : ready j.val
    · simp only [rootRollPlace,ite_eq_left hi,ite_eq_left hj] at he ⊢
      have e := swing_rigid (x := x) (g := score c.B c.A x) (b := b) hh
        (t := 1-t) ⟨sub_nonneg.mpr ht.2,by linarith⟩ (w.placeMap h i.val p) (w.placeMap h j.val q)
      rw [he,sub_self,show square 0 = 0 by simp [square,FanMotion.sq]] at e
      rw [sub_eq_zero.mp (sq_zero.mp e.symm)]
    · exact cross hi hj hp hq he
  · by_cases hj : ready j.val
    · exact (cross hj hi hq hp he.symm).symm
    · simpa only [rootRollPlace,ite_eq_right hi,ite_eq_right hj] using he

def rootRoll {a : Point} (hh : 0 < h) (hb : Supports c.B x b) (ha : Supports c.A x a)
    {valid : FaceId → Prop} {R : FaceId → FaceId → Prop} (ready : FaceId → Prop)
    (still : FaceId → Space → Space)
    (hV : ∀ i, valid i → c.valid i)
    (hC : ∀ i, valid i → ¬ready i → ContinuousOn (still i) (c.source h i))
    (hs : ∀ i, valid i → ¬ready i → ∀ p ∈ c.source h i,
      still i p ∈ hull c.B c.A h ∨ proj x ((still i p).1-b) = score c.B c.A x*((still i p).2/h))
    (hland : ∀ i j, valid i → valid j → ready i → ¬ready j →
      ∀ p ∈ c.source h i, ∀ q ∈ c.source h j,
      onPlane h (score c.B c.A x) x b (w.placeMap h i p) = still j q →
      proj x (w.placeMap h i p-b) = 0)
    (hF : ∀ i j, R i j → EqOn (w.placeMap h i) (w.placeMap h j) (c.source h i ∩ c.source h j))
    (haxis : ∀ i j, R i j → ready i → ¬ready j → ∀ p ∈ c.source h i ∩ c.source h j,
      proj x (w.placeMap h i p-b) = 0)
    (haxis' : ∀ i j, R i j → ¬ready i → ready j → ∀ p ∈ c.source h i ∩ c.source h j,
      proj x (w.placeMap h j p-b) = 0)
    (h0 : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
      (fun i => w.rootRollPlace h x b ready still 0 i.val)) :
    MotionBetween (fun i : Subtype valid => c.source h i.val)
      (admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val))
      (fun i => w.rootRollPlace h x b ready still 0 i.val) (fun i => w.rootRollPlace h x b ready still 1 i.val) :=
  { position := fun t i => w.rootRollPlace h x b ready still t i.val
    continuous := by
      classical
      intro i
      by_cases hi : ready i.val
      · simp only [rootRollPlace,ite_eq_left hi]
        have ht : Continuous (fun z : ℝ × Space => 1-z.1) := by fun_prop
        have hf := (w.develops hh (hV _ i.property)).1.continuous_point
        exact ((swing_continuous hh).comp (ht.prodMk (hf.comp continuous_snd))).continuousOn
      · simp only [rootRollPlace,ite_eq_right hi]
        exact (hC _ i.property hi).comp continuous_snd.continuousOn (fun _ h => h.2)
    allowed := by
      classical
      intro t ht
      constructor
      · intro i p hp q hq
        by_cases hi : ready i.val
        · simp only [rootRollPlace,ite_eq_left hi]
          rw [swing_rigid hh (t := 1-t) ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩]
          exact (w.develops hh (hV _ i.property)).2.1 _ hp _ hq
        · simpa only [rootRollPlace,ite_eq_right hi] using h0.1 i p hp q hq
      · intro i j hr p hp
        have hI := h0.2 i j hr p hp
        by_cases hi : ready i.val
        · by_cases hj : ready j.val
          · simp only [rootRollPlace,ite_eq_left hi,ite_eq_left hj,hF _ _ hr hp]
          · simp only [rootRollPlace,ite_eq_left hi,ite_eq_right hj,
              swing_axis_constant (haxis _ _ hr hi hj p hp)] at hI ⊢
            exact hI
        · by_cases hj : ready j.val
          · simp only [rootRollPlace,ite_eq_right hi,ite_eq_left hj,
              swing_axis_constant (haxis' _ _ hr hi hj p hp)] at hI ⊢
            exact hI
          · simpa only [rootRollPlace,ite_eq_right hi,ite_eq_right hj] using hI
    start := fun _ _ _ => rfl
    finish := fun _ _ _ => rfl
    contacts := root_roll_contacts w hh hb ha ready still hs hland }

end Prismatoid.Plan

end

/-! ## PrismatoidBloomRoot -/

/-!
Attach the completed outer petals to the rolling table and bring
the root face down. The only retained edge between the two
blocks at this stage is the base edge of the root.
-/

noncomputable section

namespace Prismatoid.Plan

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events FanChain Native Bloom

variable {c : Chart} (w : Plan c) {h : ℝ}

def otherNormals (c : Chart) : Finset Point := by
  classical
  exact (c.t.image normal).erase (normal 0)

theorem mem_otherNormals {n : Point} :
    n ∈ otherNormals c ↔ n ≠ normal 0 ∧ ∃ x ∈ c.t, normal x = n := by
  classical
  simp only [otherNormals,Finset.mem_erase,Finset.mem_image]

def tableReady (i : FaceId) : Prop := i = .base ∨ ∃ n ∈ (otherNormals c), w.PetalMember n i

def rootReady (D : Finset (Wing w)) (i : FaceId) : Prop :=
  w.tableReady i ∨ i = .bottom (normal 0) ∨ ∃ v ∈ D, v.owns i

theorem tableReady_bottom (x : ℝ) (hx : x ∈ c.t) :
    w.tableReady (.bottom (normal x)) ↔ normal x ≠ normal 0 := by
  constructor
  · rintro (e | ⟨n,hn,h⟩)
    · cases e
    · exact (w.member_bottom_iff.mp h).trans_ne (mem_otherNormals.mp hn).1
  · intro h
    exact Or.inr ⟨_,mem_otherNormals.mpr ⟨h,x,hx,rfl⟩,.native⟩

theorem tableReady_upper (u : Wing w) {y : ℝ} (hy : u.fan.takes y) :
    w.tableReady (.upper (u.angle y)) ↔ normal u.anchor ≠ normal 0 := by
  constructor
  · rintro (e | ⟨n,hn,h⟩)
    · cases e
    · exact ((w.member_upper_iff u hy).mp h).trans_ne (mem_otherNormals.mp hn).1
  · intro h
    exact Or.inr ⟨_,mem_otherNormals.mpr ⟨h,u.anchor,u.anchor_mem,rfl⟩,.wing u y hy rfl⟩

theorem socket_mem_root : w.PetalMember (normal 0) w.socket := by
  unfold socket
  split
  · rename_i h
    obtain ⟨u,hu⟩ := w.leading_wing h
    have hA : normal u.anchor = normal 0 := congrArg normal (u.anchor_leading hu)
    have he : u.angle w.η = w.η := by simp [Wing.angle,hu.2]
    rw [← he]
    exact .wing u _ (u.leads_takes hu) hA
  · exact .native

theorem tableReady_socket : ¬w.tableReady w.socket := by
  intro h
  rcases h with e | ⟨n,hn,h⟩
  · exact (w.member_lateral w.socket_mem_root).1 e
  · exact (mem_otherNormals.mp hn).1 (w.member_unique h w.socket_mem_root)

theorem tableReady_lid : ¬w.tableReady .lid := by
  rintro (e | ⟨n,hn,h⟩)
  · cases e
  · exact (w.member_lateral h).2 rfl

theorem tableReady_cross {i j : FaceId} (hr : w.parent i j)
    (h : ¬(w.tableReady i ↔ w.tableReady j)) : i = .base ∧ j = .bottom (normal 0) := by
  obtain ⟨_,e⟩ := hr
  cases e with
  | bottom x hx =>
    refine ⟨rfl,?_⟩
    by_contra! hn
    have hj := (w.tableReady_bottom x hx).mpr (fun he => hn (congrArg FaceId.bottom he))
    exact h (iff_of_true (Or.inl rfl) hj)
  | start u y hy _ =>
    exact (h ((w.tableReady_bottom u.anchor u.anchor_mem).trans (w.tableReady_upper u hy).symm)).elim
  | next u x y hf =>
    exact (h ((w.tableReady_upper u hf.prev).trans (w.tableReady_upper u hf.next).symm)).elim
  | cap => exact (h (iff_of_false w.tableReady_socket w.tableReady_lid)).elim

theorem root_axis_base {a b : Point} (hh : 0 < h) (hb : Supports c.B 0 b)
    (_ha : Supports c.A 0 a) {p : Space}
    (hp : p ∈ c.source h .base ∩ c.source h (.bottom (normal 0))) :
    proj 0 (w.placeMap h .base p-b) = 0 := by
  have hz : p.2 = 0 := (layer_mem.mp hp.1).2
  have hs : p ∈ wall c.B c.A h 0 := c.source_bottom h c.base.list.start ▸ hp.2
  have he := wall_base hh hs hz
  rw [w.place_base,proj_sub,(hb.2 _ he.1).antisymm (he.2 _ hb.1),sub_self]

theorem root_ready_contact_axis {b : Point} (hh : 0 < h) (hb : Supports c.B 0 b)
    {i j : FaceId} (hi : w.tableReady i) (hj : w.PetalMember (normal 0) j)
    (hvi : c.valid i) (hvj : c.valid j) {p q : Space}
    (hp : p ∈ c.source h i) (hq : q ∈ c.source h j)
    (he : w.placeMap h i p = w.placeMap h j q) :
    proj 0 (w.placeMap h i p-b) = 0 := by
  have hB : w.placeMap h i p ∈ c.B := by
    rcases hi with rfl | ⟨n,hn,hm⟩
    · exact (layer_mem.mp hp).1
    · by_contra hn'
      obtain ⟨S,hS⟩ := w.valid_side hvi (w.member_lateral hm).1 (w.member_lateral hm).2
      obtain ⟨T,hT⟩ := w.valid_side hvj (w.member_lateral hj).1 (w.member_lateral hj).2
      have hP : w.placeMap h i p ∈ S h := by
        rw [← ((Tile.side i S hS).develop hh).2.2]
        exact mem_image_of_mem _ hp
      have hQ : w.placeMap h i p ∈ T h := by
        rw [he,← ((Tile.side j T hT).develop hh).2.2]
        exact mem_image_of_mem _ hq
      exact (mem_otherNormals.mp hn).1 (w.members_contact_same hh hm hj hS hT hP hQ hn')
  rw [he]
  exact w.member_over_base hh hb hvj hj hq (he ▸ hB)

def rootPlacement (h : ℝ) (b : Point) (D : Finset (Wing w)) (i : FaceId) (p : Space) : Space := by
  classical
  exact if w.rootReady D i then onPlane h (score c.B c.A 0) 0 b (w.placeMap h i p) else p

theorem root_roll_into_place {valid : FaceId → Prop} {R : FaceId → FaceId → Prop} {b a : Point}
    (hh : 0 < h) (hb : Supports c.B 0 b) (ha : Supports c.A 0 a) (D : Finset (Wing w))
    (hD : ∀ v ∈ D, normal v.anchor = normal 0)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hReady : admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val) (fun i => w.preparing h 0 b (otherNormals c) D i.val)) :
    Nonempty (FaceMotion (c := c) h valid R (w.preparing h 0 b (otherNormals c) D) (w.rootPlacement h b D)) := by
  classical
  let still := w.preparing h 0 b (otherNormals c) D
  have hInit (i : FaceId) (p : Space) (hp : p ∈ c.source h i) :
      w.rootRollPlace h 0 b w.tableReady still 0 i p = still i p := by
    by_cases hi : w.tableReady i
    · simp only [rootRollPlace,ite_eq_left hi,sub_zero,swing_one]
      have hn : ¬∃ v ∈ D, v.owns i := by
        rintro ⟨v,hv,y,hy,rfl⟩
        exact ((w.tableReady_upper v hy).mp hi) (hD v hv)
      simp only [still,preparing,ite_eq_right hn]
      rcases hi with rfl | ⟨n,hn,hm⟩
      · rw [w.settled_base,w.place_base]
        exact Prod.ext rfl (layer_mem.mp hp).2.symm
      · have he : ∃ n ∈ otherNormals c, w.PetalMember n i := ⟨n,hn,hm⟩
        simp only [settled,ite_eq_left he]
    · simp only [rootRollPlace,ite_eq_right hi]
  have hEnd (i : FaceId) (p : Space) (hp : p ∈ c.source h i) :
      w.rootRollPlace h 0 b w.tableReady still 1 i p = w.rootPlacement h b D i p := by
    by_cases hi : w.tableReady i
    · have hr : w.rootReady D i := Or.inl hi
      simp only [rootRollPlace,rootPlacement,ite_eq_left hi,ite_eq_left hr,
        sub_self,swing_zero]
    · have hs : ¬∃ n ∈ (otherNormals c), w.PetalMember n i := fun e => hi (Or.inr e)
      simp only [rootRollPlace,ite_eq_right hi]
      by_cases e : i = .bottom (normal 0)
      · subst i
        have hs' := w.preparing_anchor 0 b (otherNormals c) D
          (fun e => (mem_otherNormals.mp e).1 rfl) p (h := h)
        rw [show still _ p = p from hs']
        have hr : w.rootReady D (.bottom (normal 0)) := Or.inr (Or.inl rfl)
        simp only [rootPlacement,ite_eq_left hr]
        rw [w.place_bottom h c.base.list.start,native_inverse hh hb (c.source_bottom h c.base.list.start ▸ hp)]
      · by_cases hd : ∃ v ∈ D, v.owns i
        · have hr : w.rootReady D i := Or.inr (Or.inr hd)
          simp only [rootPlacement,ite_eq_left hr,still,preparing,ite_eq_left hd]
        · have he : ¬w.rootReady D i := fun h => h.elim hi (fun h => h.elim e hd)
          simp only [rootPlacement,ite_eq_right he,still,preparing,ite_eq_right hd,settled,ite_eq_right hs]
  have h0 := admissible_congr hReady (fun i p hp => (hInit i.val p hp).symm)
  have hStillStruct (i : FaceId) (hi : ¬w.tableReady i) (p : Space) :
      still i p = p ∨ ∃ v ∈ D, v.owns i ∧
        still i p = onPlane h (score c.B c.A 0) 0 b (w.placeMap h i p) := by
    by_cases he : ∃ v ∈ D, v.owns i
    · obtain ⟨v,hv,h⟩ := he
      have he : ∃ v ∈ D, v.owns i := ⟨v,hv,h⟩
      exact Or.inr ⟨v,hv,h,by simp only [still,preparing,ite_eq_left he]⟩
    · exact Or.inl (by simp only [still,preparing,ite_eq_right he,settled,
        ite_eq_right (fun e : ∃ n ∈ (otherNormals c), w.PetalMember n i => hi (Or.inr e))])
  have hFix i j (hr : R i j) (hi : w.tableReady i) (hj : ¬w.tableReady j) p
      (hp : p ∈ c.source h i ∩ c.source h j) : proj 0 (w.placeMap h i p-b) = 0 := by
    obtain ⟨rfl,rfl⟩ := w.tableReady_cross (hR _ _ hr) (fun e => hj (e.mp hi))
    exact w.root_axis_base hh hb ha hp
  let motion := w.rootRoll hh hb ha w.tableReady still hV
    (fun i hv _ => (w.preparing_continuous hh (otherNormals c) D (hV _ hv)).continuousOn)
    (fun i hv hi p hp => by
      rcases hStillStruct i hi p with e | ⟨v,hv',hd,e⟩
      · exact Or.inl (e.symm ▸ hin i hv hp)
      · rw [e]
        exact Or.inr (onPlane_equation hh))
    (fun i j hv hw hi hj p hp q hq he => by
      rcases hStillStruct j hj q with e | ⟨v,hv',hd,e⟩
      · rw [e] at he
        have hK := hin j hw hq
        have hp' : q ∈ c.source h (.bottom (normal 0)) := by
          rw [c.source_bottom h c.base.list.start]
          apply (support_wall_characterization hh ha hb hK).mp
          rw [← he]
          simpa only [score_eq hb ha,difference,proj_sub] using
            (onPlane_equation (g := score c.B c.A 0) hh (b := b) (p := w.placeMap h i p))
        have ha' := native_inverse hh hb (c.source_bottom h c.base.list.start ▸ hp')
        rw [← w.place_bottom h c.base.list.start] at ha'
        apply w.root_ready_contact_axis hh hb hi PetalMember.native (hV i hv) ⟨_,c.base.list.start,rfl⟩ hp hp'
        exact onPlane_injective hh _ _ _ (he.trans ha'.symm)
      · rw [e] at he
        have hM : w.PetalMember (normal 0) j := by
          obtain ⟨y,hy,rfl⟩ := hd
          exact .wing v y hy (hD v hv')
        exact w.root_ready_contact_axis hh hb hi hM (hV i hv) (hV j hw) hp hq
          (onPlane_injective hh _ _ _ he))
    (fun i j hr p hp => by
      obtain ⟨_,e⟩ := hR _ _ hr
      exact ((e.incidence hh).2.1 ⟨hp.2,hp.1⟩).symm)
    hFix
    (fun i j hr hi hj _ _ =>
      (hi (Or.inl (w.tableReady_cross (hR i j hr) (fun e => hi (e.mpr hj))).1)).elim)
    h0
  exact ⟨motion.retarget (fun i p hp => hInit i.val p hp) (fun i p hp => hEnd i.val p hp)⟩

def rootWings : Finset (Wing w) := by
  classical
  exact (w.finite_anchored (normal 0)).toFinset.filter (fun u => ¬u.leads)

theorem mem_rootWings (u : Wing w) :
    u ∈ w.rootWings ↔ normal u.anchor = normal 0 ∧ ¬u.leads := by
  classical
  rw [rootWings,Finset.mem_filter,Set.Finite.mem_toFinset]
  rfl

/-- Settle all outer petals and the backward fan, then roll onto
the root. The lid and the leading fan remain in their original
relative positions throughout this prefix of the opening. -/
theorem opening_to_root {valid : FaceId → Prop} {R : FaceId → FaceId → Prop} {b a : Point}
    (hh : 0 < h) (hb : Supports c.B 0 b) (ha : Supports c.A 0 a)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h) :
    Nonempty (FaceMotion (c := c) h valid R (fun _ => id) (w.rootPlacement h b w.rootWings)) := by
  classical
  have hS : normal 0 ∉ otherNormals c := fun e => (mem_otherNormals.mp e).1 rfl
  obtain ⟨m⟩ := w.settling_petals hh (otherNormals c) hS (fun _ e => (mem_otherNormals.mp e).2)
    hV hR hclosed hin
  have hD (u) (hu : u ∈ w.rootWings) := (w.mem_rootWings u).mp hu
  obtain ⟨prep⟩ := w.preparing_all_fans hh hb (otherNormals c) w.rootWings hS hS
    (fun u hu => (hD u hu).2) (fun u hu => (hD u hu).1) hV hR hclosed hin m.finish_admissible
  obtain ⟨roll⟩ := w.root_roll_into_place hh hb ha w.rootWings (fun u hu => (hD u hu).1) hV hR hin
    prep.finish_admissible
  exact ⟨(m.concatenate prep (fun i => hclosed _ i.property)).concatenate roll
    (fun i => hclosed _ i.property)⟩

end Prismatoid.Plan

end

/-! ## PrismatoidBloomTravelRoll -/

/-!
Roll the completed planar part in the coordinates attached to the
remaining solid. The same moving support planes used for the inward
fan phase give inverse developments of that entire planar part.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events FanChain Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w) {h x y : ℝ}

/-- Place any point of the final plane into the current support
plane of the roll along a fan. -/
def rollingPlane (h x : ℝ) (q : Point) : Space :=
  u.over (onPlane h (FanMotion.support u.fan.upper x) x u.fan.b
    (twist u.fan.b (FanMotion.angleAt h u.fan.upper u.fan.L x) x (u.atPoint q)))

theorem rollingPlane_rigid (hh : 0 < h) (p q : Point) :
    square (u.rollingPlane h x p-u.rollingPlane h x q) = FanMotion.sq (p-q) := by
  rw [rollingPlane,rollingPlane,u.over_sq,onPlane_isometry hh,twist_sq,u.at_sq]

theorem rollingPlane_injective (hh : 0 < h) : Function.Injective (u.rollingPlane h x) := by
  intro p q h
  have e := u.rollingPlane_rigid (x := x) hh p q
  rw [h,sub_self,show square 0 = 0 by simp [square,FanMotion.sq]] at e
  exact sub_eq_zero.mp (sq_zero.mp e.symm)

theorem rollingPlane_continuous (hh : 0 < h) :
    Continuous (fun z : ℝ × Point => u.rollingPlane h z.1 z.2) := by
  have hc := u.over_aff.continuous_space
  have ha : Continuous u.atPoint := by
    unfold atPoint
    cases u.revSide <;> simp only [Bool.false_eq_true,ite_false,ite_true,Chart.swap,mirror] <;> fun_prop
  have hθ : Continuous (fun z : ℝ × Point => FanMotion.angleAt h u.fan.upper u.fan.L z.1) := by
    have ht : Continuous (fun x => turn h (FanMotion.support u.fan.upper) u.fan.L x) :=
      intervalIntegral.continuous_primitive
        (fun r s => ((rate_cont hh).comp (FanMotion.support_continuous u.fan.compact)).intervalIntegrable _ _) _
    exact (continuous_const.add ht).comp continuous_fst
  have hm : Continuous (fun z : ℝ × Point => u.atPoint z.2) := ha.comp continuous_snd
  have ht : Continuous (fun z : ℝ × Point =>
      twist u.fan.b (FanMotion.angleAt h u.fan.upper u.fan.L z.1) z.1 (u.atPoint z.2)) := by
    unfold twist frame tangent proj
    fun_prop
  exact hc.comp ((onPlane_continuous hh (FanMotion.support_continuous u.fan.compact) _).comp
    (continuous_fst.prodMk ht))

theorem rollingPlane_material (hh : 0 < h) (hy : u.fan.takes y) (p : Space) :
    u.rollingPlane h x (w.placeMap h (.upper (u.angle y)) p) = u.swingInward h x y p := by
  rw [rollingPlane,swingInward,traveling,← u.base_development hy,u.point_twice,
    planeDevelopment_rebase u.fan (x := x) (y := y) u.chart.B hh (u.over p)]

theorem rollingPlane_native (hh : 0 < h) (hy : u.fan.takes y) {p : Space}
    (hp : p ∈ wall c.B c.A h (u.angle y)) :
    u.rollingPlane h y (w.placeMap h (.upper (u.angle y)) p) = p := by
  rw [u.rollingPlane_material hh hy,u.swingInward_native hh hy hp]

theorem rollingPlane_at_anchor (p : Point) :
    u.rollingPlane h u.fan.L p =
      onPlane h (score c.B c.A u.anchor) u.anchor u.o.b p := by
  have eg : FanMotion.support u.fan.upper u.fan.L = score c.B c.A u.anchor :=
    (support_relative u.fan u.first.1).trans u.local_score_anchor
  rw [rollingPlane,FanMotion.start_angle,twist,point_frame,add_sub_cancel,eg,
    show u.fan.b = u.atPoint u.o.b from rfl,← u.over_plane_embedding]
  exact u.over_twice _

theorem rollingPlane_wall (hh : 0 < h) (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxy : x ≤ y)
    {p : Point} (hp : u.rollingPlane h x p ∈ hull c.B c.A h) :
    u.rollingPlane h x p ∈ wall c.B c.A h (u.angle x) := by
  have hb := u.support_travel hy hx hxy
  obtain ⟨a,ha⟩ := u.chart.upper_pt x
  have hg : FanMotion.support u.fan.upper x = proj x (a-u.fan.b) :=
    FanMotion.support_eq (rel_support _ ha)
  have hC : u.over '' hull c.B c.A h = hull u.chart.B u.chart.A h := by
    rw [hull,u.over_aff.join,u.chart_B,u.chart_A,hull]
    congr 1 <;> simp only [layer,image_image,u.over_lift]
  have he := mem_image_of_mem u.over hp
  rw [rollingPlane,u.over_twice,hC,hg] at he
  apply u.local_wall.mpr
  rw [rollingPlane,u.over_twice,hg]
  apply (support_wall_characterization hh ha hb he).mp
  exact onPlane_equation hh

theorem rollingPlane_rib_fixed (hh : 0 < h) (hy : u.fan.takes y) (hx : u.fan.L ≤ x) (hxy : x ≤ y)
    {a : Point} (ha : Supports u.chart.A x a) (ha' : Supports u.chart.A y a)
    {p : Space} (hp : p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint a))) :
    u.rollingPlane h x (w.placeMap h (.upper (u.angle y)) p) = p := by
  rw [u.rollingPlane_material hh hy]
  exact u.swingInward_fixes_hinge hh hy hx hxy ha ha' hp

theorem rollingPlane_fixed_between (hh : 0 < h) (hy : u.fan.takes y)
    {l r : ℝ} (hl : u.fan.L ≤ l) (hlr : l < r) (hry : r ≤ y) (hx : x ∈ Icc l r)
    (hg : ∀ i ∈ u.fan.s, i < y → i ≤ l)
    {p : Space} (hp : p ∈ segment ℝ (lift 0 u.o.b) (lift h (u.atPoint (u.startVertex y)))) :
    u.rollingPlane h x (w.placeMap h (.upper (u.angle y)) p) = p := by
  have hL := u.support_before_sweep hy hl (hlr.trans_le hry) hg
  have hY := u.support_at_start hy
  have hX := FanMotion.exposed_between hL hY (hlr.trans_le hry)
    (by linarith [u.fan.width,u.fan.within hy]) ⟨hx.1,hx.2.trans hry⟩
  exact u.rollingPlane_rib_fixed hh hy (hl.trans hx.1) (hx.2.trans hry) hX hY hp

def incomingRib (h y : ℝ) := segment ℝ (lift 0 u.o.b) (lift h (u.atPoint (u.startVertex y)))

theorem rollingPlane_gap_contact (hh : 0 < h) {l : ℝ} {p : Point}
    (hy : u.fan.takes y) (hl : u.fan.L ≤ l) (hx : x ∈ Ioo l y)
    (hg : ∀ i ∈ u.fan.s, i < y → i ≤ l)
    (hp : u.rollingPlane h x p ∈ hull c.B c.A h) :
    u.rollingPlane h x p ∈ u.incomingRib h y := by
  let q := u.rollingPlane h x p
  have hw := u.rollingPlane_wall hh hy (hl.trans hx.1.le) hx.2.le hp
  have hB : exposed u.chart.B x = {u.fan.b} :=
    Set.ext (u.pivot.inside _ ⟨hl.trans_lt hx.1,hx.2.trans (u.travel_at hy).2⟩)
  have hA : exposed u.chart.A x = {u.startVertex y} := by
    change exposed (Polygon.body u.fan.s u.fan.ℓ) x = _
    have Hx : x ∈ Ioc 0 (2*π) :=
      ⟨((u.fan.start.trans hl).trans_lt hx.1),hx.2.le.trans ((u.fan.within hy).trans u.fan.stop)⟩
    have he : exposed (Polygon.body u.fan.s u.fan.ℓ) x =
        segment ℝ (Polygon.before u.fan.s u.fan.ℓ x) (Assembly.afterVertex u.fan.s u.fan.ℓ x) :=
      Set.ext fun _ => u.fan.cap.face Hx
    have hn : x ∉ u.fan.s := fun h => hx.1.not_ge (hg x h hx.2)
    rw [he,← Polygon.no_step hn,segment_same,startVertex,
      ← Polygon.after_eq_before hx.2 (fun i hi hz => (hg i hi hz).trans hx.1.le)]
  have hP : u.over q ∈ segment ℝ (lift 0 u.fan.b) (lift h (u.startVertex y)) := by
    have h := u.local_wall.mp hw
    rwa [wall,hull,hB,hA,layer,layer,image_singleton,image_singleton,convexJoin_singletons] at h
  have he := mem_image_of_mem u.over hP
  rw [u.over_aff.segment,u.over_lift,u.over_lift,show u.fan.b = u.atPoint u.o.b from rfl,
    u.point_twice,u.over_twice] at he
  exact he

theorem linked_cut {P : FaceId → Prop} {i j : FaceId} {p : Space}
    (hcut : ∀ a b, w.parent a b → ¬(P a ↔ P b) → p ∈ c.source h a ∩ c.source h b →
      p ∈ u.incomingRib h y)
    (hi : P i) (hj : ¬P j) (hl : Linked (c.source h) w.parent p i j) :
    p ∈ u.incomingRib h y := by
  by_contra! hn
  have preserves : ∀ ⦃a b⦄, Linked (c.source h) w.parent p a b → (P a ↔ P b) := by
    intro a b he
    induction he with
    | rel a b h =>
      by_contra e
      exact hn (hcut b a h.1 (fun h => e h.symm) ⟨h.2.2,h.2.1⟩)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hu hv => exact hu.trans hv
  exact hj ((preserves hl).mp hi)

def rollAngle (l y t : ℝ) := l + t*(y-l)

theorem rollAngle_mem {l y t : ℝ} (hly : l < y) (ht : t ∈ Icc (0 : ℝ) 1) :
    rollAngle l y t ∈ Icc l y := by
  unfold rollAngle
  constructor
  · linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hly.le)]
  · linarith only [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hly.le)]

def rollPlacement (h l y t : ℝ) (ready : FaceId → Prop) (i : FaceId) (p : Space) : Space := by
  classical
  exact if ready i then u.rollingPlane h (rollAngle l y t) (w.placeMap h i p) else p

theorem roll_has_fixed_cross_contact (hh : 0 < h) {l : ℝ} {ready : FaceId → Prop} {i j : FaceId}
    (hy : u.fan.takes y) (hl : u.fan.L ≤ l) (hly : l < y)
    (hgap : ∀ i ∈ u.fan.s, i < y → i ≤ l)
    (hcut : ∀ a b, w.parent a b → ¬(ready a ↔ ready b) →
      c.source h a ∩ c.source h b ⊆ u.incomingRib h y)
    (hY : ¬ready (.upper (u.angle y))) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hi : ready i) (hj : ¬ready j) (hvi : c.valid i)
    {p q : Space} (hp : p ∈ c.source h i) (hq : q ∈ hull c.B c.A h)
    (he : u.rollPlacement h l y t ready i p = u.rollPlacement h l y t ready j q) :
    ∀ s ∈ Icc (0 : ℝ) 1, u.rollPlacement h l y s ready i p = u.rollPlacement h l y s ready j q := by
  classical
  simp only [rollPlacement,ite_eq_left hi,ite_eq_right hj] at he ⊢
  have ha := rollAngle_mem hly ⟨ht.1.le,ht.2⟩
  have hRib : q ∈ u.incomingRib h y := by
    rcases ht.2.eq_or_lt with e | e
    · have e' : rollAngle l y t = y := by unfold rollAngle; rw [e]; ring
      rw [e'] at he
      have hQ : q ∈ c.source h (.upper (u.angle y)) := by
        rw [← he]
        exact u.rollingPlane_wall hh hy (hl.trans hly.le) le_rfl (he.symm ▸ hq)
      have eq := (u.rollingPlane_injective hh).eq_iff.mp
        (he.trans (u.rollingPlane_native hh hy hQ).symm)
      have hL := (w.exact_identification hh hvi (show c.valid (.upper (u.angle y)) from u.upper_triangle hy)
        hp hQ eq).2
      have ep := (w.exact_identification hh hvi (show c.valid (.upper (u.angle y)) from u.upper_triangle hy)
        hp hQ eq).1
      rw [← ep]
      exact u.linked_cut (fun a b h e hp => hcut a b h e hp) hi hY hL
    · have he' : rollAngle l y t ∈ Ioo l y := by
        unfold rollAngle
        constructor
        · linarith [mul_pos ht.1 (sub_pos.mpr hly)]
        · linarith [mul_lt_mul_of_pos_right e (sub_pos.mpr hly)]
      rw [← he]
      exact u.rollingPlane_gap_contact hh hy hl he' hgap (he.symm ▸ hq)
  have eq := u.rollingPlane_fixed_between hh hy hl hly le_rfl ha hgap hRib
  have eF := u.rollingPlane_injective hh (he.trans eq.symm)
  intro s hs
  rw [eF]
  exact u.rollingPlane_fixed_between hh hy hl hly le_rfl (rollAngle_mem hly hs) hgap hRib

/-- One roll along the forward fan. The cut condition says that
the settled and unsettled faces are joined only by the hinge
entering the arriving face. -/
def travelRoll {valid : FaceId → Prop} {R : FaceId → FaceId → Prop} (ready : FaceId → Prop)
    (hh : 0 < h) {l : ℝ} (hy : u.fan.takes y) (hl : u.fan.L ≤ l) (hly : l < y)
    (hgap : ∀ i ∈ u.fan.s, i < y → i ≤ l)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hY : ¬ready (.upper (u.angle y)))
    (hcut : ∀ a b, w.parent a b → ¬(ready a ↔ ready b) →
      (a = .upper (u.angle y) ∨ b = .upper (u.angle y)) ∧
        c.source h a ∩ c.source h b ⊆ u.incomingRib h y) :
    MotionBetween (fun i : Subtype valid => c.source h i.val)
      (admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val))
      (fun i => u.rollPlacement h l y 0 ready i.val)
      (fun i => u.rollPlacement h l y 1 ready i.val) :=
  { position := fun t i => u.rollPlacement h l y t ready i.val
    continuous := by
      classical
      intro i
      by_cases hi : ready i.val
      · simp only [rollPlacement,ite_eq_left hi]
        have hAngle : Continuous (fun x : ℝ × Space => rollAngle l y x.1) := by
          unfold rollAngle
          fun_prop
        have hF := (w.develops hh (hV i.val i.property)).1.continuous_point
        exact ((u.rollingPlane_continuous hh).comp
          (hAngle.prodMk (hF.comp continuous_snd))).continuousOn
      · simp only [rollPlacement,ite_eq_right hi]
        exact continuous_snd.continuousOn
    allowed := by
      classical
      intro t ht
      constructor
      · intro i p hp q hq
        by_cases hi : ready i.val
        · simp only [rollPlacement,ite_eq_left hi]
          rw [u.rollingPlane_rigid hh]
          exact (w.develops hh (hV i.val i.property)).2.1 _ hp _ hq
        · simp only [rollPlacement,ite_eq_right hi]
      · intro i j he p hp
        obtain ⟨_,hedge⟩ := hR i.val j.val he
        have hF := (hedge.incidence hh).2.1 ⟨hp.2,hp.1⟩
        by_cases hi : ready i.val
        · by_cases hj : ready j.val
          · simp only [rollPlacement,ite_eq_left hi,ite_eq_left hj,hF]
          · have hC := hcut i.val j.val ⟨_,hedge⟩ (fun e => hj (e.mp hi))
            have he := hC.1.resolve_left (fun e => hY (e ▸ hi))
            have hP := hC.2 hp
            simp only [rollPlacement,ite_eq_left hi,← hF,he,ite_eq_right hY]
            exact u.rollingPlane_fixed_between hh hy hl hly le_rfl (rollAngle_mem hly ht) hgap hP
        · by_cases hj : ready j.val
          · have hC := hcut i.val j.val ⟨_,hedge⟩ (fun e => hi (e.mpr hj))
            have he := hC.1.resolve_right (fun e => hY (e ▸ hj))
            have hP := hC.2 hp
            simp only [rollPlacement,ite_eq_left hj,hF,he,ite_eq_right hY]
            exact (u.rollingPlane_fixed_between hh hy hl hly le_rfl (rollAngle_mem hly ht) hgap hP).symm
          · simp only [rollPlacement,ite_eq_right hi,ite_eq_right hj]
    start := fun _ _ _ => rfl
    finish := fun _ _ _ => rfl
    contacts := by
      classical
      intro s hs t ht hst i j p hp q hq he
      rcases ht.1.eq_or_lt with eq | hpos
      · have eq' : s = t := hst.antisymm (by rw [← eq]; exact hs.1)
        rwa [eq']
      have hC a b he hn := (hcut a b he hn).2
      by_cases hi : ready i.val
      · by_cases hj : ready j.val
        · simp only [rollPlacement,ite_eq_left hi,ite_eq_left hj] at he ⊢
          rw [u.rollingPlane_injective hh he]
        · exact u.roll_has_fixed_cross_contact hh hy hl hly hgap hC hY ⟨hpos,ht.2⟩ hi hj
            (hV _ i.property) hp (hin _ j.property hq) he s hs
      · by_cases hj : ready j.val
        · exact (u.roll_has_fixed_cross_contact hh hy hl hly hgap hC hY ⟨hpos,ht.2⟩ hj hi
            (hV _ j.property) hq (hin _ i.property hp) he.symm s hs).symm
        · simpa only [rollPlacement,ite_eq_right hi,ite_eq_right hj] using he }

end Prismatoid.Wing

end

/-! ## PrismatoidBloomLid -/

/-!
Swing the lid into its carrier plane. Reversing the vertical
coordinate makes this the reverse of a swing about a base edge.
Below, the endpoint formula identifies that motion with the
reflected lid used in the static net.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events FanChain Native

def flipHeight (h : ℝ) (q : Space) : Space := (q.1,h-q.2)

theorem flipHeight_involutive (h : ℝ) (p : Space) : flipHeight h (flipHeight h p) = p := by
  ext <;> simp [flipHeight]

theorem flipHeight_rigid (h : ℝ) (p q : Space) :
    square (flipHeight h p-flipHeight h q) = square (p-q) := by
  simp only [flipHeight,square,Prod.fst_sub,Prod.snd_sub]
  ring

theorem flipHeight_continuous (h : ℝ) : Continuous (flipHeight h) := by
  unfold flipHeight
  fun_prop

theorem H_neg (h g : ℝ) : H h (-g) = H h g := by simp [H]

theorem reflect_relative_frame (σ v x : ℝ) (p a : Point) :
    reflect σ v p - reflect σ v a =
      frame (σ-x) (-proj x (p-a)) (tangent x (p-a)) := by
  let u := proj x (p-a)
  let t := tangent x (p-a)
  have e : p = (a + frame x u 0) + frame x 0 t := by
    have he : frame x u 0 + frame x 0 t = frame x u t := by
      ext <;> simp [frame]
      ring
    rw [add_assoc,he,show frame x u t = p-a from point_frame _ _,add_sub_cancel]
  conv_lhs => rw [e]
  rw [Reflection.reflects_tangent,Reflection.reflects_normal,add_assoc,add_sub_cancel_left]
  ext <;> simp only [frame,Prod.fst_add,Prod.snd_add] <;> ring

theorem twist_relative_frame (a p q : Point) (x y : ℝ) :
    twist a x y p - twist a x y q = frame y (proj x (p-q)) (tangent x (p-q)) := by
  unfold twist
  simp only [add_sub_add_left_eq_sub,proj_sub,tangent_sub]
  ext <;> simp only [frame,Prod.fst_sub,Prod.snd_sub] <;> ring

/-- The inverse planar chart of a carrier takes a reflected lid
point to exactly its position at the end of the swing. -/
theorem lid_in_carrier {h g y γ σ v : ℝ} {b a : Point}
    (_hh : 0 < h) (hs : σ = y+γ)
    (ha : onPlane h g y b (twist b γ y (reflect σ v a)) = lift h a)
    (p : Point) :
    onPlane h g y b (twist b γ y (reflect σ v p)) =
      flipHeight h (onPlane h (-g) y a p) := by
  have e := onPlane_sub (h := h) (x := y) (g := g) (b := b)
    (p := twist b γ y (reflect σ v p)) (q := twist b γ y (reflect σ v a))
  rw [ha,twist_relative_frame,reflect_relative_frame σ v y p a,
    show σ-y = γ by rw [hs]; ring] at e
  simp only [frame_proj,tangent_frame,sub_self,cos_zero,sin_zero,
    mul_one,mul_zero,zero_add,add_zero] at e
  calc
    _ = (onPlane h g y b (twist b γ y (reflect σ v p)) - lift h a) + lift h a := by
      rw [sub_add_cancel]
    _ = _ := by
      rw [e]
      ext <;> simp [flipHeight,lift,onPlane,H_neg,frame] <;> ring

/-- The position in the lid swing, beginning in the original
upper plane at time zero. -/
def lidSwing (h g x : ℝ) (a : Point) (t : ℝ) (p : Point) : Space :=
  flipHeight h (swing h (-g) x (1-t) a p)

theorem lidSwing_initial (h g x : ℝ) (a p : Point) :
    lidSwing h g x a 0 p = lift h p := by
  simp [lidSwing,swing_one,flipHeight,lift]

theorem lidSwing_final (h g x : ℝ) (a p : Point) :
    lidSwing h g x a 1 p = flipHeight h (onPlane h (-g) x a p) := by
  simp [lidSwing,swing_zero]

theorem lidSwing_continuous {h g x : ℝ} (hh : 0 < h) (a : Point) :
    Continuous (fun z : ℝ × Point => lidSwing h g x a z.1 z.2) := by
  have ht : Continuous (fun z : ℝ × Point => (1-z.1,z.2)) := by fun_prop
  have hf := swing_continuous (g := -g) (x := x) (b := a) hh
  change Continuous (flipHeight h ∘ ((fun z : ℝ × Point => swing h (-g) x z.1 a z.2) ∘
    (fun z : ℝ × Point => (1-z.1,z.2))))
  exact (flipHeight_continuous h).comp (hf.comp ht)

theorem lidSwing_rigid {h g x t : ℝ} (hh : 0 < h) (ht : t ∈ Icc (0 : ℝ) 1) (a p q : Point) :
    square (lidSwing h g x a t p-lidSwing h g x a t q) = FanMotion.sq (p-q) := by
  rw [lidSwing,lidSwing,flipHeight_rigid]
  have ht' : 1-t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact swing_rigid hh ht' p q

theorem lidSwing_fixed {h g x : ℝ} {t : ℝ} {a p : Point} (hp : proj x (p-a) = 0) :
    lidSwing h g x a t p = lift h p := by
  rw [lidSwing,swing_axis_constant hp]
  simp [flipHeight,lift]

theorem lidSwing_avoids_original {h g x : ℝ} {t : ℝ} {a p : Point}
    (hh : 0 < h) (ht : t ∈ Ioc (0 : ℝ) 1) (ha : Supports A x a) (hp : p ∈ A)
    (hq : lidSwing h g x a t p ∈ hull B A h) : proj x (p-a) = 0 := by
  have hP : proj x (p-a) ≤ 0 := by rw [proj_sub]; exact sub_nonpos.mpr (ha.2 _ hp)
  obtain ⟨b',hb',a',ha',u,v,hu,hv,he,hpos⟩ := mem_hull.mp hq
  have hH : (lidSwing h g x a t p).2 ≤ h := by
    rw [← hpos]
    change u*0+v*h ≤ _
    nlinarith [mul_nonneg hu hh.le,congrArg (· * h) he]
  have hT : 0 < (1-(1-t))*h := by nlinarith [mul_pos ht.1 hh]
  change h - ((1-(1-t))*h /
    H ((1-(1-t))*h) ((1-(1-t))*(-g)+(1-t)) * proj x (p-a)) ≤ h at hH
  rcases hP.eq_or_lt with e | e
  · exact e
  · have hn := mul_neg_of_pos_of_neg (div_pos hT (H_pos hT ((1-(1-t))*(-g)+(1-t)))) e
    linarith

theorem lidSwing_avoids_carrier {h g x : ℝ} {t : ℝ} {a p : Point}
    (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : proj x ((lidSwing h g x a t p).1-a) =
      g * (((lidSwing h g x a t p).2-h)/h)) :
    proj x (p-a) = 0 := by
  let d := (1-(1-t))*h
  let v := (1-(1-t))*(-g)+(1-t)
  let r := proj x (p-a)
  have hd : 0 < d := by unfold d; nlinarith [mul_pos ht.1 hh]
  have hH : H d v ≠ 0 := (H_pos hd _).ne'
  change proj x (a + frame x (v/H d v*r) (tangent x (p-a))-a) = g*((h-d/H d v*r-h)/h) at he
  simp only [add_sub_cancel_left,frame_proj,sub_self,cos_zero,sin_zero,mul_one,mul_zero,add_zero] at he
  have he' := congrArg (fun z => z * H d v * h) he
  field_simp at he'
  have he'' : (1-t)*r*h = 0 := by
    unfold v d at he'
    linear_combination he'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he'').resolve_right hh.ne')).resolve_left
    (sub_pos.mpr ht.2).ne'

theorem lidSwing_end (h g t : ℝ) (a p : Point) :
    lidSwing h g (2*π) a t p = lidSwing h g 0 a t p := by
  have hf : frame (2*π) = frame 0 := by
    funext r s
    simp [frame]
  simp only [lidSwing,swing,onPlane,hf,proj_end,tangent_end]

theorem onPlane_top_equation {h g x : ℝ} {a b p : Point}
    (hh : 0 < h) (ha : proj x (a-b) = g) :
    proj x ((onPlane h g x b p).1-a) = g*(((onPlane h g x b p).2-h)/h) := by
  have hh' := onPlane_equation (g := g) (x := x) (b := b) (p := p) hh
  rw [proj_sub] at hh' ha ⊢
  rw [sub_div,div_self hh.ne',mul_sub,mul_one]
  linarith

end Prismatoid.Bloom

namespace Prismatoid.Plan

open Set Real Solid Petals ArcTest Coordinates Development Events Bloom FanMotion

variable {c : Chart} (w : Plan c) {h g : ℝ} {a : Point}

theorem lid_axis_of_linked {i : FaceId} {p : Space} (hh : 0 < h)
    (ha : Supports c.A w.hingeAngle a) (hi : i ≠ .lid)
    (hp : Linked (c.source h) w.parent p .lid i) :
    proj w.hingeAngle (p.1-a) = 0 := by
  by_contra hn
  have he : ∀ ⦃u v⦄, Linked (c.source h) w.parent p u v → (u = .lid ↔ v = .lid) := by
    intro u v hL
    induction hL with
    | rel u v hL =>
      obtain ⟨_,hR⟩ := hL.1
      cases hR with
      | bottom => exact iff_of_false (by simp) (by simp)
      | start => exact iff_of_false (by simp) (by simp)
      | next => exact iff_of_false (by simp) (by simp)
      | cap =>
        have hM := hL.2
        rw [w.socket_edge hh] at hM
        obtain ⟨q,hq,rfl⟩ := hM
        exact (hn (by
          change proj w.hingeAngle (q-a) = 0
          rw [proj_sub,(ha.2 _ hq.1).antisymm (hq.2 _ ha.1),sub_self])).elim
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hi ((he hp).mp rfl)

def lidPlacement (h g : ℝ) (a : Point) (t : ℝ)
    (still : FaceId → Space → Space) (i : FaceId) (p : Space) : Space := by
  classical
  exact if i = .lid then lidSwing h g w.hingeAngle a t p.1 else still i p

/-- Open the lid against a stationary solid and a completed planar
block on its carrier. Full contacts at the flat endpoint are
controlled by the certified identification of the static net. -/
def lidPhase {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hh : 0 < h) (ha : Supports c.A w.hingeAngle a)
    (E : Point → Space) (hE : Function.Injective E)
    (still : FaceId → Space → Space) (ready : FaceId → Prop) [DecidablePred ready]
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hC : ∀ i, valid i → i ≠ .lid → ContinuousOn (still i) (c.source h i))
    (hStay : ∀ i ≠ .lid, ∀ p ∈ c.source h i,
      still i p = if ready i then E (w.placeMap h i p) else p)
    (hPlane : ∀ q, proj w.hingeAngle ((E q).1-a) = g*(((E q).2-h)/h))
    (hEnd : ∀ p ∈ c.source h .lid,
      lidSwing h g w.hingeAngle a 1 p.1 = E (w.placeMap h .lid p))
    (hStart : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
      (fun i => w.lidPlacement h g a 0 still i.val)) :
    FaceMotion (c := c) h valid R (w.lidPlacement h g a 0 still)
      (w.lidPlacement h g a 1 still) := by
  classical
  have atLid {p : Space} (hp : p ∈ c.source h .lid) : p = lift h p.1 :=
    Prod.ext rfl (layer_mem.mp hp).2
  have stillLid {p : Space} (hp : p ∈ c.source h .lid)
      (he : proj w.hingeAngle (p.1-a) = 0) (t : ℝ) :
      w.lidPlacement h g a t still .lid p = p := by
    simp only [lidPlacement,ite_true,lidSwing_fixed he]
    exact (atLid hp).symm
  have cross (i j : Subtype valid) (hi : i.val = .lid) (hj : j.val ≠ .lid)
      {p q : Space} (hp : p ∈ c.source h i.val) (hq : q ∈ c.source h j.val)
      {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
      (he : w.lidPlacement h g a t still i.val p = w.lidPlacement h g a t still j.val q) :
      ∀ s, w.lidPlacement h g a s still i.val p = w.lidPlacement h g a s still j.val q := by
    have hp' : p ∈ c.source h .lid := hi ▸ hp
    simp only [hi,lidPlacement,ite_true,ite_eq_right hj] at he
    have heq : proj w.hingeAngle (p.1-a) = 0 := by
      rw [hStay j.val hj q hq] at he
      by_cases hq' : ready j.val
      · rw [ite_eq_left hq'] at he
        rcases ht.2.eq_or_lt with e | e
        · rw [e,hEnd p hp'] at he
          have hv : c.valid .lid := hi ▸ hV _ i.property
          have ⟨_,hL⟩ := (w.exact_identification hh hv
            (hV _ j.property) hp' hq (hE he))
          exact w.lid_axis_of_linked hh ha hj hL
        · exact lidSwing_avoids_carrier hh ⟨ht.1,e⟩ (he.symm ▸ hPlane _)
      · rw [ite_eq_right hq'] at he
        exact lidSwing_avoids_original hh ht ha (layer_mem.mp hp').1 (he.symm ▸ hin _ j.property hq)
    have he' := (stillLid hp' heq t).symm.trans (show
      w.lidPlacement h g a t still .lid p = still j.val q from by simp [lidPlacement,he])
    intro s
    rw [hi,stillLid hp' heq s]
    simpa only [lidPlacement,ite_eq_right hj] using he'
  refine { position := fun t i => w.lidPlacement h g a t still i.val
           continuous := ?_
           allowed := ?_
           start := fun _ _ _ => rfl
           finish := fun _ _ _ => rfl
           contacts := ?_ }
  · intro i
    by_cases hi : i.val = .lid
    · simp only [lidPlacement,ite_eq_left hi]
      have hc : Continuous (fun z : ℝ × Space => (z.1,z.2.1)) := by fun_prop
      exact ((lidSwing_continuous (g := g) (x := w.hingeAngle) hh a).comp hc).continuousOn
    · simp only [lidPlacement,ite_eq_right hi]
      exact (hC _ i.property hi).comp continuous_snd.continuousOn (fun _ hz => hz.2)
  · intro t ht
    constructor
    · intro i p hp q hq
      by_cases hi : i.val = .lid
      · simp only [lidPlacement,ite_eq_left hi]
        have hp' : p ∈ c.source h .lid := hi ▸ (show p ∈ c.source h i.val from hp)
        have hq' : q ∈ c.source h .lid := hi ▸ (show q ∈ c.source h i.val from hq)
        rw [lidSwing_rigid hh ht]
        simp only [square,Prod.fst_sub,Prod.snd_sub,(layer_mem.mp hp').2,(layer_mem.mp hq').2,
          sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]
      · simpa only [lidPlacement,ite_eq_right hi] using hStart.1 i p hp q hq
    · intro i j e p hp
      have h0 := hStart.2 i j e p hp
      obtain ⟨_,edge⟩ := hR _ _ e
      have fixed (hx : p ∈ c.source h .lid ∩ c.source h w.socket) (s : ℝ) :
          w.lidPlacement h g a s still .lid p = p := by
        rw [w.socket_edge hh] at hx
        obtain ⟨q,hq,rfl⟩ := hx
        apply stillLid
        · exact layer_mem.mpr ⟨hq.1,rfl⟩
        · change proj w.hingeAngle (q-a) = 0
          rw [proj_sub,(ha.2 _ hq.1).antisymm (hq.2 _ ha.1),sub_self]
      have step {u v : FaceId} {S : Patch} (edge : w.Retain v u S)
          (hx : p ∈ c.source h u ∩ c.source h v)
          (hz : w.lidPlacement h g a 0 still u p = w.lidPlacement h g a 0 still v p) :
          w.lidPlacement h g a t still u p = w.lidPlacement h g a t still v p := by
        cases edge with
        | bottom => simpa [lidPlacement] using hz
        | start => simpa [lidPlacement] using hz
        | next => simpa [lidPlacement] using hz
        | cap =>
          have hn : w.socket ≠ .lid := by unfold socket; split <;> simp
          have hf := fixed ⟨hx.2,hx.1⟩ t
          have h0' := fixed ⟨hx.2,hx.1⟩ 0
          simp only [lidPlacement,ite_true,ite_eq_right hn] at hf h0' hz ⊢
          exact hz.trans (h0'.trans hf.symm)
      exact step edge hp h0
  · intro s hs t ht hst i j p hp q hq he
    rcases ht.1.eq_or_lt with e | e
    · have es : s = t := le_antisymm hst (e ▸ hs.1)
      simpa only [es] using he
    by_cases hi : i.val = .lid
    · by_cases hj : j.val = .lid
      · have ep : p = q := by
          have hd := congrArg (fun r => square
            (w.lidPlacement h g a t still i.val p-r)) he
          simp only [sub_self,lidPlacement,ite_eq_left hi,ite_eq_left hj,
            lidSwing_rigid hh ht] at hd
          have ep : p.1 = q.1 := sub_eq_zero.mp (sq_zero.mp (by
            rw [show square (0 : Space) = 0 by simp [square,FanMotion.sq]] at hd
            exact hd.symm))
          have hp' : p ∈ c.source h .lid := hi ▸ (show p ∈ c.source h i.val from hp)
          have hq' : q ∈ c.source h .lid := hj ▸ (show q ∈ c.source h j.val from hq)
          exact (atLid hp').trans ((congrArg (lift h) ep).trans (atLid hq').symm)
        simp only [lidPlacement,ite_eq_left hi,ite_eq_left hj,ep]
      · exact cross i j hi hj hp hq ⟨e,ht.2⟩ he s
    · by_cases hj : j.val = .lid
      · exact (cross j i hj hi hq hp ⟨e,ht.2⟩ he.symm s).symm
      · simpa only [lidPlacement,ite_eq_right hi,ite_eq_right hj] using he

def blockPlacement (h : ℝ) (E : Point → Space) (ready : FaceId → Prop) (i : FaceId) (p : Space) : Space := by
  classical
  exact if ready i then E (w.placeMap h i p) else p

theorem open_lid {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hh : 0 < h) (ha : Supports c.A w.hingeAngle a)
    (E : Point → Space) (hE : Function.Injective E) (hc : Continuous E)
    (ready : FaceId → Prop) (hNo : ¬ready .lid)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hPlane : ∀ q, proj w.hingeAngle ((E q).1-a) = g*(((E q).2-h)/h))
    (hEnd : ∀ p ∈ c.source h .lid,
      lidSwing h g w.hingeAngle a 1 p.1 = E (w.placeMap h .lid p))
    (hStart : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
      (fun i => w.blockPlacement h E ready i.val)) :
    Nonempty (FaceMotion (c := c) h valid R (w.blockPlacement h E ready)
      (w.blockPlacement h E (fun i => i = .lid ∨ ready i))) := by
  classical
  let still := w.blockPlacement h E ready
  have hs (i : FaceId) (p : Space) (hp : p ∈ c.source h i) :
      w.lidPlacement h g a 0 still i p = still i p := by
    by_cases hi : i = .lid
    · subst i
      simp only [lidPlacement,ite_true,lidSwing_initial,still,blockPlacement,ite_eq_right hNo]
      exact Prod.ext rfl (layer_mem.mp hp).2.symm
    · simp only [lidPlacement,ite_eq_right hi]
  let motion := w.lidPhase hh ha E hE still ready hV hR hin
    (fun i hv _ => by
      change ContinuousOn (fun p => w.blockPlacement h E ready i p) (c.source h i)
      by_cases hi : ready i
      · simp only [blockPlacement,ite_eq_left hi]
        exact (hc.comp (w.develops hh (hV _ hv)).1.continuous_point).continuousOn
      · simp only [blockPlacement,ite_eq_right hi]
        exact continuous_id.continuousOn)
    (fun _ _ _ _ => rfl) hPlane hEnd
    (admissible_congr hStart (fun i p hp => (hs i.val p hp).symm))
  refine ⟨motion.retarget (fun i p hp => hs i.val p hp) ?_⟩
  intro i p hp
  by_cases hi : i.val = .lid
  · simp only [lidPlacement,blockPlacement,hi,ite_true,true_or]
    exact hEnd p (hi ▸ (show p ∈ c.source h i.val from hp))
  · simp only [lidPlacement,still,blockPlacement,hi,false_or,ite_false]

end Prismatoid.Plan

end

/-! ## PrismatoidBloomForward -/

/-!
The rolling table travels along the leading fan. The completed
block changes at each triangle, with the lid added at the first
one. Every crossing hinge is the incoming rib of the next triangle.
-/

noncomputable section

namespace Prismatoid.Wing

open Set Real Solid Petals Sectors ArcTest Coordinates Development Events Native Bloom

variable {c : Chart} {w : Plan c} (u : Wing w) {h l y : ℝ}

def forwardReady (x : ℝ) (Lid : Prop) (i : FaceId) : Prop :=
  (i = .lid → Lid) ∧ ¬∃ z, u.fan.takes z ∧ x < z ∧ i = .upper (u.angle z)

theorem forwardReady_upper (x : ℝ) (Lid : Prop) {v : Wing w} {z : ℝ} (hz : v.fan.takes z) :
    u.forwardReady x Lid (.upper (v.angle z)) ↔ (u = v → z ≤ x) := by
  constructor
  · intro h e
    subst v
    exact le_of_not_gt (fun he => h.2 ⟨z,hz,he,rfl⟩)
  · refine fun he => ⟨by simp,?_⟩
    rintro ⟨q,hq,hlt,hEq⟩
    obtain ⟨e,rfl⟩ := w.upper_labels hq hz (FaceId.upper.inj hEq).symm
    exact hlt.not_ge (he e)

theorem forwardReady_socket (hu : u.leads) (x : ℝ) (Lid : Prop) :
    u.forwardReady x Lid w.socket ↔ w.η ≤ x := by
  rw [Plan.socket,ite_eq_left hu.1.2,← show u.angle w.η = w.η from congrFun (u.leading_frame hu).2 w.η,
    u.forwardReady_upper x Lid (u.leads_takes hu)]
  simp [(u.leading_frame hu).2]

def forwardPlace (h x : ℝ) (Lid : Prop) (i : FaceId) (p : Space) : Space := by
  classical
  exact if u.forwardReady x Lid i then u.rollingPlane h x (w.placeMap h i p) else p

theorem forward_cut (hh : 0 < h) (hu : u.leads) (hy : u.fan.takes y)
    (hl : u.fan.L ≤ l) (hly : l < y)
    (hgap : ∀ i ∈ u.fan.s, i < y → i ≤ l) (Lid : Prop)
    (hLid : Lid ↔ w.η ≤ l) {i j : FaceId} (hij : w.parent i j)
    (hcut : ¬(u.forwardReady l Lid i ↔ u.forwardReady l Lid j)) :
    (i = .upper (u.angle y) ∨ j = .upper (u.angle y)) ∧
      c.source h i ∩ c.source h j ⊆ u.incomingRib h y := by
  have hbottom (n : Point) : u.forwardReady l Lid (.bottom n) := by
    simp [forwardReady]
  obtain ⟨_,he⟩ := hij
  cases he with
  | bottom x hx =>
    exact (hcut (iff_of_true (by simp [forwardReady]) (hbottom _))).elim
  | start v z hz hf =>
    have hm := u.forwardReady_upper l Lid hz
    have hn : ¬u.forwardReady l Lid (.upper (v.angle z)) := fun e => hcut
      (iff_of_true (hbottom _) e)
    have huv : u = v := by
      by_contra h
      exact hn (hm.mpr fun e => (h e).elim)
    subst v
    have hzl : l < z := lt_of_not_ge (fun hz' => hn (hm.mpr fun _ => hz'))
    have ez : z = y := (le_of_not_gt fun e => hly.not_ge ((hf _ hy.1 e).trans hl)).antisymm
      (le_of_not_gt fun e => hzl.not_ge (hgap _ hz.1 e))
    subst z
    refine ⟨Or.inr rfl,?_⟩
    rw [c.source_bottom h u.anchor_mem,← u.at_left,inter_comm]
    change wall c.B c.A h (u.angle y) ∩ wall c.B c.A h (u.angle u.fan.L) ⊆ _
    rw [u.common_wall hh hz le_rfl hz.2.1 hf]
    exact Subset.rfl
  | next v z t hf =>
    have hz := u.forwardReady_upper l Lid hf.prev
    have ht := u.forwardReady_upper l Lid hf.next
    have huv : u = v := by
      by_contra h
      exact hcut (hz.trans (iff_of_true (fun e => (h e).elim) (fun e => (h e).elim)) |>.trans ht.symm)
    subst v
    have hzt : z ≤ l ∧ l < t := by
      by_contra hn
      apply hcut
      rw [hz,ht]
      have h' : z ≤ l ↔ t ≤ l := ⟨fun e => le_of_not_gt (fun f => hn ⟨e,f⟩),
        fun e => hf.order.le.trans e⟩
      exact ⟨fun e _ => h'.mp (e rfl),fun e _ => h'.mpr (e rfl)⟩
    have et : t = y := (le_of_not_gt fun e => hly.not_ge ((hf.gap _ hy.1 e).trans hzt.1)).antisymm
      (le_of_not_gt fun e => hzt.2.not_ge (hgap _ hf.next.1 e))
    subst t
    refine ⟨Or.inr rfl,?_⟩
    rw [inter_comm]
    change wall c.B c.A h (u.angle y) ∩ wall c.B c.A h (u.angle z) ⊆ _
    rw [u.common_wall hh hy hf.prev.2.1.le hf.order hf.gap]
    exact Subset.rfl
  | cap =>
    exact (hcut ((u.forwardReady_socket hu l Lid).trans
      (hLid.symm.trans (by simp [forwardReady])))).elim

theorem forward_step {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hh : 0 < h) (hu : u.leads) (hy : u.fan.takes y) (hl : u.fan.L ≤ l) (hly : l < y)
    (hgap : ∀ i ∈ u.fan.s, i < y → i ≤ l) (Lid : Prop) (hLid : Lid ↔ w.η ≤ l)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h) :
    Nonempty (Plan.FaceMotion (c := c) h valid R (u.forwardPlace h l Lid) (u.forwardPlace h y Lid)) := by
  classical
  have hn := fun e => hly.not_ge ((u.forwardReady_upper l Lid hy).mp e rfl)
  let motion := u.travelRoll (u.forwardReady l Lid) hh hy hl hly hgap hV hR hin hn
    (fun _ _ e x => u.forward_cut hh hu hy hl hly hgap Lid hLid e x)
  refine ⟨motion.retarget ?_ ?_⟩
  · intro i p _
    simp [rollPlacement,rollAngle,forwardPlace]
  · intro i p hp
    simp only [rollPlacement,rollAngle,one_mul,add_sub_cancel,forwardPlace]
    by_cases hi : u.forwardReady l Lid i.val
    · have he : u.forwardReady y Lid i.val :=
        ⟨hi.1,fun ⟨q,hq,hlt,e⟩ => hi.2 ⟨q,hq,hly.trans hlt,e⟩⟩
      simp only [ite_eq_left hi,ite_eq_left he]
    · by_cases hj : u.forwardReady y Lid i.val
      · have he : ∃ q, u.fan.takes q ∧ l < q ∧ i.val = .upper (u.angle q) := by
          by_contra he
          exact hi ⟨hj.1,he⟩
        obtain ⟨q,hq,hql,he⟩ := he
        have eq : q = y := (le_of_not_gt (fun e => hj.2 ⟨q,hq,e,he⟩)).antisymm
          (le_of_not_gt fun e => hql.not_ge (hgap _ hq.1 e))
        subst q
        simp only [ite_eq_right hi,ite_eq_left hj]
        rw [he]
        have hp' : p ∈ c.source h (.upper (u.angle y)) := he ▸ (show p ∈ c.source h i.val from hp)
        exact (u.rollingPlane_native hh hy hp').symm
      · simp only [ite_eq_right hi,ite_eq_right hj]

theorem forward_tail {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hh : 0 < h) (hu : u.leads) (hy : u.fan.takes y)
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h)
    (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hStart : admissible (fun i : Subtype valid => c.source h i.val)
      (fun i j => R i.val j.val) (fun i => u.forwardPlace h w.η True i.val)) :
    Nonempty (Plan.FaceMotion (c := c) h valid R (u.forwardPlace h w.η True) (u.forwardPlace h y True)) := by
  have hmin {x : ℝ} (hx : u.fan.takes x) : w.η ≤ x :=
    le_of_not_gt fun e => hx.2.1.not_ge (u.first_hinge hu _ hx.1 e)
  apply u.along_path _ ?_ ?_ hy
  · intro x hx hf
    have e : x = w.η := (le_of_not_gt fun e =>
      (u.leads_takes hu).2.1.not_ge (hf _ (u.leads_takes hu).1 e)).antisymm (hmin hx)
    subst x
    refine ⟨MotionBetween.constant hStart ?_⟩
    classical
    intro i
    change ContinuousOn (fun p => u.forwardPlace h w.η True i.val p) (c.source h i.val)
    by_cases hi : u.forwardReady w.η True i.val
    · simp only [forwardPlace,ite_eq_left hi]
      exact ((u.rollingPlane_continuous hh).comp
        (continuous_const.prodMk (w.develops hh (hV _ i.property)).1.continuous_point)).continuousOn
    · simp only [forwardPlace,ite_eq_right hi]
      exact continuous_id.continuousOn
  · intro z x hf ⟨m⟩
    obtain ⟨step⟩ := u.forward_step hh hu hf.next hf.prev.2.1.le hf.order hf.gap True
      (iff_of_true trivial (hmin hf.prev)) hV hR hin
    exact ⟨m.concatenate step (fun i => hclosed i.val i.property)⟩

end Prismatoid.Wing

namespace Prismatoid.Plan

open Set Real Solid Petals Sectors ArcTest Coordinates Development Reversal Events Native Bloom

variable {c : Chart} (w : Plan c) {h : ℝ} {a b : Point}

theorem socket_support_point (hh : 0 < h) (ha : Supports c.A w.hingeAngle a) :
    lift h a ∈ c.source h .lid ∩ c.source h w.socket := by
  rw [w.socket_edge hh]
  exact ⟨a,ha,rfl⟩

theorem leading_lid_plane (hh : 0 < h) {u : Wing w} (hu : u.leads)
    (ha : Supports c.A w.η a) (q : Point) :
    proj w.hingeAngle ((u.rollingPlane h w.η q).1-a) =
      FanMotion.support u.fan.upper w.η * (((u.rollingPlane h w.η q).2-h)/h) := by
  have hx : w.hingeAngle = w.η := ite_eq_left hu.1.2
  have hp := (u.leading_frame hu).1
  have hg : FanMotion.support u.fan.upper w.η = proj w.η (a-u.fan.b) := by
    rw [(u.leading hu).2.2,(u.leading hu).2.1]
    exact FanMotion.support_eq (rel_support w.b ha)
  simp only [hx,Wing.rollingPlane,Wing.over,hp,id_eq]
  exact onPlane_top_equation hh hg.symm

theorem leading_lid_end (hh : 0 < h) {u : Wing w} (hu : u.leads)
    (ha : Supports c.A w.η a) (p : Space) :
    lidSwing h (FanMotion.support u.fan.upper w.η) w.hingeAngle a 1 p.1 =
      u.rollingPlane h w.η (w.placeMap h .lid p) := by
  have hx : w.hingeAngle = w.η := ite_eq_left hu.1.2
  have hp := (u.leading_frame hu).1
  have hs : w.socket = .upper (u.angle w.η) := by
    rw [socket,ite_eq_left hu.1.2,(u.leading_frame hu).2,id_eq]
  have ha' : Supports c.A w.hingeAngle a := hx.symm ▸ ha
  have hmem := w.socket_support_point hh ha'
  have hw : lift h a ∈ c.source h (.upper (u.angle w.η)) := hs ▸ hmem.2
  have hFix := u.rollingPlane_native hh (u.leads_takes hu) hw
  rw [← hs,← w.socket_agree hh (by rw [← w.socket_edge hh]; exact hmem),
    w.place_lid] at hFix
  simp only [Wing.rollingPlane,Wing.over,hp,id_eq,u.leading_turn hh hu] at hFix
  rw [hx,lidSwing_final,w.place_lid]
  simp only [Wing.rollingPlane,Wing.over,hp,id_eq,u.leading_turn hh hu]
  exact (lid_in_carrier hh (w.sigma_eq h) hFix p.1).symm

theorem shared_lid_end (hh : 0 < h) (he : w.η = 0) (hb : Supports c.B 0 b)
    (ha : Supports c.A 0 a) (p : Space) :
    lidSwing h (score c.B c.A 0) w.hingeAngle a 1 p.1 =
      onPlane h (score c.B c.A 0) 0 b (w.placeMap h .lid p) := by
  have hx : w.hingeAngle = 2*π := by simp [hingeAngle,FanChain.Fan.lifted,he]
  have hs : w.socket = .bottom (normal 0) := by simp [socket,he]
  have ha' : Supports c.A w.hingeAngle a := hx.symm ▸ supports_end.mpr ha
  have hmem := w.socket_support_point hh ha'
  have hp : lift h a ∈ wall c.B c.A h 0 := by
    rw [← c.source_bottom h c.base.list.start,← hs]
    exact hmem.2
  have hFix := native_inverse hh hb hp
  rw [← w.place_bottom h c.base.list.start,← hs,
    ← w.socket_agree hh (by rw [← w.socket_edge hh]; exact hmem),w.place_lid] at hFix
  have htwist (p : Point) : twist b 0 0 p = p := by
    rw [twist,point_frame,add_sub_cancel]
  have hEq : w.σ h = (0 : ℝ)+0 := by rw [w.sigma_shared h he,zero_add]
  have hFix' : onPlane h (score c.B c.A 0) 0 b (twist b 0 0 (reflect (w.σ h) (c.v h) a)) =
      lift h a := by rw [htwist]; exact hFix
  have h := lid_in_carrier hh hEq hFix' p.1
  rw [htwist] at h
  rw [hx,lidSwing_end,lidSwing_final,w.place_lid]
  exact h.symm

theorem rootReady_bottom (x : ℝ) (hx : x ∈ c.t) :
    w.rootReady w.rootWings (.bottom (normal x)) := by
  by_cases e : normal x = normal 0
  · exact Or.inr (Or.inl (congrArg FaceId.bottom e))
  · exact Or.inl ((w.tableReady_bottom x hx).mpr e)

theorem rootReady_upper {v : Wing w} {z : ℝ} (hz : v.fan.takes z) :
    w.rootReady w.rootWings (.upper (v.angle z)) ↔ ¬v.leads := by
  constructor
  · rintro (e | e | ⟨u,hu,hz'⟩)
    · exact fun h => (w.tableReady_upper v hz |>.mp e) (congrArg normal (v.anchor_leading h))
    · cases e
    · rw [(u.phase_owner_of_upper hz).mp hz'] at hu
      exact ((w.mem_rootWings v).mp hu).2
  · intro h
    by_cases he : normal v.anchor = normal 0
    · exact Or.inr (Or.inr ⟨v,(w.mem_rootWings v).mpr ⟨he,h⟩,z,hz,rfl⟩)
    · exact Or.inl ((w.tableReady_upper v hz).mpr he)

theorem rootReady_lid : ¬w.rootReady w.rootWings .lid := by
  rintro (e | e | ⟨u,_,z,hz,he⟩)
  · exact w.tableReady_lid e
  · cases e
  · cases he

theorem rootReady_forward {u : Wing w} (hu : u.leads) {i : FaceId} (hi : c.valid i) :
    w.rootReady w.rootWings i ↔ u.forwardReady 0 False i := by
  cases i with
  | base => exact iff_of_true (Or.inl (Or.inl rfl)) (by simp [Wing.forwardReady])
  | bottom n =>
    obtain ⟨x,hx,rfl⟩ := hi
    exact iff_of_true (w.rootReady_bottom _ hx) (by simp [Wing.forwardReady])
  | lid =>
    exact iff_of_false w.rootReady_lid (fun e => e.1 rfl)
  | upper x =>
    obtain ⟨v,hz,_⟩ := Wing.covered w hi.1 hi.2
    rw [← v.angle_twice x,w.rootReady_upper hz,u.forwardReady_upper 0 False hz]
    have eq (hv : v.leads) : u = v := by
      have e := (congrFun (u.leading_frame hu).2 w.η).trans
        (congrFun (v.leading_frame hv).2 w.η).symm
      exact (w.upper_labels (u.leads_takes hu) (v.leads_takes hv) e).1
    exact ⟨fun hn h => (hn (h ▸ hu)).elim,
      fun ht hv => (v.fan.start.trans_lt hz.2.1).not_ge (ht (eq hv))⟩

theorem rootReady_shared (he : w.η = 0) {i : FaceId} (hi : c.valid i) :
    w.rootReady w.rootWings i ↔ i ≠ .lid := by
  cases i with
  | base => exact iff_of_true (Or.inl (Or.inl rfl)) (by simp)
  | bottom n =>
    obtain ⟨x,hx,rfl⟩ := hi
    exact iff_of_true (w.rootReady_bottom _ hx) (by simp)
  | lid => exact iff_of_false w.rootReady_lid (fun h => h rfl)
  | upper x =>
    obtain ⟨u,hz,_⟩ := Wing.covered w hi.1 hi.2
    rw [← u.angle_twice x,w.rootReady_upper hz]
    exact iff_of_true (fun hu => hu.1.2.ne' he) (by simp)

theorem root_to_leading {u : Wing w} (hu : u.leads) (hb : Supports c.B 0 b)
    {i : FaceId} (hi : c.valid i) (p : Space) :
    w.rootPlacement h b w.rootWings i p = u.forwardPlace h 0 False i p := by
  classical
  have hL := (u.leading hu).1
  have ha := u.anchor_leading hu
  have e (q : Point) : u.rollingPlane h 0 q = onPlane h (score c.B c.A 0) 0 b q := by
    have hb' : Supports c.B 0 u.o.b := ha ▸ u.base_vertex
    rw [← hL,u.rollingPlane_at_anchor,ha]
    rw [hL]
    exact onPlane_change_pivot _ _ _ _ _ _ ((hb.2 _ hb'.1).antisymm (hb'.2 _ hb.1))
  simp only [rootPlacement,Wing.forwardPlace,w.rootReady_forward hu hi,e]

theorem forward_lid_ready {u : Wing w} (x : ℝ) (i : FaceId) :
    (i = .lid ∨ u.forwardReady x False i) ↔ u.forwardReady x True i := by
  by_cases he : i = .lid
  · subst i
    simp [Wing.forwardReady]
  · simp [Wing.forwardReady,he]

set_option maxHeartbeats 800000 in
theorem chart_opening {valid : FaceId → Prop} {R : FaceId → FaceId → Prop}
    (hh : 0 < h) (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j)
    (hclosed : ∀ i, valid i → IsClosed (c.source h i))
    (hin : ∀ i, valid i → c.source h i ⊆ hull c.B c.A h) :
    ∃ E : Point → Space, (∀ p q, square (E p-E q) = FanMotion.sq (p-q)) ∧
      Nonempty (FaceMotion (c := c) h valid R (fun _ => id) (fun i p => E (w.placeMap h i p))) := by
  classical
  obtain ⟨b,hb⟩ := c.base_pt 0
  obtain ⟨a,ha⟩ := c.upper_pt 0
  obtain ⟨root⟩ := w.opening_to_root hh hb ha hV hR hclosed hin
  rcases w.eta_range.1.eq_or_lt with he | he
  · let E := onPlane h (score c.B c.A 0) 0 b
    have hx : w.hingeAngle = 2*π := by simp [hingeAngle,FanChain.Fan.lifted,← he]
    have hg : proj 0 (a-b) = score c.B c.A 0 := by rw [score_eq hb ha,difference,proj_sub]
    have had : admissible (fun i : Subtype valid => c.source h i.val) (fun i j => R i.val j.val)
        (fun i => w.blockPlacement h E (w.rootReady w.rootWings) i.val) :=
      root.finish_admissible
    have hE : Continuous E := by
      unfold E onPlane tangent proj frame
      fun_prop
    have ha' : Supports c.A w.hingeAngle a := hx.symm ▸ supports_end.mpr ha
    obtain ⟨lid⟩ := w.open_lid hh ha' E
      (onPlane_injective hh _ _ _) hE (w.rootReady w.rootWings) w.rootReady_lid
      hV hR hin (fun q => by rw [hx,proj_end]; exact onPlane_top_equation hh hg)
      (fun p _ => w.shared_lid_end hh he.symm hb ha p) had
    refine ⟨E,fun _ _ => onPlane_isometry hh,⟨root.concatenate (lid.retarget (fun _ _ _ => rfl) ?_)
      (fun i => hclosed _ i.property)⟩⟩
    intro i p _
    have e : i.val = .lid ∨ w.rootReady w.rootWings i.val := by
      rw [w.rootReady_shared he.symm (hV _ i.property)]
      exact em _
    rw [blockPlacement,ite_eq_left e]
  · obtain ⟨u,hu⟩ := w.leading_wing he
    have hL := (u.leading hu).1
    let root' : FaceMotion (c := c) h valid R (fun _ => id) (u.forwardPlace h 0 False) :=
      root.retarget (fun _ _ _ => rfl) (fun i p _ => w.root_to_leading hu hb (hV _ i.property) p)
    obtain ⟨first⟩ := u.forward_step hh hu (u.leads_takes hu) hL.le he
      (fun x hx ht => (u.first_hinge hu x hx ht).trans_eq hL) False (by simp [he.not_ge]) hV hR hin
    obtain ⟨a',ha'⟩ := c.upper_pt w.η
    have hx : w.hingeAngle = w.η := ite_eq_left he
    let E := u.rollingPlane h w.η
    have hE : Continuous E := by
      have hc : Continuous (fun p : Point => (w.η,p)) := continuous_const.prodMk continuous_id
      change Continuous ((fun z : ℝ × Point => u.rollingPlane h z.1 z.2) ∘
        (fun p : Point => (w.η,p)))
      exact (u.rollingPlane_continuous hh).comp hc
    obtain ⟨lid⟩ := w.open_lid hh (hx.symm ▸ ha') E (u.rollingPlane_injective hh)
      hE
      (u.forwardReady w.η False) (fun e => e.1 rfl)
      hV hR hin (w.leading_lid_plane hh hu ha') (fun p _ => w.leading_lid_end hh hu ha' p)
      first.finish_admissible
    let lid' : FaceMotion (c := c) h valid R (u.forwardPlace h w.η False) (u.forwardPlace h w.η True) :=
      lid.retarget (fun _ _ _ => rfl) (fun i p _ => by
        change w.blockPlacement h E (fun j => j = .lid ∨ u.forwardReady w.η False j) i.val p =
          u.forwardPlace h w.η True i.val p
        simp only [blockPlacement,Wing.forwardPlace,w.forward_lid_ready _ _,E])
    let steps := u.fan.s.filter (fun x => u.fan.takes x)
    obtain ⟨y,hy,hmax⟩ := steps.exists_max_image id ⟨w.η,Finset.mem_filter.mpr
      ⟨(u.leads_takes hu).1,u.leads_takes hu⟩⟩
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨tail⟩ := u.forward_tail hh hu hy' hV hR hin hclosed lid'.finish_admissible
    let m := ((root'.concatenate first (fun i => hclosed _ i.property)).concatenate lid'
      (fun i => hclosed _ i.property)).concatenate tail (fun i => hclosed _ i.property)
    refine ⟨u.rollingPlane h y,u.rollingPlane_rigid hh,⟨m.retarget (fun _ _ _ => rfl) ?_⟩⟩
    intro i p _
    have he : u.forwardReady y True i.val := by
      refine ⟨fun _ => trivial,?_⟩
      rintro ⟨x,hx,hlt,_⟩
      exact hlt.not_ge (hmax x (Finset.mem_filter.mpr ⟨hx.1,hx⟩))
    rw [Wing.forwardPlace,ite_eq_left he]

end Prismatoid.Plan

end

/-! ## PrismatoidBloomPanel -/

/-!
A flat face placement extends back to an isometric copy of the
whole plane. This is useful when the unfolded portion of a net lies
in the current supporting plane during a roll.
-/

noncomputable section

namespace Prismatoid.Solid.Panel

open Set Euclid

variable {K W : Set Space} {F : Space → Point} (P : Panel K W F)

theorem back_mem {p : Point} (hp : p ∈ F '' W) : P.back p ∈ W := by
  obtain ⟨q,hq,rfl⟩ := hp
  rw [P.back_on hq]
  exact hq

theorem square_scale (r : ℝ) (p : Space) : square (r • p) = r^2 * square p := by
  simp [square,FanMotion.sq]
  ring

theorem planar_square_scale (r : ℝ) (p : Point) : FanMotion.sq (r • p) = r^2 * FanMotion.sq p := by
  simp [FanMotion.sq]
  ring

theorem back_rigid (p q : Point) : square (P.back p-P.back q) = FanMotion.sq (p-q) := by
  obtain ⟨o,ho⟩ := P.body.inside
  obtain ⟨t,ht,hp,hq⟩ := Aff.small ho p q
  let a := o+t • (p-o)
  let b := o+t • (q-o)
  have hr := P.rigid _ (P.back_mem hp) _ (P.back_mem hq)
  rw [P.project,P.project] at hr
  change FanMotion.sq (a-b) = square (P.back a-P.back b) at hr
  have h₁ : a-b = t • (p-q) := by
    simp only [a,b,add_sub_add_left_eq_sub,← smul_sub,sub_sub_sub_cancel_right]
  have h₂ : P.back a-P.back b = t • (P.back p-P.back q) := by
    change P.back (o+t • (p-o))-P.back (o+t • (q-o)) = _
    rw [P.back_aff.step,P.back_aff.step,add_sub_add_left_eq_sub,
      ← smul_sub,sub_sub_sub_cancel_right]
  rw [h₁,h₂,planar_square_scale,square_scale] at hr
  exact (mul_left_cancel₀ (pow_ne_zero _ ht.ne') hr).symm

theorem back_isometry : Isometry (xyz ∘ P.back ∘ xy.symm) := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨p,rfl⟩ := xy.surjective p
  obtain ⟨q,rfl⟩ := xy.surjective q
  simp only [Function.comp_apply,Homeomorph.symm_apply_apply,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [xy_sub,xyz_sub,xy_sq,xyz_sq,P.back_rigid]

def planeEmbedding : Spec.Plane →ᵃⁱ[ℝ] Spec.Space :=
  P.back_isometry.affineIsometryOfStrictConvexSpace

end Prismatoid.Solid.Panel

end

/-! ## PrismatoidBloomSweep -/

/-!
A supporting-plane sweep around a hinge in a real inner product
space. The outward sides of the two supporting planes specify the
short rotation. The separating inequalities concern all points of
the moving plane, even when the patch extends beyond the axis.
-/

noncomputable section

namespace Prismatoid.Bloom

open Set
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A directed hinge and the two unit directions perpendicular
to it in the endpoint planes. Each supporting functional vanishes
on its own plane. The crossed signs specify consistent unfolding
orientations. -/
structure SupportingSweep (K : Set V) where
  origin : V
  axis : V
  start : V
  finish : V
  axis_unit : ‖axis‖ = 1
  start_unit : ‖start‖ = 1
  finish_unit : ‖finish‖ = 1
  start_perp : ⟪axis,start⟫ = 0
  finish_perp : ⟪axis,finish⟫ = 0
  first : V →L[ℝ] ℝ
  last : V →L[ℝ] ℝ
  first_axis : first axis = 0
  last_axis : last axis = 0
  first_start : first start = 0
  last_finish : last finish = 0
  first_finish : 0 < first finish
  last_start : last start < 0
  first_support : ∀ p ∈ K, first (p-origin) ≤ 0
  last_support : ∀ p ∈ K, last (p-origin) ≤ 0

namespace SupportingSweep

variable {K : Set V} (s : SupportingSweep K)

def blend (t : ℝ) : V := (1-t) • s.start + t • s.finish

theorem blend_ne_zero (t : ℝ) : s.blend t ≠ 0 := by
  intro he
  have h := congrArg s.first he
  simp only [blend,map_add,map_smul,s.first_start,smul_eq_mul,mul_zero,zero_add,map_zero] at h
  have ht : t = 0 := (mul_eq_zero.mp h).resolve_right s.first_finish.ne'
  have hne : s.start ≠ 0 := by
    intro e
    have hu := s.start_unit
    rw [e,norm_zero] at hu
    exact zero_ne_one hu
  exact hne (by simpa [blend,ht] using he)

def direction (t : ℝ) : V := ‖s.blend t‖⁻¹ • s.blend t

theorem unit (t : ℝ) : ‖s.direction t‖ = 1 := by
  have hn : 0 < ‖s.blend t‖ := norm_pos_iff.mpr (s.blend_ne_zero t)
  simp [direction,norm_smul,hn.ne']

theorem perpendicular (t : ℝ) : ⟪s.axis,s.direction t⟫ = 0 := by
  simp only [direction,blend,real_inner_smul_right,inner_add_right,s.start_perp,s.finish_perp,
    mul_zero,add_zero]

def place (t u v : ℝ) : V := s.origin + u • s.axis + v • s.direction t

theorem continuous_place :
    Continuous (fun z : ℝ × (ℝ × ℝ) => s.place z.1 z.2.1 z.2.2) := by
  have hb : Continuous s.blend := by unfold blend; fun_prop
  have hn : Continuous (fun t => ‖s.blend t‖⁻¹) :=
    hb.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (s.blend_ne_zero t))
  have hd : Continuous s.direction := hn.smul hb
  unfold place
  fun_prop

theorem place_zero (u v : ℝ) : s.place 0 u v = s.origin + u • s.axis + v • s.start := by
  simp [place,direction,blend,s.start_unit]

theorem place_one (u v : ℝ) : s.place 1 u v = s.origin + u • s.axis + v • s.finish := by
  simp [place,direction,blend,s.finish_unit]

theorem axis_fixed (t u : ℝ) : s.place t u 0 = s.origin + u • s.axis := by
  simp [place]

/-- Euclidean distance within the moving plane is constant. -/
theorem rigid (t u v u' v' : ℝ) :
    dist (s.place t u v) (s.place t u' v') ^ 2 = (u-u')^2 + (v-v')^2 := by
  have he : s.place t u v - s.place t u' v' =
      (u-u') • s.axis + (v-v') • s.direction t := by
    simp only [place,sub_smul]
    abel
  rw [dist_eq_norm,he,norm_add_sq_real,norm_smul,norm_smul,s.axis_unit,s.unit]
  simp only [real_inner_smul_left,real_inner_smul_right,s.perpendicular,mul_zero,
    mul_one,add_zero,Real.norm_eq_abs,sq_abs]

/-- In the open step the moving plane can meet the solid only
on the axis. This uses the two crossed support inequalities. -/
theorem contact_on_axis {t u v : ℝ} (ht : t ∈ Ioo 0 1) (hp : s.place t u v ∈ K) :
    v = 0 := by
  have hnorm : 0 < ‖s.blend t‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (s.blend_ne_zero t))
  have hdiff : s.place t u v - s.origin = u • s.axis + v • s.direction t := by
    unfold place
    abel
  rcases lt_trichotomy 0 v with hv | hv | hv
  · have h := s.first_support _ hp
    rw [hdiff] at h
    simp only [direction,blend,map_add,map_smul,smul_eq_mul,s.first_axis,s.first_start,
      mul_zero,zero_add] at h
    exact (h.not_gt (mul_pos hv (mul_pos hnorm (mul_pos ht.1 s.first_finish)))).elim
  · exact hv.symm
  · have h := s.last_support _ hp
    rw [hdiff] at h
    simp only [direction,blend,map_add,map_smul,smul_eq_mul,s.last_axis,s.last_finish,
      mul_zero,zero_add,add_zero] at h
    exact (h.not_gt (mul_pos_of_neg_of_neg hv (mul_neg_of_pos_of_neg hnorm
      (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) s.last_start)))).elim

/-- Except at the endpoint that makes it coplanar, a moving patch
meets even the entire first plane only at the hinge line. -/
theorem contact_first_plane {t u v : ℝ} (ht : t ≠ 0)
    (hp : s.first (s.place t u v-s.origin) = 0) : v = 0 := by
  have hdiff : s.place t u v-s.origin = u • s.axis + v • s.direction t := by
    unfold place
    abel
  rw [hdiff] at hp
  simp only [direction,blend,map_add,map_smul,smul_eq_mul,s.first_axis,s.first_start,
    mul_zero,zero_add] at hp
  exact (mul_eq_zero.mp hp).resolve_right (mul_ne_zero
    (inv_ne_zero (norm_ne_zero_iff.mpr (s.blend_ne_zero t))) (mul_ne_zero ht s.first_finish.ne'))

/-- A moving patch meets the entire last plane only at the hinge
line until the sweep finishes. -/
theorem contact_last_plane {t u v : ℝ} (ht : t ≠ 1)
    (hp : s.last (s.place t u v-s.origin) = 0) : v = 0 := by
  have hdiff : s.place t u v-s.origin = u • s.axis + v • s.direction t := by
    unfold place
    abel
  rw [hdiff] at hp
  simp only [direction,blend,map_add,map_smul,smul_eq_mul,s.last_axis,s.last_finish,
    mul_zero,zero_add,add_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_right (mul_ne_zero
    (inv_ne_zero (norm_ne_zero_iff.mpr (s.blend_ne_zero t)))
    (mul_ne_zero (sub_ne_zero.mpr ht.symm) s.last_start.ne))

end SupportingSweep

end Prismatoid.Bloom

end

/-! ## PrismatoidBloomRoll -/

/-!
A roll puts an already flat block in the next supporting plane.
In coordinates attached to the solid, that block moves and the
remaining solid stays fixed. A stationary patch in the target
plane, such as a backward fan, also stays clear of the block in
the open step.
-/

noncomputable section

namespace Prismatoid.Bloom.SupportingSweep

open Set

variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {K : Set V} (s : SupportingSweep K)

def rollPlace (moving : Set I) (uv : I → V → ℝ × ℝ) (still : I → V → V)
    (t : ℝ) (i : I) (p : V) : V := by
  classical
  exact if i ∈ moving then s.place t (uv i p).1 (uv i p).2 else still i p

theorem rollPlace_moving {moving : Set I} {uv : I → V → ℝ × ℝ} {still : I → V → V}
    {i : I} (hi : i ∈ moving) (t : ℝ) (p : V) :
    s.rollPlace moving uv still t i p = s.place t (uv i p).1 (uv i p).2 := by
  classical
  rw [rollPlace,ite_eq_left hi]

theorem rollPlace_still {moving : Set I} {uv : I → V → ℝ × ℝ} {still : I → V → V}
    {i : I} (hi : i ∉ moving) (t : ℝ) (p : V) :
    s.rollPlace moving uv still t i p = still i p := by
  classical
  rw [rollPlace,ite_eq_right hi]

variable {P : I → Set V} {moving : Set I} {uv : I → V → ℝ × ℝ}
variable {still : I → V → V}

theorem roll_cross_contact {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {i j : I} {p q : V}
    (hi : i ∈ moving) (hj : j ∉ moving)
    (hstill : still j q ∈ K ∨ s.last (still j q-s.origin) = 0)
    (he : s.rollPlace moving uv still t i p = s.rollPlace moving uv still t j q) :
    (uv i p).2 = 0 := by
  rw [s.rollPlace_moving hi,s.rollPlace_still hj] at he
  rcases hstill with h | h
  · exact s.contact_on_axis ht (he.symm ▸ h)
  · exact s.contact_last_plane ht.2.ne (he.symm ▸ h)

theorem roll_contacts
    (hstill : ∀ i ∉ moving, ∀ p ∈ P i, still i p ∈ K ∨ s.last (still i p-s.origin) = 0)
    (hfinish : ∀ i ∈ moving, ∀ j ∉ moving, ∀ p ∈ P i, ∀ q ∈ P j,
      s.rollPlace moving uv still 1 i p = s.rollPlace moving uv still 1 j q → (uv i p).2 = 0) :
    Spec.ContactsDecrease (P := P) (s.rollPlace moving uv still) := by
  intro a ha b hb hab i j p hp q hq he
  rcases hb.1.eq_or_lt with eb | hbt
  · have e : a = b := hab.antisymm (by rw [← eb]; exact ha.1)
    rwa [e]
  have cross {i j : I} {p q : V} (hi : i ∈ moving) (hj : j ∉ moving)
      (hp : p ∈ P i) (hq : q ∈ P j)
      (he : s.rollPlace moving uv still b i p = s.rollPlace moving uv still b j q) :
      s.rollPlace moving uv still a i p = s.rollPlace moving uv still a j q := by
    have hfixed : (uv i p).2 = 0 := by
      rcases hb.2.eq_or_lt with eq | h
      · subst b; exact hfinish i hi j hj p hp q hq he
      · exact s.roll_cross_contact ⟨hbt,h⟩ hi hj (hstill j hj q hq) he
    rw [s.rollPlace_moving hi,s.rollPlace_still hj,hfixed,s.axis_fixed]
    rwa [s.rollPlace_moving hi,s.rollPlace_still hj,hfixed,s.axis_fixed] at he
  by_cases hi : i ∈ moving
  · by_cases hj : j ∈ moving
    · rw [s.rollPlace_moving hi,s.rollPlace_moving hj] at he ⊢
      have hd := s.rigid b (uv i p).1 (uv i p).2 (uv j q).1 (uv j q).2
      rw [he,dist_self,zero_pow (by decide)] at hd
      have h₁ : (uv i p).1 = (uv j q).1 := by nlinarith [sq_nonneg ((uv i p).2-(uv j q).2)]
      have h₂ : (uv i p).2 = (uv j q).2 := by nlinarith [sq_nonneg ((uv i p).1-(uv j q).1)]
      rw [h₁,h₂]
    · exact cross hi hj hp hq he
  · by_cases hj : j ∈ moving
    · exact (cross hj hi hq hp he.symm).symm
    · rw [s.rollPlace_still hi,s.rollPlace_still hj] at he ⊢
      exact he

/-- Checked composition of a supporting-plane roll with fixed
faces. The endpoint test requires that any contact at landing
with a fixed face occur on the axis. In an embedded net this is
the effect of the retained hinge separating the two blocks. -/
def rollMotion (admissible : (I → V → V) → Prop)
    (hallow : ∀ t ∈ Icc (0 : ℝ) 1, admissible (s.rollPlace moving uv still t))
    (hmove : ∀ i ∈ moving, ContinuousOn (uv i) (P i))
    (hstatic : ∀ i ∉ moving, ContinuousOn (still i) (P i))
    (hstill : ∀ i ∉ moving, ∀ p ∈ P i, still i p ∈ K ∨ s.last (still i p-s.origin) = 0)
    (hfinish : ∀ i ∈ moving, ∀ j ∉ moving, ∀ p ∈ P i, ∀ q ∈ P j,
      s.rollPlace moving uv still 1 i p = s.rollPlace moving uv still 1 j q → (uv i p).2 = 0) :
    MotionBetween P admissible (s.rollPlace moving uv still 0) (s.rollPlace moving uv still 1) where
  position := s.rollPlace moving uv still
  continuous i := by
    by_cases hi : i ∈ moving
    · simp only [s.rollPlace_moving hi]
      exact s.continuous_place.continuousOn.comp (continuous_fst.continuousOn.prodMk
        ((hmove i hi).comp continuous_snd.continuousOn (fun _ h => h.2))) (fun _ _ => mem_univ _)
    · simp only [s.rollPlace_still hi]
      exact (hstatic i hi).comp continuous_snd.continuousOn (fun _ h => h.2)
  allowed := hallow
  start _ _ _ := rfl
  finish _ _ _ := rfl
  contacts := s.roll_contacts hstill hfinish

end Prismatoid.Bloom.SupportingSweep

end

/-! ## PrismatoidBloomAbstract -/

/-!
Public statements for convex prismatoids. See the definition
of `EdgeUnfolding.Blooms` in PrismatoidBloomSpec for the motion
conditions. Lean checks the coordinate construction through the
imported proofs.
-/

noncomputable section

namespace Prismatoid.Spec

/-- A pyramid is a full-dimensional convex hull of finitely many
coplanar points and one point off their plane. -/
def IsPyramid (K : Set Space) : Prop :=
  (interior K).Nonempty ∧
    ∃ (base : Finset Space) (apex v : Space) (c : ℝ),
      K = convexHull ℝ ((base : Set Space) ∪ {apex}) ∧
      v ≠ 0 ∧ inner ℝ v apex ≠ c ∧ ∀ x ∈ base, inner ℝ v x = c

end Prismatoid.Spec

namespace Prismatoid

open Set Solid Euclid Petals Sectors ArcTest Coordinates Events

namespace Bloom

theorem graph_blooms {c : Chart} (w : Plan c) {h : ℝ} {valid : FaceId → Prop}
    {R : FaceId → FaceId → Prop} (hh : 0 < h)
    (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space)
    (M : Layout (hull c.B c.A h) valid (c.source h) R .base (w.placeMap h))
    (hV : ∀ i, valid i → c.valid i) (hR : ∀ i j, R i j → w.parent i j) :
    (M.graphNet g).Blooms := by
  obtain ⟨E,hE,⟨m⟩⟩ := w.chart_opening hh hV hR
    (fun _ hi => ((M.faces.facets hi).compact M.compact).isClosed) (fun _ hi => M.subset hi)
  exact layout_blooms_in M g E hE m

theorem normalized_body {B A : Set Point} {c : Chart} {h : ℝ} (m : Motion)
    (eB : m.f '' B = c.B) (eA : m.f '' A = c.A)
    (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    Layout.restore ((chartIso m).symm.trans g) '' hull c.B c.A h =
      Layout.restore g '' hull B A h := by
  rw [← eB,← eA,← m.hull_image,image_image]
  apply image_congr
  intro p _
  change g ((chartIso m).symm (xyz (m.over p))) = g (xyz p)
  rw [← chartIso_apply,AffineIsometryEquiv.symm_apply_apply]

theorem normalized_layer {B C : Set Point} (m : Motion) (eB : m.f '' B = C) (h : ℝ)
    (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    Layout.restore ((chartIso m).symm.trans g) '' layer C h =
      Layout.restore g '' layer B h := by
  simp only [← eB,layer,image_image]
  apply image_congr
  intro p _
  change g ((chartIso m).symm (xyz (m.over (lift h p)))) = g (xyz (lift h p))
  rw [← chartIso_apply,AffineIsometryEquiv.symm_apply_apply]

theorem horizontal_both_caps {B A : Set Point} {h : ℝ} (hb : Footprint B) (ha : Footprint A)
    (hh : 0 < h) (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    ∃ D : Spec.EdgeUnfolding (Layout.restore g '' hull B A h),
      D.PetalChoice (Layout.restore g '' layer B 0) (Layout.restore g '' layer A h) ∧
        D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  obtain ⟨m,c,eB,eA,hA,⟨w⟩⟩ := hb.normalize ha
  let g' := (chartIso m).symm.trans g
  have hi := hull_inside (Disks.full_inside c.base.convex c.base.full)
    (Disks.full_inside (Polygon.convex c.s c.ℓ) hA) hh
  let M : Layout (hull c.B c.A h) c.valid (c.source h) w.parent .base (w.placeMap h) := by
    let n := w.net hh hA
    have hBoundary : (⋃ i ∈ {i | c.valid i}, c.source h i) = frontier (hull c.B c.A h) := by
      ext p
      constructor
      · rintro hp
        obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
        exact (n.catalog.facets hi).frontier hp
      · intro hp
        obtain ⟨i,hi,hp⟩ := c.boundary_member hi hp
        exact mem_iUnion₂.mpr ⟨i,hi,hp⟩
    exact ⟨hull_compact c.base.compact (Polygon.compact _ _) h,
      hull_convex c.base.convex (Polygon.convex _ _) h,hi,w.tree,n.catalog,hBoundary,n.embedded⟩
  have e : ∃ D : Spec.EdgeUnfolding (Layout.restore g' '' hull c.B c.A h),
      D.PetalChoice (Layout.restore g' '' layer c.B 0) (Layout.restore g' '' layer c.A h) ∧
        D.Folds ∧ D.NoExtraContacts ∧ D.Blooms :=
    ⟨M.graphNet g',M.choice g' w.cap_tree (fun _ hv => w.keeps hh hA hv),M.folds g',M.exact_contacts g',
      graph_blooms w hh g' M (fun _ e => e) (fun _ _ e => e)⟩
  rwa [normalized_body m eB eA g,normalized_layer m eB 0 g,normalized_layer m eA h g] at e

theorem horizontal_thin_lid {B A : Set Point} {h : ℝ} (hb : Footprint B) (ha : CapSet A)
    (ht : ¬Full A) (hh : 0 < h) (hi : (interior (hull B A h)).Nonempty)
    (g : Spec.Space ≃ᵃⁱ[ℝ] Spec.Space) :
    ∃ D : Spec.EdgeUnfolding (Layout.restore g '' hull B A h), D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  obtain ⟨m,c,eB,eA,hs,⟨w⟩⟩ := hb.flat_chart ha ht
  let g' := (chartIso m).symm.trans g
  have e : m.spatial '' hull B A h = hull c.B c.A h := by
    change m.over '' hull B A h = _
    rw [m.hull_image,eB,eA]
  have hi' : (interior (hull c.B c.A h)).Nonempty := by
    rw [← e,← Homeomorph.image_interior]
    exact hi.image _
  let M : Layout (hull c.B c.A h) (Plan.sideLabel c) (c.source h) w.sideParent .base (w.placeMap h) :=
    ⟨hull_compact c.base.compact (Polygon.compact _ _) h,
      hull_convex c.base.convex (Polygon.convex _ _) h,hi',w.side_tree,
      c.side_catalog hs hh,c.side_boundary hs hh hi',w.side_embedded hh⟩
  rw [← normalized_body m eB eA g]
  exact ⟨M.graphNet g',M.folds g',M.exact_contacts g',
    graph_blooms w hh g' M (fun _ e => e.1) (fun _ _ e => e.1)⟩

theorem unfold_or_segment {K B A : Set Spec.Space} (hp : Geometry.Layers K B A) :
    (∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts ∧ D.Blooms) ∨
      ∃ p q : Spec.Space, B = segment ℝ p q := by
  obtain ⟨g,b,a,h,hb,ha,hh,ek,eb,_⟩ := hp.position
  by_cases hB : Full b
  · left
    rw [ek]
    by_cases hA : Full a
    · obtain ⟨D,_,he⟩ := horizontal_both_caps ⟨hb,hB⟩ ⟨ha,hA⟩ hh g
      exact ⟨D,he⟩
    · have hi := hp.inside
      rw [ek,← (Layout.restore g).image_interior,image_nonempty] at hi
      exact horizontal_thin_lid ⟨hb,hB⟩ ha hA hh hi g
  · right
    obtain ⟨p,q,he⟩ := hb.flat hB
    rw [eb,he,layer,(lift_aff 0).segment,Layout.restore_segment]
    exact ⟨_,_,rfl⟩

end Bloom

/-- A convex pyramid has a continuous edge unfolding with a
closed disk as its endpoint and no new contacts during opening. -/
theorem pyramid_blooms {K : Set Spec.Space} (hp : Spec.IsPyramid K) :
    ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  obtain ⟨hi,b,s,v,c,hK,hv,hn,hc⟩ := hp
  apply Bloom.pyramid_of_layers (B := convexHull ℝ (b : Set Spec.Space)) (s := s)
  refine ⟨hi,by rw [convexHull_convexHull_union_left,hK],⟨_,b.finite_toSet,rfl⟩,
    ⟨{s},Set.finite_singleton _, (convexHull_singleton _).symm⟩,
    v,c,inner ℝ v s,hv,hn.symm,Geometry.keep_level (fun p hp => hc p hp),?_⟩
  intro p hp
  rw [Set.mem_singleton_iff.mp hp]

/-- Continuous opening with either polygonal cap chosen as the base. -/
theorem parallel_planes_bloom {K B A : Set Spec.Space} (hp : Spec.IsPrismatoid K B A) :
    ∃ D : Spec.EdgeUnfolding K, D.PetalChoice B A ∧ D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  obtain ⟨g,b,a,h,hb,ha,hh,rfl,rfl,rfl⟩ := Geometry.frame hp
  obtain ⟨s,hs,hs'⟩ := points_of_euclidean b hb
  obtain ⟨t,ht,ht'⟩ := points_of_euclidean a ha
  have hB := Footprint.of_interior s hs'
  have hA := Footprint.of_interior t ht'
  have e := Bloom.horizontal_both_caps hB hA hh g
  have he := hull_points (convexHull_nonempty_iff.mp hB.nonempty)
    (convexHull_nonempty_iff.mp hA.nonempty) h
  rw [Layout.restore_image,Layout.restore_image,Layout.restore_image,xyz_layer,xyz_layer,
    xy_aff.convex_hull,xy_aff.convex_hull,hs,ht] at e
  have hk : xyz '' hull (convexHull ℝ (s : Set Point)) (convexHull ℝ (t : Set Point)) h =
      Spec.prism b a h := by
    rw [he,xyz_aff.convex_hull,image_union,xyz_layer,xyz_layer,hs,ht]
    rfl
  rwa [hk] at e

/-- Every full-dimensional convex prismatoid has a continuous edge
unfolding. Point and segment sections are included. -/
theorem two_planes_bloom {K : Set Spec.Space} (hp : Spec.OnTwoPlanes K) :
    ∃ D : Spec.EdgeUnfolding K, D.Folds ∧ D.NoExtraContacts ∧ D.Blooms := by
  obtain ⟨B,A,h⟩ := Geometry.levels_of_vertices hp
  rcases Bloom.unfold_or_segment h with e | ⟨p,q,rfl⟩
  · exact e
  rcases Bloom.unfold_or_segment h.swap with e | ⟨r,s,rfl⟩
  · exact e
  have he : K = convexHull ℝ (({p,q,r} : Set Spec.Space) ∪ {s}) := by
    rw [h.body,← convexHull_pair,← convexHull_pair,
      convexHull_convexHull_union_left,convexHull_convexHull_union_right]
    congr 1
    ext
    simp
    tauto
  obtain ⟨v,c,hn,hc⟩ := Geometry.common_plane p q r
  have hne : inner ℝ v s ≠ c := by
    intro e
    have hi := h.inside
    rw [he] at hi
    apply Geometry.one_level_impossible hi hn (c := c)
    apply Geometry.keep_level
    rintro x (hx | hx)
    · exact hc _ hx
    · exact (mem_singleton_iff.mp hx).symm ▸ e
  apply pyramid_blooms
  classical
  refine ⟨h.inside,{p,q,r},s,v,c,?_,hn,hne,?_⟩
  · simpa only [Finset.coe_insert,Finset.coe_singleton] using he
  · simpa only [← Finset.mem_coe,Finset.coe_insert,Finset.coe_singleton] using hc

end Prismatoid

end

#print axioms Prismatoid.edge_unfolding

#print axioms Prismatoid.all_prismatoids

#print axioms Prismatoid.prismatoid_net

#print axioms Prismatoid.caterpillar_unfolding

#print axioms Prismatoid.parallel_planes

#print axioms Prismatoid.two_planes

#print axioms Prismatoid.pyramid_blooms

#print axioms Prismatoid.parallel_planes_bloom

#print axioms Prismatoid.two_planes_bloom
