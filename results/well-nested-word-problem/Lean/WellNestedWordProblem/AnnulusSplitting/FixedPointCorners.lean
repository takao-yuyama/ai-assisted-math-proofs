import WellNestedWordProblem.AnnulusSplitting.AxisSides
import WellNestedWordProblem.AnnulusSplitting.CrossingDynamics

/-! Fixed points in corners for two successive axes of a deck action. -/

namespace WellNestedWordProblem.Geometry.RayBoundary

open Set WellNestedWordProblem.Geometry.TriangleCore
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)

attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}
variable (m : Marking ev) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)

local notation "X" => Boundary (wordDistance m) (1 : G)
local notation "α" => boundaryAction m δ hyp

/-- A closed set comparable with its translate contains one of the
poles if it contains a point distinct from both. -/
theorem pole_mem_closed_of_comparable_translate {g : G} {p q : X}
    (live : Function.Injective (fun n : ℤ => g ^ n))
    (along : Shadows m (repr p) (fun n => g ^ n)) (against : Shadows m (repr q) (fun n => g⁻¹ ^ n))
    {W : Set X} (closed : IsClosed W) (comparable : α g '' W ⊆ W ∨ W ⊆ α g '' W)
    {x : X} (hx : x ∈ W) (awayP : x ≠ p) (awayQ : x ≠ q) :
    p ∈ W ∨ q ∈ W := by
  rcases comparable with forward | backward
  · exact Or.inl (attracting_pole_mem_closed_forward_invariant m δ hyp live along against closed
      (fun _ h => forward (mem_image_of_mem _ h)) hx awayQ)
  · have invLive : Function.Injective (fun n : ℤ => g⁻¹ ^ n) := by
      intro i j equal
      exact live (by simpa using equal)
    have invAlong : Shadows m (repr p) (fun n => (g⁻¹)⁻¹ ^ n) := by
      simpa only [inv_inv] using along
    refine Or.inr (attracting_pole_mem_closed_forward_invariant m δ hyp invLive against invAlong closed ?_ hx awayP)
    intro y hy
    obtain ⟨z, hz, rfl⟩ := backward hy
    have undo : α g⁻¹ (α g z) = z := by
      rw [← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    exact undo.symm ▸ hz

end WellNestedWordProblem.Geometry.RayBoundary

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFixedPointCorners {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
variable {a b : G}

local notation "D" => liftedGraph v (1 : G)
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

/-- A boundary point fixed under a translation between two axes belongs
to an ideal corner with the same induced sign on both sides. If the
axes have disjoint pole sets, the fixed point lies off both pole sets. -/
theorem fixed_point_mem_equal_sign_ideal_corner
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (P : AxisPoles m a) (Q : AxisPoles m b)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ)
    (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (g : G)
    (movesSides : ∀ i : Bool, boundaryAction m δ hyp g '' A.idealSide m i = B.idealSide m i)
    (movesPoles : boundaryAction m δ hyp g '' P.points = Q.points)
    (apart : Disjoint P.points Q.points) {x : BoundaryAtOne} (fixed : boundaryAction m δ hyp g x = x) :
    (∃ i : Bool, x ∈ A.idealSide m i ∩ B.idealSide m i) ∧ x ∉ P.points ∧ x ∉ Q.points := by
  have goes (i : Bool) (hx : x ∈ A.idealSide m i) : x ∈ B.idealSide m i :=
    movesSides i ▸ (show x ∈ boundaryAction m δ hyp g '' A.idealSide m i from ⟨x, hx, fixed⟩)
  have notPole : x ∉ P.points := fun hx => Set.disjoint_left.mp apart hx
    (movesPoles ▸ (show x ∈ boundaryAction m δ hyp g '' P.points from ⟨x, hx, fixed⟩))
  refine ⟨?_, notPole, ?_⟩
  · have cover : x ∈ A.idealSide m true ∪ A.idealSide m false :=
      (A.idealSide_properties P ambient dim δ hyp true).2.1.symm ▸ mem_univ x
    exact cover.elim (fun hx => ⟨true, hx, goes true hx⟩) (fun hx => ⟨false, hx, goes false hx⟩)
  · intro hx
    obtain ⟨y, hy, equal⟩ := movesPoles.symm ▸ hx
    have same := (boundaryAction m δ hyp g).injective (equal.trans fixed.symm)
    exact notPole (same ▸ hy)

/-- If each equal-sign corner has a point away from the two poles of the
deck transformation and is comparable to its translate, each corner
contains exactly one of those poles. -/
theorem poles_in_opposite_ideal_corners_of_comparable_translates
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (P : AxisPoles m a) (Q : AxisPoles m b)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ)
    (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (g : G) (R : AxisPoles m g)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (comparable : ∀ i : Bool,
      let W := A.idealSide m i ∩ B.idealSide m i
      boundaryAction m δ hyp g '' W ⊆ W ∨ W ⊆ boundaryAction m δ hyp g '' W)
    (reference : ∀ i : Bool, ∃ x ∈ A.idealSide m i ∩ B.idealSide m i, x ∉ R.points) :
    ∃ i : Bool, R.positive ∈ A.idealSide m i ∩ B.idealSide m i ∧
      R.negative ∈ A.idealSide m (!i) ∩ B.idealSide m (!i) := by
  have hasPole (i : Bool) : R.positive ∈ A.idealSide m i ∩ B.idealSide m i ∨
      R.negative ∈ A.idealSide m i ∩ B.idealSide m i := by
    have closed := (A.idealSide_properties P ambient dim δ hyp i).1.inter (B.idealSide_properties Q ambient dim δ hyp i).1
    obtain ⟨x, hx, away⟩ := reference i
    refine pole_mem_closed_of_comparable_translate m δ hyp (metricGroup_injective_zpowers R.live)
      R.along_metric R.against_metric closed (comparable i) hx ?_ ?_
    · exact fun same => away (same.symm ▸ mem_insert _ _)
    · exact fun same => away (same.symm ▸ mem_insert_of_mem _ (mem_singleton _))
  have exclusive {z : BoundaryAtOne} (yes : z ∈ A.idealSide m true ∩ B.idealSide m true)
      (no : z ∈ A.idealSide m false ∩ B.idealSide m false) : False := by
    exact Set.disjoint_left.mp (P.disjoint_of_trivial_common_period Q δ hyp trivialAB)
      ((A.idealSide_properties P ambient dim δ hyp true).2.2 ▸
        (show z ∈ A.idealSide m true ∩ A.idealSide m false from ⟨yes.1, no.1⟩))
      ((B.idealSide_properties Q ambient dim δ hyp true).2.2 ▸
        (show z ∈ B.idealSide m true ∩ B.idealSide m false from ⟨yes.2, no.2⟩))
  rcases hasPole true with positive | negative
  · exact ⟨true, positive, (hasPole false).resolve_left (exclusive positive)⟩
  · exact ⟨false, (hasPole false).resolve_right (exclusive negative), negative⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.Geometry.RayBoundary.pole_mem_closed_of_comparable_translate
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.fixed_point_mem_equal_sign_ideal_corner
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.poles_in_opposite_ideal_corners_of_comparable_translates
