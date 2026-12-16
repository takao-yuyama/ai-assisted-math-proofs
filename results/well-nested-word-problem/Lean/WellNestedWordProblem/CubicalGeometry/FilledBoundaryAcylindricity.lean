import WellNestedWordProblem.CubicalGeometry.FilledBoundaryColorPreservation
import WellNestedWordProblem.CubicalGeometry.ColorAcylindricity

/-! At one gluing stage, distinct boundary walls of the current colour
have finite joint stabilizer on their developed boundary components.
The argument uses the graph metric of the actual filled quotient. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal]
variable (loops : CubicalOrbitLoops seeds disc K)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable {B : Graded (FilledOrbitVertex disc K)} (P : PartialChamberSheets B U)

local notation "V" => (FilledOrbitVertex disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "D" => (filledMetric disc K loops)
local notation "Missing" => (filledBankCrossingMissing disc K loops P)

local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledBoundaryAcylindricity : MulAction (G⧸K) V := filledOrbitGroupAction disc K

include geometry embed in
theorem filled_colored_boundary_joint_stabilizer_finite
    (edges : B.edge = (H).Adj) (L : LocalFamily seeds)
    (images : ∀ c : Finset (Orientation seeds), Good c →
      Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (δ k : ℕ) (hyperbolic : Rips.FourPoint (D) δ) {Z : Type} (label : W→Z) (N : Z→Finset Z) {n : ℕ}
    (near : ∀ a b, (filledWallProximity disc K loops (4*δ)).Adj a b → label b∈N (label a))
    (paint : (V × U) → Z → Fin n) (j : Fin n)
    (proper : ∀ x a b, b∈N a → paint x a ≠ paint x b)
    (higher : ∀ {x y}, P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e = x.1 → Dst e = y.1 → j < paint x (label (Wall e)))
    (matched : ∀ {x y}, P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e = x.1 → Dst e = y.1 → Same N (k+1) (paint x) (paint y) (label (Wall e)))
    {x y : V × U} (reach : ReflTransGen P.liftedEdge x y)
    {e f : FilledOrbitGerm disc K} (atX : Missing e x) (atY : Missing f y)
    (different : Wall e ≠ Wall f) (colourX : paint x (label (Wall e))=j) (colourY : paint y (label (Wall f))=j) :
    let A := {v : V | ∃ s : U, ReflTransGen P.liftedEdge x (v,s) ∧ Missing e (v,s)}
    let C := {v : V | ∃ s : U, ReflTransGen P.liftedEdge y (v,s) ∧ Missing f (v,s)}
    Finite (MulAction.stabilizer (G⧸K) A ⊓ MulAction.stabilizer (G⧸K) C : Subgroup (G⧸K)) := by
  classical
  intro A C
  let J := MulAction.stabilizer (G⧸K) A ⊓ MulAction.stabilizer (G⧸K) C
  have baseX : x.1∈A := ⟨x.2, by rw [Prod.mk.eta], by simpa only [Prod.mk.eta] using atX⟩
  have baseY : y.1∈C := ⟨y.2, by rw [Prod.mk.eta], by simpa only [Prod.mk.eta] using atY⟩
  have convexX := filled_boundary_bank_convex disc K loops P geometry embed edges e x atX
  have convexY := filled_boundary_bank_convex disc K loops P geometry embed edges f y atY
  by_contra bad
  have unbounded (r : ℕ) :
      ∃ g : G⧸K, g • A = A ∧ g • C = C ∧ r < (D).d x.1 (g • x.1) := by
    by_contra! bounded
    have inside : (J : Set (G⧸K)) ⊆ {g | (D).d x.1 (g • x.1) ≤ r} := by
      intro g hg
      exact bounded g hg.1 hg.2
    exact bad (((filled_metric_action_proper disc K loops L images x.1 r).subset inside).to_subtype)
  obtain ⟨a,ha,b,hb,close⟩ := close_convex_carriers_of_unbounded_joint_stabilizer δ hyperbolic
    (filled_metric_geodesic disc K loops) (filled_metric_action_isometric disc K loops)
    convexX convexY baseX baseY unbounded
  obtain ⟨s,liftX,missX⟩ := ha
  obtain ⟨t,liftY,missY⟩ := hb
  have typeA := filled_boundary_label_type_preserved disc K loops geometry embed P
    edges (4*δ) k label N near paint j higher matched liftX atX missX colourX
  have typeB := filled_boundary_label_type_preserved disc K loops geometry embed P
    edges (4*δ) k label N near paint j higher matched liftY atY missY colourY
  have colourA := (typeA.color N).symm.trans colourX
  have colourB := (typeB.color N).symm.trans colourY
  have gallery := (P.reverse_lifted_path liftX).trans (reach.trans liftY)
  have far := different_filled_boundary_walls_with_same_label_color_are_far disc K loops P geometry embed
    edges (4*δ) k label N near paint j proper higher matched gallery missX missY different colourA colourB
  exact (not_lt_of_ge close) far

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_colored_boundary_joint_stabilizer_finite
