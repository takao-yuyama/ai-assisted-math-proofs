import WellNestedWordProblem.CubicalGeometry.FilledWallSupportConvex

/-! A nonempty convex vertex subgraph inherits the filled
grading based at any of its vertices. The predecessor
and the lower corner of a diamond stay in the interval. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge SimpleGraph
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 1400000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "D" => (filledMetric disc K loops)
local notation "Depth" => (filledDepth disc K geometry embed loops)

def filledConvexGrading (S : Set V) (convex : Convex D S) (o : S) : Graded S where
  edge x y := (H).Adj x.val y.val
  symm := fun {_ _} e=>e.symm
  level x := Depth o.val x.val
  layers := (filledGrading disc K geometry embed loops o.val).layers
  down y nonzero := by
    let B := filledGrading disc K geometry embed loops o.val
    obtain ⟨x,edge,before⟩ := B.down y.val nonzero
    have between : (D).d o.val x+(D).d x y.val=(D).d o.val y.val := by
      have h : (H).Adj x y.val := edge
      have d : (D).d x y.val=1 := dist_eq_one_iff_adj.mpr h
      rw [d]
      change Depth o.val x+1=Depth o.val y.val at before
      rwa [filled_depth_eq_distance,filled_depth_eq_distance] at before
    exact ⟨⟨x,convex o.val o.property y.val y.property x between⟩,edge,before⟩
  diamond {y x z} xy zy before later ne := by
    let B := filledGrading disc K geometry embed loops o.val
    have different : x.val≠z.val := fun eq=>ne (Subtype.ext eq)
    obtain ⟨w,wx,wz,depth⟩ := B.diamond xy zy before later different
    have d1 : (D).d x.val w=1 := dist_eq_one_iff_adj.mpr (show (H).Adj w x.val from wx).symm
    have d2 : (D).d w z.val=1 := dist_eq_one_iff_adj.mpr wz
    have distance : (D).d x.val z.val=2 := by
      have upper := (D).triangle x.val w z.val
      rw [d1,d2] at upper
      have nonzero : (D).d x.val z.val≠0 := fun h=>different
        ((filled_orbit_graph_connected disc K loops).dist_eq_zero_iff.mp h)
      have nonadj : (D).d x.val z.val≠1 := by
        intro h
        have layers := B.layers (dist_eq_one_iff_adj.mp h : (H).Adj x.val z.val)
        change Depth o.val x.val+1=Depth o.val y.val at before
        change Depth o.val z.val+1=Depth o.val y.val at later
        change Depth o.val x.val+1=Depth o.val z.val ∨ Depth o.val z.val+1=Depth o.val x.val at layers
        omega
      omega
    have inside : w∈S := convex x.val x.property z.val z.property w (by rw [d1,d2,distance])
    exact ⟨⟨w,inside⟩,wx,wz,depth⟩

theorem filled_convex_grading_connected (S : Set V) (convex : Convex D S) (o : S) :
    (filledConvexGrading disc K loops geometry embed S convex o).walkGraph.Connected := by
  let B := filledConvexGrading disc K loops geometry embed S convex o
  have reach (x : S) : B.walkGraph.Reachable o x := by
    induction n : B.level x using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases zero : B.level x=0
      · have atRoot : x=o := Subtype.ext (filled_depth_zero disc K geometry embed loops o.val zero)
        rw [atRoot]
      · obtain ⟨y,edge,lower⟩ := B.down x zero
        exact (ih (B.level y) (by omega) y rfl).trans (show B.walkGraph.Adj y x from edge).reachable
  rw [connected_iff]
  exact ⟨fun x y=>(reach x).symm.trans (reach y),⟨o⟩⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_convex_grading_connected
