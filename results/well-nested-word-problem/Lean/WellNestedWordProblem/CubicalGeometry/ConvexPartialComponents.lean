import WellNestedWordProblem.CubicalGeometry.PartialSheetDevelopments
import WellNestedWordProblem.MalnormalSpecialQuotients.GateBridgeBounds
import WellNestedWordProblem.CubicalGeometry.FilledMetricAction
import WellNestedWordProblem.CubicalGeometry.FilledGrading

/-! A partially glued chamber component develops to a convex
set in the actual filled graph. Completion of a square corner
allows any descending direction to lift over that component. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open Relation WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore

variable {V U : Type} {B : Graded V}

theorem PartialChamberSheets.UpChain.reachable {P : PartialChamberSheets B U}
    {o x : V×U} {n : ℕ} (chain : P.UpChain o n x) : ReflTransGen P.liftedEdge o x := by
  induction chain with
  | empty => exact .refl
  | step _ edge _ ih => exact ih.tail edge

theorem PartialChamberSheets.UpChain.lift_descending_neighbor {P : PartialChamberSheets B U}
    {o x : V×U} {n : ℕ} (starts : B.level o.1=0) (p : P.UpChain o n x)
    {y : V} (step : B.edge x.1 y) (down : B.level y+1=B.level x.1) :
    ∃ t : U,∃ m,P.UpChain o m (y,t) ∧ P.liftedEdge x (y,t) := by
  induction p generalizing y with
  | empty => omega
  | @step n u v _ lift rise ih =>
    by_cases same : u.1=y
    · have eq : u=(y,u.2) := Prod.ext same rfl
      exact ⟨u.2,n,eq ▸ ‹P.UpChain o n u›,eq ▸ P.lifted_edge_symm lift⟩
    obtain ⟨d,du,dy,lower⟩ := B.diamond lift.1 (B.symm step) rise down same
    obtain ⟨s,m,path,fromU⟩ := ih (B.symm du) lower
    have distinct : v.1≠d := by
      intro eq
      rw [eq] at rise
      omega
    obtain ⟨t,fromV,fromD⟩ := P.square lift.1 step (B.symm du) dy distinct same lift.2 fromU.2
    have reached : P.UpChain o (m+1) (y,t) :=
      path.step ⟨dy,fromD⟩ (show B.level d+1=B.level y by omega)
    exact ⟨t,m+1,reached,step,fromV⟩

theorem PartialChamberSheets.convex_developed_component
    {D : Distance V} (P : PartialChamberSheets B U) (geo : Geodesic D)
    (step : ∀ x y,B.edge x y ↔ D.d x y=1)
    (grades : ∀ x : V,∃ B' : Graded V,B'.edge=B.edge ∧ B'.level=D.d x) (o : V×U) :
    WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.Convex D {x : V | ∃ s : U,ReflTransGen P.liftedEdge o (x,s)} := by
  rintro x ⟨s,atX⟩ y ⟨t,atY⟩ z interval
  obtain ⟨B',same,depth⟩ := grades x
  let Q := P.regrade B' same
  have lifted : Q.liftedEdge=P.liftedEdge := P.lifted_edge_regrade B' same
  have joined : ReflTransGen Q.liftedEdge (x,s) (y,t) := lifted.symm ▸ (P.reverse_lifted_path atX).trans atY
  have starts : B'.level (x,s).1=0 := by
    change B'.level x=0
    rw [depth,D.refl]
  obtain ⟨n,up⟩ := Q.up_chain_of_reachable starts joined
  obtain ⟨p,first,last,len⟩ := geo y z
  have size (i : ℕ) (bound : i≤p.n) : B'.level (p.v i)+i=D.d x y := by
    rw [depth]
    have toward := D.triangle x z (p.v i)
    rw [D.symm z (p.v i),←last,p.to_last i bound] at toward
    have back := D.triangle x (p.v i) y
    rw [D.symm (p.v i) y,←first,p.from_first i bound] at back
    rw [first] at back
    rw [last] at toward
    rw [D.symm y z] at len
    omega
  have lift (i : ℕ) (bound : i≤p.n) : ∃ u : U,∃ k,Q.UpChain (x,s) k (p.v i,u) := by
    induction i with
    | zero =>
      change ∃ u : U,∃ k,Q.UpChain (x,s) k (p.first,u)
      rw [first]
      exact ⟨t,n,up⟩
    | succ i ih =>
      obtain ⟨u,k,old⟩ := ih (by omega)
      have edge : B'.edge (p.v i) (p.v (i+1)) := by
        rw [same,step,p.iso i (i+1) (by omega) bound]
        omega
      have descent : B'.level (p.v (i+1))+1=B'.level (p.v i) := by
        have one := size i (by omega)
        have two := size (i+1) bound
        omega
      obtain ⟨u',k',new,_⟩ := old.lift_descending_neighbor starts edge descent
      exact ⟨u',k',new⟩
  obtain ⟨u,k,chain⟩ := lift p.n le_rfl
  have reaches : ReflTransGen P.liftedEdge (x,s) (z,u) := lifted ▸ (last ▸ chain.reachable)
  exact ⟨u,atX.trans reaches⟩

end WellNestedWordProblem.CubicalGeometry.SquarePaths

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (loops : CubicalOrbitLoops seeds disc K) (geometry : FilledSquareGeometry disc K)
variable (embed : CellsEmbedded seeds K)

include geometry embed in
theorem filled_partial_chamber_components_convex {B : Graded (FilledOrbitVertex disc K)}
    (P : PartialChamberSheets B U) (edges : B.edge=(filledOrbitGraph disc K loops).Adj)
    (o : FilledOrbitVertex disc K×U) :
    WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.Convex (filledMetric disc K loops)
      {x : FilledOrbitVertex disc K | ∃ s : U,Relation.ReflTransGen P.liftedEdge o (x,s)} := by
  apply P.convex_developed_component (filled_metric_geodesic disc K loops) _ _ o
  · intro x y
    rw [edges]
    exact SimpleGraph.dist_eq_one_iff_adj.symm
  · intro x
    exact ⟨filledGrading disc K geometry embed loops x,edges.symm,
      funext (filled_depth_eq_distance disc K geometry embed loops x)⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_partial_chamber_components_convex
