import WellNestedWordProblem.CubicalGeometry.ConvexPartialBoundary
import WellNestedWordProblem.CubicalGeometry.LiftedChamberGeodesics

/-! Geodesics between two points of a developed boundary lift
inside that boundary. The projected point determines its sheet
in the developed chamber. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.Geometry.TriangleCore Relation
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (loops : CubicalOrbitLoops seeds disc K)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable {B : Graded (FilledOrbitVertex disc K)} (P : PartialChamberSheets B U)

local notation "V" => (FilledOrbitVertex disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "D" => (filledMetric disc K loops)
local notation "Missing" => (filledBankCrossingMissing disc K loops P)

include geometry embed in
theorem lift_arc_in_filled_boundary (edges : B.edge=(H).Adj)
    {x y : V × U} (reach : ReflTransGen P.liftedEdge x y) {f : FilledOrbitGerm disc K}
    (atX : Missing f x) (atY : Missing f y) :
    ∃ p : Arc (D), p.first=x.1 ∧ p.last=y.1 ∧
      ∃ loc : ℕ→V × U,
        (∀ i≤p.n,(loc i).1=p.v i ∧ ReflTransGen P.liftedEdge x (loc i) ∧ Missing f (loc i)) ∧
        (∀ i<p.n,P.liftedEdge (loc i) (loc (i+1))) ∧ loc 0=x ∧ loc p.n=y := by
  let A := {v : V | ∃ s : U,ReflTransGen P.liftedEdge x (v,s) ∧ Missing f (v,s)}
  have inX : x.1∈A := ⟨x.2,by rw [Prod.mk.eta],by simpa only [Prod.mk.eta] using atX⟩
  have inY : y.1∈A := ⟨y.2,by simpa only [Prod.mk.eta] using reach,by simpa only [Prod.mk.eta] using atY⟩
  have convex := filled_boundary_bank_convex disc K loops P geometry embed edges f x atX
  have center (v : V) : ∃ B' : Graded V,B'.edge=B.edge ∧ B'.level v=0 :=
    ⟨filledGrading disc K geometry embed loops v,edges.symm,filled_depth_at_root disc K geometry embed loops v⟩
  obtain ⟨p,first,last,_⟩ := filled_metric_geodesic disc K loops x.1 y.1
  have boundary (i : ℕ) (hi : i≤p.n) : p.v i∈A := by
    have interval : (D).d x.1 (p.v i)+(D).d (p.v i) y.1=(D).d x.1 y.1 := by
      rw [←first,←last,p.from_first i hi,p.to_last i hi,p.endpoints]
      omega
    exact convex _ inX _ inY _ interval
  have fromDist (a b : V) : B.edge a b ↔ (D).d a b=1 := by
    rw [edges]
    exact SimpleGraph.dist_eq_one_iff_adj.symm
  have points (i : ℕ) (hi : i≤p.n) : ∃ s : U,ReflTransGen P.liftedEdge x (p.v i,s) := by
    obtain ⟨s,go,_⟩ := boundary i hi
    exact ⟨s,go⟩
  obtain ⟨loc,read,lifts,starts,ends⟩ := P.lift_arc_in_component fromDist center x p first last .refl reach points
  refine ⟨p,first,last,loc,?_,lifts,starts,ends⟩
  intro i hi
  obtain ⟨s,go,miss⟩ := boundary i hi
  obtain ⟨base,stays⟩ := read i hi
  let T := {v : V × U // ReflTransGen P.liftedEdge x v}
  have same : (⟨loc i,stays⟩ : T) = ⟨(p.v i,s),go⟩ := by
    apply P.developed_component_projection_injective center x
    exact base
  have projected : loc i=(p.v i,s) := congrArg Subtype.val same
  exact ⟨base,stays,projected.symm ▸ miss⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.lift_arc_in_filled_boundary
