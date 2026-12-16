import WellNestedWordProblem.CubicalGeometry.ConvexPartialComponents
import WellNestedWordProblem.CubicalGeometry.FilledWallBanks
import WellNestedWordProblem.CubicalGeometry.PartialBoundaryPanels

/-! The absence of a wall crossing persists along a lifted
tangent edge of a bank. A nonempty boundary component then
develops to the intersection of the chamber and the bank. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.Geometry.TriangleCore Relation
attribute [local instance] Electric.Combing.toGroup
noncomputable section

def filledBankCrossingMissing {G S : Type} [GroupLaw G] {F : List (Set G)}
    (disc : Discrete F) (K : Subgroup G) (loops : CubicalOrbitLoops F disc K)
    {B : Graded (FilledOrbitVertex disc K)} (P : PartialChamberSheets B S)
    (f : FilledOrbitGerm disc K) (x : FilledOrbitVertex disc K × S) : Prop :=
  ∃ e : FilledOrbitGerm disc K, filledGermSource disc K e = x.1 ∧
    filledDirectedSide disc K loops e = filledDirectedSide disc K loops f ∧
    P.MissingAt x.1 (filledGermTarget disc K e) x.2

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (loops : CubicalOrbitLoops seeds disc K)

local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "D" => (filledMetric disc K loops)

variable {B : Graded (FilledOrbitVertex disc K)} (P : PartialChamberSheets B U)

theorem missing_filled_bank_crossing_is_in_bank
    {f : FilledOrbitGerm disc K} {x : (FilledOrbitVertex disc K)×U} (miss : filledBankCrossingMissing disc K loops P f x) :
    x.1∈Bank f := by
  obtain ⟨e,there,side,_⟩ := miss
  exact ⟨e,there,side⟩

theorem missing_filled_bank_crossing_moves
    (edges : B.edge=(H).Adj) {f : FilledOrbitGerm disc K} {x y : (FilledOrbitVertex disc K)×U}
    (lift : P.liftedEdge x y) (inBank : y.1∈Bank f) (miss : filledBankCrossingMissing disc K loops P f x) :
    filledBankCrossingMissing disc K loops P f y := by
  obtain ⟨e,atX,eSide,missing⟩ := miss
  obtain ⟨g,atY,gSide⟩ := inBank
  refine ⟨g,atY,gSide,?_⟩
  have xOn : x.1∈Side g := atX ▸ (eSide.trans gSide.symm) ▸ filled_directed_side_has_source disc K loops e
  have eOut : Dst e∉Side g := (eSide.trans gSide.symm) ▸ filled_directed_side_excludes_target disc K loops e
  have yOn : y.1∈Side g := atY ▸ filled_directed_side_has_source disc K loops g
  have gOut : Dst g∉Side g := filled_directed_side_excludes_target disc K loops g
  have far := (filled_crossing_edge_lengths disc K loops (e:=e) (f:=g) (atX.symm ▸ xOn) eOut).1
  rw [atX,atY] at far
  have projected : (H).Adj y.1 x.1 := edges ▸ B.symm lift.1
  have around : B.edge (Dst g) (Dst e) := by
    rw [edges]
    exact SimpleGraph.dist_eq_one_iff_adj.mp (far.trans (SimpleGraph.dist_eq_one_iff_adj.mpr projected))
  have fromX : B.edge x.1 (Dst e) := edges.symm ▸ atX ▸ filled_germ_is_adjacent disc K e
  have fromY : B.edge y.1 (Dst g) := edges.symm ▸ atY ▸ filled_germ_is_adjacent disc K g
  have unlike : x.1≠Dst g := fun same=>gOut (same ▸ xOn)
  have diag : y.1≠Dst e := fun same=>eOut (same ▸ yOn)
  exact (P.missing_parallel_across_lifted_square lift.1 fromX fromY (B.symm around)
    diag unlike lift.2).mp missing

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include geometry embed in
theorem filled_boundary_bank_eq
    (edges : B.edge=(H).Adj) (f : FilledOrbitGerm disc K) (o : (FilledOrbitVertex disc K)×U)
    (start : filledBankCrossingMissing disc K loops P f o) :
    {x : (FilledOrbitVertex disc K) | ∃ s : U,ReflTransGen P.liftedEdge o (x,s) ∧ filledBankCrossingMissing disc K loops P f (x,s)}
      = {x : (FilledOrbitVertex disc K) | ∃ s : U,ReflTransGen P.liftedEdge o (x,s)} ∩ Bank f := by
  let C := {x : (FilledOrbitVertex disc K) | ∃ s : U,ReflTransGen P.liftedEdge o (x,s)}
  ext x
  constructor
  · rintro ⟨s,reach,miss⟩
    exact ⟨⟨s,reach⟩,missing_filled_bank_crossing_is_in_bank disc K loops P miss⟩
  · rintro ⟨chamber,bankX⟩
    have chamberConv := filled_partial_chamber_components_convex disc K loops geometry embed P edges o
    have center (v : (FilledOrbitVertex disc K)) : ∃ B' : Graded (FilledOrbitVertex disc K),B'.edge=B.edge ∧ B'.level v=0 :=
      ⟨filledGrading disc K geometry embed loops v,edges.symm,filled_depth_at_root disc K geometry embed loops v⟩
    have chamberO : o.1∈C := ⟨o.2,by rw [Prod.mk.eta]⟩
    have bankO := missing_filled_bank_crossing_is_in_bank disc K loops P start
    obtain ⟨p,origin,finish,_⟩ := filled_metric_geodesic disc K loops o.1 x
    have both (j : ℕ) (bound : j≤p.n) : p.v j∈C ∧ p.v j∈Bank f := by
      have on : (D).d o.1 (p.v j)+(D).d (p.v j) x=(D).d o.1 x := by
        rw [←origin,←finish,p.from_first j bound,p.to_last j bound,p.endpoints]
        omega
      exact ⟨chamberConv _ chamberO _ chamber _ on,
        filled_wall_bank_convex disc K loops geometry embed f bankO bankX on⟩
    have lifts (j : ℕ) (bound : j≤p.n) :
        ∃ s : U,ReflTransGen P.liftedEdge o (p.v j,s) ∧ filledBankCrossingMissing disc K loops P f (p.v j,s) := by
      induction j with
      | zero =>
        change ∃ s : U,ReflTransGen P.liftedEdge o (p.first,s) ∧ filledBankCrossingMissing disc K loops P f (p.first,s)
        rw [origin]
        exact ⟨o.2,by rw [Prod.mk.eta],by rwa [Prod.mk.eta]⟩
      | succ j ih =>
        obtain ⟨s,source,miss⟩ := ih (by omega)
        obtain ⟨t,target⟩ := (both (j+1) bound).1
        have step : (D).d (p.v j) (p.v (j+1))=1 := by
          rw [p.iso j (j+1) (by omega) bound]
          omega
        have near : B.edge (p.v j) (p.v (j+1)) := edges.symm ▸ SimpleGraph.dist_eq_one_iff_adj.mp step
        have actual := P.developed_component_has_induced_edges center source target near
        exact ⟨t,target,missing_filled_bank_crossing_moves disc K loops P edges actual (both (j+1) bound).2 miss⟩
    obtain ⟨s,reach,miss⟩ := lifts p.n le_rfl
    exact ⟨s,finish ▸ reach,finish ▸ miss⟩

include geometry embed in
theorem filled_boundary_bank_convex
    (edges : B.edge=(H).Adj) (f : FilledOrbitGerm disc K) (o : (FilledOrbitVertex disc K)×U)
    (start : filledBankCrossingMissing disc K loops P f o) :
    WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.Convex (D)
      {x : (FilledOrbitVertex disc K) | ∃ s : U,ReflTransGen P.liftedEdge o (x,s) ∧ filledBankCrossingMissing disc K loops P f (x,s)} := by
  rw [filled_boundary_bank_eq disc K loops P geometry embed edges f o start]
  intro x hx y hy z interval
  exact ⟨filled_partial_chamber_components_convex disc K loops geometry embed P edges o _ hx.1 _ hy.1 _ interval,
    filled_wall_bank_convex disc K loops geometry embed f hx.2 hy.2 interval⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_boundary_bank_convex
