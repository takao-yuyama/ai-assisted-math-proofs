import WellNestedWordProblem.CubicalGeometry.ConvexPartialBoundary
import WellNestedWordProblem.CubicalGeometry.FilledUnorientedWalls

/-! A wall occurring as an unglued boundary cannot be
crossed in its developed chamber. In particular the entire
chamber lies on the same side as the boundary bank. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths Relation
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (loops : CubicalOrbitLoops seeds disc K)

local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)

theorem filled_crossing_target_unique {e f : FilledOrbitGerm disc K}
    (base : Src e=Src f) (same : Side e=Side f) : Dst e=Dst f := by
  have inside : Src f∈Side e := same.symm ▸ filled_directed_side_has_source disc K loops f
  have outside : Dst f∉Side e := same.symm ▸ filled_directed_side_excludes_target disc K loops f
  have close := (filled_crossing_edge_lengths disc K loops inside outside).1
  rw [base,SimpleGraph.dist_self] at close
  exact (filled_orbit_graph_connected disc K loops).dist_eq_zero_iff.mp close

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable {B : Graded (FilledOrbitVertex disc K)} (P : PartialChamberSheets B U)

include geometry embed in
theorem partial_boundary_wall_has_no_lifted_crossing
    (edges : B.edge=(H).Adj) {f : FilledOrbitGerm disc K} {o x y : FilledOrbitVertex disc K × U}
    (boundary : filledBankCrossingMissing disc K loops P f o)
    (reach : ReflTransGen P.liftedEdge o x) (lift : P.liftedEdge x y)
    {e : FilledOrbitGerm disc K} (source : Src e=x.1) (target : Dst e=y.1) (same : Wall e=Wall f) : False := by
  have center (v : FilledOrbitVertex disc K) : ∃ B' : Graded (FilledOrbitVertex disc K),
      B'.edge=B.edge ∧ B'.level v=0 :=
    ⟨filledGrading disc K geometry embed loops v,edges.symm,filled_depth_at_root disc K geometry embed loops v⟩
  have blocked {a b : FilledOrbitVertex disc K × U} (inside : ReflTransGen P.liftedEdge o a)
      (ab : P.liftedEdge a b) {g : FilledOrbitGerm disc K} (fromA : Src g=a.1) (toB : Dst g=b.1)
      (onSide : Side g=Side f) : False := by
    have bank : a.1∈Bank f := ⟨g,fromA,onSide⟩
    have geom := filled_boundary_bank_eq disc K loops P geometry embed edges f o boundary
    have there : a.1∈{v : FilledOrbitVertex disc K | ∃ s : U,
        ReflTransGen P.liftedEdge o (v,s) ∧ filledBankCrossingMissing disc K loops P f (v,s)} := by
      rw [geom]
      exact ⟨⟨a.2,by simpa only [Prod.mk.eta] using inside⟩,bank⟩
    obtain ⟨s,reachable,missing⟩ := there
    let T := {x : FilledOrbitVertex disc K × U // ReflTransGen P.liftedEdge o x}
    have eq : (⟨(a.1,s),reachable⟩ : T)=⟨a,inside⟩ := by
      apply P.developed_component_projection_injective center o
      rfl
    have sheets : s=a.2 := congrArg (fun q : T=>q.val.2) eq
    obtain ⟨h,hSrc,hSide,no⟩ := missing
    have dest := filled_crossing_target_unique disc K loops (fromA.trans hSrc.symm) (onSide.trans hSide.symm)
    have got : P.edge a.1 b.1 a.2 b.2 := ab.2
    rw [←toB,dest,←sheets] at got
    exact no b.2 got
  have related : orientedWallOfFilledGerm disc K loops e=orientedWallOfFilledGerm disc K loops f ∨
      orientedWallOfFilledGerm disc K loops e=filledWallComplement disc K loops (orientedWallOfFilledGerm disc K loops f) :=
    Quotient.exact same
  rcases related with aligned|opposite
  · exact blocked reach lift source target (congrArg Subtype.val aligned)
  · have aligned : orientedWallOfFilledGerm disc K loops (reverseFilledGerm disc K e)=
        orientedWallOfFilledGerm disc K loops f := by
      rw [←filled_wall_complement_of_germ,opposite,filled_wall_complement_twice]
    exact blocked (reach.tail lift) (P.lifted_edge_symm lift)
      ((filled_germ_reverse_source disc K e).trans target)
      ((filled_germ_reverse_target disc K e).trans source) (congrArg Subtype.val aligned)

include geometry embed in
theorem partial_chamber_lies_on_boundary_side
    (edges : B.edge=(H).Adj) {f : FilledOrbitGerm disc K} {o x : FilledOrbitVertex disc K × U}
    (boundary : filledBankCrossingMissing disc K loops P f o) (reach : ReflTransGen P.liftedEdge o x) :
    x.1∈Side f := by
  induction reach with
  | refl =>
    exact filled_wall_bank_in_side disc K loops f (missing_filled_bank_crossing_is_in_bank disc K loops P boundary)
  | @tail a b go step ih =>
    by_contra off
    have adjacent : (H).Adj a.1 b.1 := edges ▸ step.1
    obtain ⟨e,s,t⟩ := filled_adjacency_has_germ disc K adjacent
    have alignment := filled_crossing_germ_reads_same_side disc K loops geometry embed f e (s.symm ▸ ih) (t.symm ▸ off)
    have same : Wall e=Wall f := Quotient.sound (Or.inl (Subtype.ext alignment))
    exact partial_boundary_wall_has_no_lifted_crossing disc K loops geometry embed P edges boundary go step s t same

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.partial_chamber_lies_on_boundary_side
