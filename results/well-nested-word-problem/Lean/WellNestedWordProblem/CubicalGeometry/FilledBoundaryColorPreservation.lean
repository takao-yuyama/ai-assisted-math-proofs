import WellNestedWordProblem.CubicalGeometry.ShortColoredBoundaryGalleries
import WellNestedWordProblem.CubicalGeometry.LiftedFilledBoundaryArcs

/-! A lower boundary keeps its colour at every point of its
developed bank. The shared vertex witnesses proximity to
each higher-colour wall crossed by a tangent lift. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.Geometry.TriangleCore Relation
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (loops : CubicalOrbitLoops seeds disc K)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable {B : Graded (FilledOrbitVertex disc K)} (P : PartialChamberSheets B U)

local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Support" => (filledWallSupport disc K loops)
local notation "D" => (filledMetric disc K loops)

include geometry embed in
theorem filled_boundary_label_type_preserved
    (edges : B.edge=(H).Adj) (r k : ℕ) {Z : Type} (label : W→Z) (N : Z→Finset Z) {n : ℕ}
    (near : ∀ a b,(filledWallProximity disc K loops r).Adj a b → label b∈N (label a))
    (paint : (FilledOrbitVertex disc K × U)→Z→Fin n) (j : Fin n)
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → j<paint x (label (Wall e)))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → Same N (k+1) (paint x) (paint y) (label (Wall e)))
    {x y : FilledOrbitVertex disc K × U} (reach : ReflTransGen P.liftedEdge x y)
    {f : FilledOrbitGerm disc K}
    (atX : filledBankCrossingMissing disc K loops P f x) (atY : filledBankCrossingMissing disc K loops P f y)
    (colourX : paint x (label (Wall f))=j) : Same N k (paint x) (paint y) (label (Wall f)) := by
  obtain ⟨p,_,_,loc,read,lifts,starts,ends⟩ :=
    lift_arc_in_filled_boundary disc K loops geometry embed P edges reach atX atY
  have carry (i : ℕ) (hi : i≤p.n) : Same N k (paint x) (paint (loc i)) (label (Wall f)) := by
    induction i with
    | zero => exact starts.symm ▸ (same_equivalence N k (label (Wall f))).refl (paint x)
    | succ i ih =>
      have previous : i ≤ p.n := by omega
      have lift := lifts i hi
      obtain ⟨e,s,t⟩ := filled_adjacency_has_germ disc K (edges ▸ lift.1)
      have out : Wall e≠Wall f := fun eq=>
        partial_boundary_wall_has_no_lifted_crossing disc K loops geometry embed P edges atX
          (read i previous).2.1 lift s t eq
      have atE : (loc i).1∈Support (Wall e) :=
        (filled_wall_support_has_crossing_germ disc K loops _ _).mpr ⟨e,s,rfl⟩
      have atF := missing_filled_bank_crossing_has_support disc K loops P (read i previous).2.2
      have neighbor : label (Wall f)∈N (label (Wall e)) := near _ _ ⟨out,(loc i).1,atE,(loc i).1,atF,by rw [(D).refl];omega⟩
      have earlier := ih previous
      have sameColour := (earlier.color N).symm.trans colourX
      have low : paint (loc i) (label (Wall f))<paint (loc i) (label (Wall e)) :=
        sameColour.symm ▸ higher lift e s t
      have follow := (matched lift e s t).2 (label (Wall f)) neighbor (Or.inl low)
      exact (same_equivalence N k (label (Wall f))).trans earlier follow
  exact ends ▸ carry p.n le_rfl

include geometry embed in
theorem filled_boundary_color_preserved
    (edges : B.edge=(H).Adj) (r k : ℕ) (N : W→Finset W) {n : ℕ}
    (near : ∀ a b,(filledWallProximity disc K loops r).Adj a b → b∈N a)
    (paint : (FilledOrbitVertex disc K × U)→W→Fin n) (j : Fin n)
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → j<paint x (Wall e))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → Same N (k+1) (paint x) (paint y) (Wall e))
    {x y : FilledOrbitVertex disc K × U} (reach : ReflTransGen P.liftedEdge x y)
    {f : FilledOrbitGerm disc K}
    (atX : filledBankCrossingMissing disc K loops P f x) (atY : filledBankCrossingMissing disc K loops P f y)
    (colourX : paint x (Wall f)=j) : paint y (Wall f)=j := by
  have agree := filled_boundary_label_type_preserved disc K loops geometry embed P
    edges r k id N near paint j higher matched reach atX atY colourX
  exact (agree.color N).symm.trans colourX

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_boundary_label_type_preserved

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_boundary_color_preserved
