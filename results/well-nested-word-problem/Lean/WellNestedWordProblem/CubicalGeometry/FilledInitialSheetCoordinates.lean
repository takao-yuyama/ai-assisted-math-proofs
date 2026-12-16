import WellNestedWordProblem.CubicalGeometry.FilledInitialVertexSheets
import WellNestedWordProblem.CubicalGeometry.TransportedFaceCounts

/-! The weighted initial sheets over all vertices carry the
stabilizer cocycle, properly coloured chambers and the face
balance equations of the invariant law. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling MeasureTheory
open scoped Classical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "W" => (FilledWall disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledInitialSheetCoordinates : MulAction Q V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledInitialSheetCoordinates : MulAction Q W := filledWallAction disc K loops

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K) (L : LocalFamily seeds)
variable (images : ∀ u : Finset (Orientation seeds),Good u →
  Finite ((stabilizer u).map (QuotientGroup.mk' K)))

theorem filled_initial_sheet_coordinates [Countable Z] [MulAction Q Z]
    (label : W→Z) (equivariant : ∀ (g : Q) w,label (g • w)=g • label w)
    (N : Z→Finset Z) (k : ℕ) (moves : ∀ (g : Q) a b,b∈N a ↔ g • b∈N (g • a))
    (μ : ProbabilityMeasure (Z→Fin (k+1)))
    (invariant : ∀ g : Q,μ.map (InvariantGraphColoring.permute (MulAction.toPerm g))=μ)
    (proper : ∀ᵐ c ∂μ.toMeasure,∀ a b,b∈N a → c a≠c b) :
    let facets := filledIncidentWallLabels disc K loops geometry embed L images label
    ∃ d : ℕ,0<d ∧ ∃ ρ : Q→V→Equiv.Perm (Fin d), ∃ paint : (V×Fin d)→Z→Fin (k+1),
      (∀ v,ρ 1 v=1) ∧ (∀ (g h : Q) v,ρ (g*h) v=ρ g (h • v)*ρ h v) ∧
      (∀ (g : Q) v s,g • v=v → ρ g v s=s → g=1) ∧
      (∀ x a b,b∈N a → paint x a≠paint x b) ∧
      (∀ (g : Q) v s z,z∈facets (g • v) →
        Same N k (paint (g • v,ρ g v s)) (fun a=>paint (v,s) (g⁻¹ • a)) z) ∧
      ∀ x y z,z∈facets x → z∈facets y → ∀ t : WallType N k z (k+1),
        Nat.card {s : Fin d // wallType N k z (paint (x,s))=t} =
          Nat.card {s : Fin d // wallType N k z (paint (y,s))=t} := by
  classical
  intro facets
  let _ : Finite (Orbit Q V) := filled_vertex_orbits_are_finite disc K L
  let _ := Fintype.ofFinite (Orbit Q V)
  obtain ⟨d,hd,ρ,paint,legal,shift,free,balance⟩ := filled_weighted_initial_vertex_sheets
    disc K loops geometry embed L images (fun i : Orbit Q V=>i.out) label equivariant N k moves μ invariant proper
  have facetMoves (g : Q) (v : V) (z : Z) (hz : z∈facets v) : g • z∈facets (g • v) := by
    have moved := filled_incident_wall_labels_move disc K loops geometry embed L images label equivariant g v
    change (facets v).image (MulAction.toPerm g)=facets (g • v) at moved
    rw [←moved]
    exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
  refine ⟨d,hd,vertexSheetAction ρ,transportedSheetPaint k paint,
    vertex_sheet_action_one ρ,vertex_sheet_action_mul ρ,?_,?_,?_,?_⟩
  · intro g v s fixed stays
    exact transported_sheet_action_is_free ρ free fixed s stays
  · exact transported_sheet_paint_proper N k paint moves legal
  · exact transported_sheet_paint_type_moves N k facets ρ paint moves facetMoves shift
  · exact transported_sheet_face_count N k facets paint moves facetMoves μ invariant balance

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_initial_sheet_coordinates
