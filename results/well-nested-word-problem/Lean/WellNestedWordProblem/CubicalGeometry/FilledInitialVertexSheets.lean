import WellNestedWordProblem.CubicalGeometry.FilledChamberWeights
import WellNestedWordProblem.CubicalGeometry.ChamberTypeActions
import WellNestedWordProblem.CubicalGeometry.RegularWeightedSheets
import WellNestedWordProblem.MalnormalSpecialQuotients.VertexSheetCoordinates

/-! Give each orbit representative finitely many properly coloured
sheets. Its stabilizer acts freely, respecting the coloured types,
and all equal-mass observations retain their counted weights. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.CubicalGeometry.Gluing MeasureTheory
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped BigOperators Classical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "W" => (FilledWall disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledInitialVertexSheets : MulAction Q V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledInitialVertexSheets : MulAction Q W := filledWallAction disc K loops

theorem filled_vertex_orbits_are_finite (L : LocalFamily seeds) : Finite (Orbit Q V) := by
  obtain ⟨I,fin,anchor,bank⟩ := filled_vertices_have_finite_orbit_bank disc K L
  let _ : Finite I := fin
  refine Finite.of_surjective (fun i=>vertexClass Q (anchor i)) ?_
  intro orbit
  obtain ⟨v,rfl⟩ := Quotient.mk_surjective orbit
  have visited := bank.symm ▸ (Set.mem_univ v)
  obtain ⟨i,g,read⟩ := visited
  exact ⟨i,(vertex_class_smul Q g.val (anchor i)).symm.trans (congrArg (vertexClass Q) read)⟩

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable (L : LocalFamily seeds)
variable (images : ∀ u : Finset (Orientation seeds),Good u →
  Finite ((stabilizer u).map (QuotientGroup.mk' K)))

theorem filled_weighted_initial_vertex_sheets {I : Type} [Fintype I] [Countable Z] [MulAction Q Z]
    (anchor : I→V) (label : W→Z) (equivariant : ∀ (g : Q) w,label (g • w)=g • label w)
    (N : Z→Finset Z) (k : ℕ) (moves : ∀ (g : Q) a b,b∈N a ↔ g • b∈N (g • a))
    (μ : ProbabilityMeasure (Z→Fin (k+1)))
    (invariant : ∀ g : Q,μ.map (InvariantGraphColoring.permute (MulAction.toPerm g))=μ)
    (proper : ∀ᵐ c ∂μ.toMeasure,∀ a b,b∈N a → c a≠c b) :
    let facets (i : I) := filledIncidentWallLabels disc K loops geometry embed L images label (anchor i)
    let obs (i : I) := chamberType N k (facets i)
    ∃ d : ℕ,0<d ∧ ∃ ρ : ∀ i,MulAction.stabilizer Q (anchor i)→*Equiv.Perm (Fin d),
      ∃ paint : I→Fin d→Z→Fin (k+1),
        (∀ i s a b,b∈N a → paint i s a≠paint i s b) ∧
        (∀ i (g : MulAction.stabilizer Q (anchor i)) s,
          obs i (paint i (ρ i g s))=obs i (fun a=>paint i s (g.val⁻¹ • a))) ∧
        (∀ i g s,ρ i g s=s → g=1) ∧
        ∀ i j (S : Finset (ChamberType N k (facets i))) (T : Finset (ChamberType N k (facets j))),
          μ.toMeasure ((obs i) ⁻¹' (S:Set _))=μ.toMeasure ((obs j) ⁻¹' (T:Set _)) →
          Nat.card {s : Fin d // obs i (paint i s)∈S}=Nat.card {s : Fin d // obs j (paint j s)∈T} := by
  classical
  intro facets obs
  let H (i : I) := MulAction.stabilizer Q (anchor i)
  let T (i : I) := ChamberType N k (facets i)
  let _ (i : I) : Finite (H i) := filled_vertex_stabilizers_are_finite disc K images (anchor i)
  let _ (i : I) : MulAction (H i) Z := MulAction.compHom Z (H i).subtype
  have mv (i : I) (g : H i) (a b : Z) : b∈N a ↔ g • b∈N (g • a) := moves g.val a b
  have facetsMove (i : I) (g : H i) (a : Z) (ha : a∈facets i) : g • a∈facets i := by
    have atAnchor : g.val • anchor i=anchor i := g.property
    have moved := filled_incident_wall_labels_move disc K loops geometry embed L images label
      equivariant g.val (anchor i)
    rw [atAnchor] at moved
    change (facets i).image (MulAction.toPerm g.val)=facets i at moved
    rw [←moved]
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
  let _ (i : I) : MulAction (H i) (T i) := chamberTypeAction N k (facets i) (mv i) (facetsMove i)
  obtain ⟨d,positive,a,total,witness,join⟩ := filled_chamber_weights_from_color_law
    disc K loops geometry embed L images anchor label N k μ proper
  have stable (i : I) (g : H i) (t : T i) : a i (g • t)=a i t := by
    have preserves (h : H i) : μ.map (InvariantGraphColoring.permute (MulAction.toPerm h))=μ := invariant h.val
    have same := chamber_type_action_measure N k (facets i) (mv i) (facetsMove i) μ preserves g t
    have equality := join i i {g • t} {t} (by simpa using same)
    simpa using equality
  obtain ⟨m,hm,ρ,kind,equiv,free,count⟩ := common_degree_free_weighted_actions a stable d total
  have live (i : I) (s : Fin (m*d)) : 0<a i (kind i s) := by
    let _ : Nonempty {t : Fin (m*d) // kind i t=kind i s} := ⟨⟨s,rfl⟩⟩
    have pos : 0<Nat.card {t : Fin (m*d) // kind i t=kind i s} := Nat.card_pos
    rw [count] at pos
    exact Nat.pos_of_ne_zero (fun e=>by simp [e] at pos)
  choose paint correct reads using (fun i s=>witness i (kind i s) (live i s))
  have readType (i : I) (s : Fin (m*d)) : obs i (paint i s)=kind i s := reads i s
  refine ⟨m*d,Nat.mul_pos hm positive,ρ,paint,correct,?_,free,?_⟩
  · intro i g s
    change obs i (paint i (ρ i g s))=g • obs i (paint i s)
    rw [readType,readType,equiv]
  · have sizes (i : I) (S : Finset (T i)) :
        Nat.card {s : Fin (m*d) // obs i (paint i s)∈S}=m*(∑ a'∈S,a i a') := by
      let Present := {s : Fin (m*d) // obs i (paint i s)∈S}
      let cell (s : Present) : S := ⟨kind i s.val,(readType i s.val) ▸ s.property⟩
      let adjusted (t : S) : {s : Present // cell s=t} ≃ {s : Fin (m*d) // kind i s=t.val} := {
        toFun s := ⟨s.val.val,congrArg Subtype.val s.property⟩
        invFun s := ⟨⟨s.val,by rw [readType,s.property]; exact t.property⟩,Subtype.ext s.property⟩
        left_inv _ := Subtype.ext (Subtype.ext rfl)
        right_inv _ := Subtype.ext rfl }
      let fibers := (Equiv.sigmaFiberEquiv cell).symm.trans (Equiv.sigmaCongrRight adjusted)
      rw [Nat.card_congr fibers,Nat.card_sigma,Finset.mul_sum]
      rw [←Finset.sum_attach S (fun t=>m*a i t)]
      exact Finset.sum_congr rfl (fun x _=>count i x.val)
    intro i j S T same
    rw [sizes,sizes,join i j S T same]

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_weighted_initial_vertex_sheets
