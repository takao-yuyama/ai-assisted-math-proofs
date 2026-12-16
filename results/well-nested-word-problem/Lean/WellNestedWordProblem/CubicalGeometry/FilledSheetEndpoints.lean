import WellNestedWordProblem.CubicalGeometry.FilledSheetLayers
import WellNestedWordProblem.CubicalGeometry.FilledInitialSheetCoordinates
import WellNestedWordProblem.CubicalGeometry.RigidSheetFiniteDetection
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteSpecialModels

/-! Start with the finite weighted sheets and complete them by
descending through the colours. The completed rigid matching
detects every nonidentity element in an original cell image. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.MalnormalSpecialQuotients MeasureTheory Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 4300000
noncomputable section

variable {G Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "H" => (filledOrbitGraph disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledSheetEndpoints : MulAction Quo V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledSheetEndpoints : MulAction Quo E := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledSheetEndpoints : MulAction Quo W := filledWallAction disc K loops

private theorem subsingleton_virtual_special (A : Type) [Group A] [Subsingleton A] :
    VirtualFiniteSpecialModel A := by
  have _ : IsFreeGroup (⊤ : Subgroup A) := by
    apply IsFreeGroup.ofUniqueLift PEmpty PEmpty.elim
    intro K _ f
    refine ⟨1,fun x=>PEmpty.elim x,?_⟩
    intro g _
    ext x
    have eq : x=1 := Subsingleton.elim ..
    rw [eq,map_one,map_one]
  exact ⟨⊤,inferInstance,free_model⟩

theorem filled_sheet_initial_layer [Countable Z] [MulAction Quo Z] {B : Graded V} {k : ℕ}
    (label : W→Z) (N : Z→Finset Z)
    (labels : ∀ (g : Quo) w,label (g • w)=g • label w)
    (moves : ∀ (g : Quo) a b,b∈N a ↔ g • b∈N (g • a))
    (L : LocalFamily seeds) (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (images : ∀ c : Finset (Orientation seeds),Good c →
      Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (edges : B.edge=(H).Adj) (μ : ProbabilityMeasure (Z→Fin (k+1)))
    (invariant : ∀ g : Quo,μ.map (InvariantGraphColoring.permute (MulAction.toPerm g))=μ)
    (proper : ∀ᵐ c ∂μ.toMeasure,∀ a b,b∈N a → c a≠c b) :
    Nonempty (FilledSheetLayer disc K loops B label N k (k+1)) := by
  obtain ⟨d,positive,ρ,paint,one,prod,free,proper,shift,balance⟩ :=
    filled_initial_sheet_coordinates disc K loops geometry embed L images label labels N k moves μ invariant proper
  let P := PartialChamberSheets.empty B (Fin d)
  let _ : Nonempty (Fin d) := ⟨⟨0,positive⟩⟩
  have source (e : E) :
      label (Wall e)∈filledIncidentWallLabels disc K loops geometry embed L images label (Src e) :=
    (filled_incident_wall_label_iff disc K loops geometry embed L images label).mpr ⟨e,rfl,rfl⟩
  have atDst (e : E) :
      label (Wall e)∈filledIncidentWallLabels disc K loops geometry embed L images label (Dst e) :=
    (filled_incident_wall_label_iff disc K loops geometry embed L images label).mpr
      ⟨Rev e,filled_germ_reverse_source disc K e,congrArg label (filled_wall_of_reverse_germ disc K loops e)⟩
  have stamp (g : Quo) (x : V×Fin d) (e : E) (atX : Src e=x.1) :
      Same N (k+1) (paint (g • x.1,ρ g x.1 x.2)) (fun z=>paint x (g⁻¹ • z)) (label (Wall (g • e))) := by
    have atMove := source (g • e)
    rw [filled_germ_source_moves,atX] at atMove
    have centered := shift g x.1 x.2 _ atMove
    exact (CubicalGeometry.WallColoring.same_stabilizes_at_color_rank N k _ _ _ (Nat.le_of_lt_succ
      (paint (g • x.1,ρ g x.1 x.2) (label (Wall (g • e)))).isLt)).mp centered
  let D : FilledPanelDynamics disc K loops P label paint :=
    ⟨ρ,one,prod,edges,fun _ {_ _} h=>h.2.elim,fun g x e atX=>
      ((stamp g x e atX).color N).trans (by rw [filled_wall_of_germ_moves,labels,inv_smul_smul])⟩
  have counts : FilledFaceCounts disc K loops label N (k+1) (k+1) paint :=
    filled_face_counts_full_type disc K loops label N k paint
      (fun e=>balance (Src e) (Dst e) (label (Wall e)) (source e) (atDst e))
  let _ := filledPanelSiteAction disc K loops P label paint D
  have siteFree (g : Quo) (x : V×Fin d) (eq : g • x=x) : g=1 :=
    free g x.1 x.2 (congrArg (fun z : V×Fin d=>z.1) eq) (congrArg (fun z : V×Fin d=>z.2) eq)
  have rigid : RigidLiftedCubes (Q:=Quo) Prod.fst P.liftedEdge := by
    have eq : P.liftedEdge=(fun _ _=>False) := by
      funext x y
      exact propext (iff_false_intro And.right)
    rw [eq]
    exact empty_edges_rigid_lifted_cubes Prod.fst siteFree
  have chamber (x : V×Fin d) :
      VirtualFiniteSpecialModel (MulAction.stabilizer Quo (reachedSites P.liftedEdge x)) := by
    let A := MulAction.stabilizer Quo (reachedSites P.liftedEdge x)
    have fixed (g : A) : g.val=1 := by
      have member : x∈reachedSites P.liftedEdge x := ReflTransGen.refl
      have actual : g.val • x∈reachedSites P.liftedEdge x := by
        have moves : g.val • x∈g.val • reachedSites P.liftedEdge x := Set.smul_mem_smul_set member
        rwa [show g.val • reachedSites P.liftedEdge x=reachedSites P.liftedEdge x from g.property] at moves
      apply siteFree g.val x
      have returned : ∀ {y},ReflTransGen P.liftedEdge x y → y=x := by
        intro y p
        cases p with
        | refl => rfl
        | tail _ edge => exact edge.2.elim
      exact returned actual
    let _ : Subsingleton A := ⟨fun u v=>Subtype.ext ((fixed u).trans (fixed v).symm)⟩
    exact subsingleton_virtual_special A
  exact ⟨{
    Sheet := Fin d
    finite := inferInstance
    inhabited := inferInstance
    matching := P
    paint := paint
    dyn := D
    proper := proper
    edgeLevel := fun {_ _} h=>h.2.elim
    matched := fun {_ _} h=>h.2.elim
    total := fun x e _ level=>((paint x (label (Wall e))).isLt.not_ge level).elim
    naturalTypes := stamp
    balance := counts
    rigid := rigid
    chamberModels := chamber }⟩

theorem filled_sheet_final_layer_detection [MulAction Quo Z] {B : Graded V} {k : ℕ}
    (label : W→Z) (N : Z→Finset Z) (embed : CellsEmbedded seeds K)
    (o : V) (root : ∀ v,B.level v=0 → v=o)
    (layer : FilledSheetLayer disc K loops B label N k 0) :
    ∃ N : FiniteIndexNormalSubgroup Quo,∀ c : Finset (Orientation seeds),Good c →
      ∀ a∈(stabilizer c).map (QuotientGroup.mk' K),a∈N → a=1 := by
  let U := layer.Sheet
  let _ : Finite U := layer.finite
  let _ : Nonempty U := layer.inhabited
  let P := layer.matching
  let dyn := layer.dyn
  let _ := filledPanelSiteAction disc K loops P label layer.paint dyn
  have total {x y : V} (xy : B.edge x y) (s : U) : ∃ t,P.edge x y s t := by
    obtain ⟨e,atX,atY⟩ := filled_adjacency_has_germ disc K (dyn.edgeGraph ▸ xy : (H).Adj x y)
    obtain ⟨t,reads⟩ := layer.total (x,s) e atX (Nat.zero_le _)
    rw [atY] at reads
    exact ⟨t,reads.2⟩
  have adj (g : Quo) {x y : V} (xy : B.edge x y) : B.edge (g • x) (g • y) := by
    rw [dyn.edgeGraph]
    have base : (H).Adj x y := dyn.edgeGraph ▸ xy
    exact filled_orbit_group_moves_adjacency disc K g base
  have matchMoves (g : Quo) {x y : V} (xy : B.edge x y) {s t : U} (h : P.edge x y s t) :
      P.edge (g • x) (g • y) (dyn.perm g x s) (dyn.perm g y t) :=
    (dyn.preserves g (show P.liftedEdge (x,s) (y,t) from ⟨xy,h⟩)).2
  let D := P.completedAction (fun {_ _}=>total) dyn.perm dyn.one dyn.mul (fun g {_ _}=>adj g)
    (fun g {_ _} xy {_ _}=>matchMoves g xy)
  refine finite_kernel_from_rigid_filled_sheets disc K loops embed dyn.edgeGraph o root D ?_
  exact rigid_lifted_cubes_pullback (Q:=Quo) Prod.fst id (fun _ _=>rfl) layer.rigid
    (fun {x y} h=>⟨h.1,(P.reading_iff (fun {_ _}=>total) h.1 x.2 y.2).mp h.2⟩)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_sheet_initial_layer
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_sheet_final_layer_detection
