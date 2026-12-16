import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedAmbientReturnPhase
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedCommonBoundaryGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.IsometricCommonBoundaryCovers

/-! Match the two marked boundary return quotients in the
principal dual, then take compatible normal vertex kernels. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section
set_option quotPrecheck false
set_option Elab.async false

variable {G V T : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {seeds : List (Set G)} {ev : T→G}
variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
variable (project : G → V) (projectMoves : ∀ g h : G,project (g*h)=g • project h)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart, transverseTrace project d∈orbits seeds)
variable (disc : Discrete seeds) (family : LocalFamily seeds)
variable (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x))
local notation "Bank" => (transverseDualBank project tree distinct included)
local notation "D" => (regionDistance (principal seeds 1))
variable (e : X.Dart)
local notation "q" => (fun b : Bool=>vertexClass G (chosenEndpoint e.fst e.snd b))
local notation "A" => (fun b : Bool=>MulAction.stabilizer G (q b).out)
local notation "d" => (fun b : Bool=>(markedIncidentDart moves e.adj (q b) ⟨b,rfl⟩).val)
local notation "η" => (endpointIncidence (G:=G) e.fst e.snd)

include moves projectMoves family stabs in
set_option maxHeartbeats 3000000 in
theorem cofinal_compatible_vertex_kernels_from_principal_boundaries
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (mark : ∀ i : TreeFilling.Orbit G V, OrbitMarking m i)
    (qc : ∀ x y,X.Adj x y→∃ R,IsQuasiconvex m (edgeGroup G x y) R)
    (models : ∀ i : TreeFilling.Orbit G V, VirtualFiniteSpecialModel (MulAction.stabilizer G i.out))
    (sep : ∀ i : TreeFilling.Orbit G V,
      let Aᵢ := MulAction.stabilizer G i.out
      letI := @WNPlane.projectLaw Aᵢ Aᵢ.toGroup
      QuasiconvexSubgroupSeparability (mark i).marking)
    (B : ℕ) (hyper : Rips.FourPoint D B)
    (safe : WithoutInversions G X)
    (allBank : ∀ a, (Bank a).Nonempty) (bankInj : Function.Injective Bank)
    (one : ∀ x y,X.Adj x y→Cross G e.fst e.snd x y)
    (cross : ∀ a b : X.Dart, Cross G a.fst a.snd b.fst b.snd)
    (apart : ∀ (a : X.Dart) (g : G), Infinite (edgeGroup G a.fst a.snd ⊓
      (edgeGroup G a.fst a.snd).map (MulAut.conj g).toMonoidHom : Subgroup G) → g∈edgeGroup G a.fst a.snd) :
    CofinalCompatibleVertexKernels (G:=G) e.fst e.snd := by
  let _ : Fact (WNPlane.TreeAction.Preserves G X) := ⟨moves⟩
  let _ := vertexAction disc
  obtain ⟨F,metricF,naturalF⟩ := marked_end_banks_have_equivariant_common_chart tree moves project projectMoves
    distinct included disc e
  let first : Bank (d false) := ⟨(allBank (d false)).choose,(allBank (d false)).choose_spec⟩
  let anchor (b : Bool) : Bank (d b) := match b with
    | false => first
    | true => F first
  let root (b : Bool) : atVertexChamber tree project distinct included (q b).out :=
    ⟨(anchor b).val,transverse_dual_bank_in_chamber project tree distinct included (d b) (anchor b).property⟩
  obtain ⟨S,idxS,developed⟩ := marked_endpoint_developments_with_common_trace tree moves project projectMoves
    distinct included disc m C hyp mark e family stabs qc models sep root
  let P (b : Bool) := Classical.choice (developed b)
  let _ (b : Bool) : Fintype (P b).chart.L := (P b).chart.finiteL
  let _ (b : Bool) : Finite (P b).chart.V := (P b).chart.finiteV
  let Xc (b : Bool) := (P b).chart.localModel
  let o (b : Bool) := (P b).chart.base
  let _ (b : Bool) : MulAction (loops (Xc b) (o b)) (sites (Xc b) (o b)) := Development.deck (Xc b) (o b)
  let _ (b : Bool) : MulAction (A b) (IncidentDart (X:=X) (q b).out) := incidentDartAction moves (q b).out
  have preferred (b : Bool) := prepared_returns_on_developed_endpoint tree moves project projectMoves distinct included disc
    m e b (P b) family (anchor b).property allBank bankInj one cross apart (mark (q b)) B hyper
  choose T₀ form using preferred
  let T := (T₀ false).toSubgroup⊓(T₀ true).toSubgroup
  let _ : T.FiniteIndex := inferInstanceAs ((T₀ false).toSubgroup⊓(T₀ true).toSubgroup).FiniteIndex
  have below (b : Bool) : T≤(T₀ b).toSubgroup := by
    cases b
    · exact inf_le_left
    · exact inf_le_right
  choose J fin ready using fun b=>form b T inferInstance (below b)
  let _ (b : Bool) : (J b).FiniteIndex := fin b
  let R (b : Bool) := Classical.choice (ready b)
  let W (b : Bool) := (R b).model.boundary
  let E₀ (b : Bool) := deckMapIntoVertex (Xc b) (o b) (P b).deck (P b).chart.groupChart
  have inside (b : Bool) : Bank (d b) ⊆ atVertexChamber tree project distinct included (q b).out :=
    incident_bank_in_endpoint_chamber tree project distinct included e b
      (markedIncidentDart moves e.adj (q b) ⟨b,rfl⟩)
  let get (b : Bool) : Bank (d b) ≃ (W b).carrier :=
    ((P b).chart.boundaryChart (Bank (d b)) (inside b)).trans (Set.equivOfEq (R b).model.carrier.symm)
  have norm (b : Bool) (x y : Bank (d b)) : (metric (Xc b) (o b)).d (get b x).val (get b y).val=(D).d x.val y.val :=
    (P b).chart.boundary_isometric (Bank (d b)) (inside b) x y
  have anchorValue (b : Bool) : (get b (anchor b)).val=baseSite (Xc b) (o b) := (P b).chart.based
  have natural (b : Bool) (h : S) (x y : Bank (d b)) :
      (η b h.val).val • x.val=y.val ↔ (W b).groupMap h • (get b x).val=(get b y).val := by
    have read := (P b).chart.boundary_chart_intertwines (Bank (d b)) (inside b) ((W b).groupMap h) x y
    have ambient : (P b).chart.deckInAmbient ((W b).groupMap h)=(η b h.val).val := by
      rw [(R b).model.groupMap]
      exact (P b).chart.marked_trace_value (η b) S (P b).trace h
    rw [ambient] at read
    exact read
  let chart := (get false).symm.trans (F.trans (get true))
  have base : chart ⟨baseSite (Xc false) (o false),(R false).model.root⟩ =
      ⟨baseSite (Xc true) (o true),(R true).model.root⟩ := by
    have x : (get false) first=⟨baseSite (Xc false) (o false),(R false).model.root⟩ :=
      Subtype.ext (anchorValue false)
    rw [←x]
    change (get true) (F ((get false).symm ((get false) first)))=_
    rw [(get false).symm_apply_apply]
    exact Subtype.ext (anchorValue true)
  have isometry (x y : (W false).carrier) :
      (metric (Xc true) (o true)).d (chart x).val (chart y).val =
        (metric (Xc false) (o false)).d x.val y.val := by
    obtain ⟨x,rfl⟩ := (get false).surjective x
    obtain ⟨y,rfl⟩ := (get false).surjective y
    change (metric (Xc true) (o true)).d (get true (F ((get false).symm (get false x)))).val
      (get true (F ((get false).symm (get false y)))).val=_
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (norm true (F x) (F y)).trans ((metricF x y).trans (norm false x y).symm)
  have equivariant (h : S) (x y : (W false).carrier) :
      (W false).groupMap h • x.val=y.val ↔ (W true).groupMap h • (chart x).val=(chart y).val := by
    obtain ⟨x,rfl⟩ := (get false).surjective x
    obtain ⟨y,rfl⟩ := (get false).surjective y
    change (W false).groupMap h • (get false x).val=(get false y).val ↔
      (W true).groupMap h • (get true (F ((get false).symm (get false x)))).val=
        (get true (F ((get false).symm (get false y)))).val
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (natural false h x y).symm.trans ((naturalF h.val x y).trans (natural true h _ _))
  let pre (b : Bool) := vertexCompletionPreKernel (Xc b) (o b) (P b).deck (P b).chart.groupChart (J b) (W b)
  have preFinite (b : Bool) : (pre b).FiniteIndex := by
    let _ := (P b).index
    let _ := (W b).preferred.finite
    let _ : (basedDeck (Xc b) (o b) (J b)).FiniteIndex := inferInstance
    let _ : (deckCompletionVertexKernel (Xc b) (o b) (J b) (W b).preferred).FiniteIndex :=
      lifted_completion_kernel_finite_index _ _
    exact finite_index_of_ambient_deck_kernel (Xc b) (o b) (P b).deck (P b).chart.groupChart _
  intro given
  let depth (b : Bool) := commonReturnDepth e pre preFinite given (q b)
  let cover (b : Bool) := (depth b).comap (E₀ b)
  obtain ⟨Q,gr,finQ,πL,πR,equal,smallL,smallR⟩ :=
    common_intrinsic_return_kernels_of_isometric_boundaries (Xc false) (Xc true) (o false) (o true)
      (J false) (J true) (W false) (W true) T (R false).model.trace (R true).model.trace
      chart equivariant (P false).chart.ir (P true).chart.ir isometry
      (R false).model.short (R true).model.short (cover false) (cover true)
      (R false).model.root (R true).model.root (R false).model.coordinates (R true).model.coordinates base
      (R false).model.exactWalls (R true).model.exactWalls
  let _ := gr
  let _ := finQ
  let π (b : Bool) : Artin (adj (W b).preferred.model.Y) →* Q := match b with
    | false => πL
    | true => πR
  let K (b : Bool) := (markedReturnKernel (Xc b) (o b) (J b) (W b) (π b)).comap (W b).groupMap
  let L := (K false).map S.subtype
  have traces (b : Bool) : (K b).map S.subtype=L := by
    cases b
    · rfl
    · exact congrArg (fun k : Subgroup S=>k.map S.subtype) equal.symm
  have small (b : Bool) : K b≤(cover b).toSubgroup.comap (W b).groupMap := by
    cases b
    · exact fun _ h=>(smallL h).1
    · exact fun _ h=>(smallR h).1
  let phase₀ (b : Bool) := ambientPhaseOfPreparedReturn tree moves project projectMoves distinct included disc e b
    (P b) (J b) (R b) (π b) allBank
  let phase (b : Bool) : AmbientPhaseReturn moves e b L := {
    wallDeck := (phase₀ b).wallDeck
    vertexKernel := (phase₀ b).vertexKernel
    fullKernel := (phase₀ b).fullKernel
    finite := (phase₀ b).finite
    restriction := (phase₀ b).restriction.trans (traces b)
    closed := (phase₀ b).closed
    controls := (phase₀ b).controls }
  have deep (b : Bool) : L≤(depth b).toSubgroup.comap (η b) := by
    rw [←traces b]
    exact ambient_phase_trace_is_deep tree moves project projectMoves distinct included disc e b (P b) (J b)
      (R b) (π b) (depth b) (small b)
  obtain ⟨data,below⟩ := compatible_return_data_of_two_phases moves e pre preFinite safe L phase given
    (fun _=>rfl) deep
  exact compatible_normal_vertex_kernels_from_returns e.fst e.snd data given below

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.cofinal_compatible_vertex_kernels_from_principal_boundaries
