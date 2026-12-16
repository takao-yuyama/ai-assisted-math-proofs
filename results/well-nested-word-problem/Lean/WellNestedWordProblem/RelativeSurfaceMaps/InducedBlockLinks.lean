import WellNestedWordProblem.RelativeSurfaceMaps.InducedVertexBlock
import WellNestedWordProblem.RelativeSurfaceMaps.VertexBlockLinks

/-! The source links of an induced block are the original marked
Whitehead graphs at its physical vertices. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} (A : Origami H) [Fintype I]
variable (global : A.Global) (separated : A.SeparatesVisits) (c : A.VertexComponent)
variable (essential : A.Essential)
variable (folded : Folded (A.quotient global separated).src (A.quotient global separated).dst
  (A.quotient global separated).label)
variable (read : H.EdgesRead) (visited : ∀ u : H.V, ∃ s : H.Visit, H.vertex s = u)

noncomputable def inducedBlockTurnEquiv (v : A.BlockVertex c) :
    LocalPiece.TurnEquiv (H.localPiece v.val)
      ((A.inducedBlock global separated c essential folded read visited).link v) := by
  let B := A.inducedBlock global separated c essential folded read visited
  let L := B.link v
  change LocalPiece.TurnEquiv (H.localPiece v.val) L
  have equalPhases : (H.localPiece v.val).used = L.used := by
    apply Finset.ext
    intro t
    change t ∈ H.used v.val ↔ t ∈ B.linkPhases v
    constructor
    · intro h
      obtain ⟨s,there,phase⟩ := H.mem_used.mp h
      have here : A.vertexComponent (H.vertex s) = c :=
        (congrArg A.vertexComponent there).trans v.property
      have used : t ∈ B.phases := phase ▸ A.sourcePhase_mem global separated c s here
      let q : B.phases := ⟨t,used⟩
      refine (B.mem_linkPhases (v := v) (t := t)).mpr ⟨used,Subtype.ext ?_⟩
      exact (congrArg H.vertex (A.blockVisit_eq global separated c q s here phase)).trans there
    · intro hit
      obtain ⟨used,here⟩ := (B.mem_linkPhases (v := v) (t := t)).mp hit
      let q : B.phases := ⟨t,used⟩
      exact H.mem_used.mpr ⟨A.blockVisit global separated c q, congrArg Subtype.val here,
        A.blockVisit_phase global separated c q⟩
  let into (d : H.Darts v.val) : L.V :=
    ⟨⟨d.val,(congrArg A.vertexComponent (H.dart_origin v.val d)).trans v.property⟩,
      Subtype.ext (H.dart_origin v.val d)⟩
  let back (d : L.V) : H.Darts v.val := by
    refine ⟨d.val.val,?_⟩
    obtain ⟨s,hit⟩ := read d.val.val.1
    obtain ⟨f,eq,_⟩ := H.flag_over s d.val.val hit
    exact ⟨f,(H.flag_origin f).symm.trans ((congrArg (initialEnd H.src H.dst) eq).trans
      (congrArg Subtype.val d.property)),eq⟩
  let vertices : (H.localPiece v.val).V ≃ L.V :=
    ⟨into,back,fun d => Subtype.ext rfl,fun d => Subtype.ext (Subtype.ext rfl)⟩
  refine ⟨equalPhases,vertices,?_⟩
  intro t h b
  let s := H.visitOf v.val t h
  have here : A.vertexComponent (H.vertex s) = c :=
    (congrArg A.vertexComponent (H.visit_site v.val t h)).trans v.property
  let h' : t ∈ L.used := equalPhases ▸ h
  let tag : B.phases := ⟨t,((B.mem_linkPhases (v := v) (t := t)).mp h').choose⟩
  apply Subtype.ext
  apply Subtype.ext
  change H.flagDart (s,b) = H.flagDart (A.blockVisit global separated c tag,b)
  exact congrArg (fun u => H.flagDart (u,b))
    (A.blockVisit_eq global separated c tag s here (H.visit_phase v.val t h)).symm

theorem inducedBlock_links (v : A.BlockVertex c) (uncut : (H.localPiece v.val).Uncut)
    (connected : ∀ d e : H.Darts v.val,
      (H.localPiece v.val).component d = (H.localPiece v.val).component e) :
    let L := (A.inducedBlock global separated c essential folded read visited).link v
    L.Uncut ∧ ∀ d e : L.V, L.component d = L.component e := by
  let E := A.inducedBlockTurnEquiv global separated c essential folded read visited v
  exact ⟨E.uncut uncut,E.connected connected⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.inducedBlockTurnEquiv
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.inducedBlock_links
