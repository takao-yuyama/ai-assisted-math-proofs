import WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiBlockCounts
import WellNestedWordProblem.RelativeSurfaceMaps.CompatibleOrigami
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralSplices
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralValence

/-! Extract the marked vertex block from an essential origami. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open SimpleGraph WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E}

namespace Projection

variable {H G : PeripheralGraph w} (P : Projection H G)

theorem folded_labels (imm : Folded H.src H.dst P.edgeMap) (target : Folded G.src G.dst G.label) :
    Folded H.src H.dst H.label := by
  constructor
  · intro e f names site
    exact imm.outgoing e f (target.outgoing _ _ ((P.label e).trans (names.trans (P.label f).symm))
      ((P.source e).symm.trans ((congrArg P.vertexMap site).trans (P.source f)))) site
  · intro e f names site
    exact imm.incoming e f (target.incoming _ _ ((P.label e).trans (names.trans (P.label f).symm))
      ((P.target e).symm.trans ((congrArg P.vertexMap site).trans (P.target f)))) site

/-- A projection to a folded marked graph gives an origami quotient
which is itself folded over the target alphabet. -/
theorem exists_origami_with_folded_labels (injective : ∀ u, Function.Injective (P.loopMap u))
    (target : Folded G.src G.dst G.label) :
    ∃ (A : Origami H) (essential : A.Essential) (separated : A.SeparatesVisits),
      let Q := A.quotient (A.global_of_local essential.local_consistency) separated
      Folded Q.src Q.dst Q.label := by
  obtain ⟨A,essential,separated,after,imm,_⟩ :=
    P.loopMap_injective_iff_exists_compatibleOrigami.mp injective
  exact ⟨A,essential,separated,after.folded_labels imm target⟩

end Projection

namespace Origami

variable {H : PeripheralGraph w} (A : Origami H) [Fintype I]
variable (global : A.Global) (separated : A.SeparatesVisits) (c : A.VertexComponent)

noncomputable def blockVisit (t : A.blockPhases global separated c) : H.Visit :=
  (A.quotient global separated).visitOf c t.val t.property

private theorem blockVisit_at (t : A.blockPhases global separated c) :
    A.vertexComponent (H.vertex (A.blockVisit global separated c t)) = c := by
  have eq := (A.quotient global separated).visit_site c t.val t.property
  exact (A.origin_quotientDart global (H.dart (A.blockVisit global separated c t))).symm.trans eq

theorem blockVisit_phase (t : A.blockPhases global separated c) :
    H.phase (A.blockVisit global separated c t) = t.val :=
  (A.quotient global separated).visit_phase c t.val t.property

theorem blockVisit_eq (t : A.blockPhases global separated c) (s : H.Visit)
    (atBlock : A.vertexComponent (H.vertex s) = c) (phase : H.phase s = t.val) :
    A.blockVisit global separated c t = s :=
  (A.quotient global separated).visit_eq c t.val t.property s
    ((A.origin_quotientDart global (H.dart s)).trans atBlock) phase

/-- The physical vertex at which an occupied turn of the quotient block
was read before taking the quotient. -/
noncomputable def blockSite (t : A.blockPhases global separated c) : A.BlockVertex c :=
  ⟨H.vertex (A.blockVisit global separated c t), A.blockVisit_at global separated c t⟩

/-- A flag of a turn retains the actual source dart at that end. -/
noncomputable def blockOwner (f : Active (A.blockPhases global separated c)) : A.BlockDart c :=
  let t : A.blockPhases global separated c := ⟨f.val.1,f.property⟩
  let g : WellNestedWordProblem.GraphPair.Flag H.Visit := (A.blockVisit global separated c t,f.val.2)
  ⟨H.flagDart g, (congrArg A.vertexComponent (H.flag_origin g)).trans
    (A.blockVisit_at global separated c t)⟩

theorem sourcePhase_mem (s : H.Visit) (site : A.vertexComponent (H.vertex s) = c) :
    H.phase s ∈ A.blockPhases global separated c :=
  (A.quotient global separated).mem_used.mpr
    ⟨s,(A.origin_quotientDart global (H.dart s)).trans site,rfl⟩

theorem blockSite_surjective (visited : ∀ u : H.V, ∃ s : H.Visit, H.vertex s = u) :
    Function.Surjective (A.blockSite global separated c) := by
  intro u
  obtain ⟨s, atSite⟩ := visited u.val
  have hc : A.vertexComponent (H.vertex s) = c := (congrArg A.vertexComponent atSite).trans u.property
  let tag : A.blockPhases global separated c := ⟨H.phase s,A.sourcePhase_mem global separated c s hc⟩
  refine ⟨tag, Subtype.ext ?_⟩
  exact (congrArg H.vertex (A.blockVisit_eq global separated c tag s hc rfl)).trans atSite

theorem blockOwner_surjective (read : H.EdgesRead) :
    Function.Surjective (A.blockOwner global separated c) := by
  intro d
  obtain ⟨s, hits⟩ := read d.val.1
  obtain ⟨f, atDart,_⟩ := H.flag_over s d.val hits
  have where_ : A.vertexComponent (H.vertex f.1) = c :=
    (congrArg A.vertexComponent ((H.flag_origin f).symm.trans
      (congrArg (initialEnd H.src H.dst) atDart))).trans d.property
  let tag : A.blockPhases global separated c := ⟨H.phase f.1,A.sourcePhase_mem global separated c f.1 where_⟩
  let flag : Active (A.blockPhases global separated c) := ⟨(tag.val,f.2),tag.property⟩
  refine ⟨flag, Subtype.ext ?_⟩
  change H.flagDart (A.blockVisit global separated c tag,f.2) = d.val
  rw [A.blockVisit_eq global separated c tag f.1 where_ rfl]
  exact atDart

theorem blockOwner_site (f : Active (A.blockPhases global separated c)) :
    (A.blockVertexIncidence c).left (A.blockOwner global separated c f) =
      A.blockSite global separated c ⟨f.val.1,f.property⟩ :=
  Subtype.ext (H.flag_origin _)

theorem blockOwner_label (f : Active (A.blockPhases global separated c)) :
    H.dartLabel (A.blockOwner global separated c f).val =
      turnGerm (cyclicNext w) (cyclicDir w) f.val := by
  let tag : A.blockPhases global separated c := ⟨f.val.1,f.property⟩
  change H.dartLabel (H.flagDart (A.blockVisit global separated c tag,f.val.2)) = _
  rw [H.flag_label, A.blockVisit_phase]

/-- The local data at a quotient vertex give a vertex block over the
target Whitehead graph. The phase sets retain the actual marked turns. -/
noncomputable def inducedBlock (essential : A.Essential)
    (folded : Folded (A.quotient global separated).src (A.quotient global separated).dst
      (A.quotient global separated).label)
    (read : H.EdgesRead) (visited : ∀ u : H.V, ∃ s : H.Visit, H.vertex s = u) :
    VertexBlock w where
  Vertex := A.BlockVertex c
  Dart := A.BlockDart c
  Open := A.BlockOpen global c
  Closed := A.BlockClosed c
  phases := A.blockPhases global separated c
  site := A.blockSite global separated c
  origin := (A.blockVertexIncidence c).left
  label d := H.dartLabel d.val
  owner := A.blockOwner global separated c
  openClass := (A.blockEdgeIncidence global c).left
  closedClass := (A.blockVertexIncidence c).right
  site_onto := A.blockSite_surjective global separated c visited
  owner_onto := A.blockOwner_surjective global separated c read
  open_onto := A.block_open_surjective global c
  closed_onto := A.block_closed_surjective c
  flag_origin := A.blockOwner_site global separated c
  flag_label := A.blockOwner_label global separated c
  open_label := by
    intro a b same
    exact A.open_label (Quotient.exact (congrArg Subtype.val same))
  closed_label := by
    intro a b same
    exact A.closed_label (Quotient.exact (congrArg Subtype.val same))
  vertex_connected := (A.block_vertex_tree essential c).connected
  vertex_forest := A.vertexIncidence.restrict_forest A.vertexComponent A.closedOrigin
    A.vertexIncidence.edge_component essential.vertexForest c
  edge_forest := A.block_edge_forest essential c
  local_consistency e a b ea eb :=
    A.block_vertex_local essential c e a b
      (Quotient.exact (congrArg Subtype.val ea)) (Quotient.exact (congrArg Subtype.val eb))
  folded_labels {a b} labels := by
    apply (A.blockEdgeComponent_eq_iff global c a b).mpr
    apply (A.quotientDart_eq_iff a.val b.val).mp
    have names : (A.quotient global separated).dartLabel (A.quotientDart a.val) =
        (A.quotient global separated).dartLabel (A.quotientDart b.val) := labels
    exact (A.quotient global separated).folded_dart_eq folded
      ((A.origin_quotientDart global a.val).trans
        (a.property.trans (b.property.symm.trans (A.origin_quotientDart global b.val).symm))) names

end Origami
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.blockOwner_surjective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.inducedBlock
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.exists_origami_with_folded_labels
