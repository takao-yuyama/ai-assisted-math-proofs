import WellNestedWordProblem.RelativeSurfaceMaps.CanonicalFamilyReplacement
import WellNestedWordProblem.RelativeSurfaceMaps.CircuitSplitting
import WellNestedWordProblem.RelativeSurfaceMaps.RestrictedCircuitMarks

/-! The marking used by the ambient group map agrees with the marking
used for a component replacement, up to conjugating its based rims. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.RelativeSurfaceMaps.Relative

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)
variable (positive : ∀ i, 0 < (w i).length) (c : Cluster G.src G.dst)

local notation "R" => G.connectedPart c
local notation "m" => G.componentMarking positive c
local notation "t" => G.componentTree c
local notation "root" => G.componentRoot c

private theorem map_component_word (p : Word (R).E') :
    FreeGroup.map (Subtype.val : (R).E' → G.E') (value FreeGroup.of p) =
      value FreeGroup.of (rename Subtype.val p) := by
  let name : (R).E' → G.E' := Subtype.val
  change FreeGroup.map name (value FreeGroup.of p) = value FreeGroup.of (rename name p)
  calc
    _ = FreeGroup.map name (FreeGroup.mk p) := by rw [WellNestedWordProblem.BassSerre.CyclicVertex.value_eq,mk_eval]
    _ = FreeGroup.mk (rename name p) := FreeGroup.map.mk
    _ = _ := by rw [WellNestedWordProblem.BassSerre.CyclicVertex.value_eq,mk_eval]

/-- In the same component basis the tree-basing path changes each
old peripheral generator by a conjugation within that component. -/
theorem component_basisTarget_conjugate (j : G.ComponentCircuits positive c) :
    ∃ b : FreeGroup (NonTree (t)), (m).basisTarget (t) j =
      b * (G.componentBasis c).symm (G.componentRim positive c j) * b⁻¹ := by
  let S : Set G.V := {v | component G.src G.dst v = c}
  let closed := G.componentClosed c
  have rootIn : G.componentBase c ∈ S := G.componentBase_lies c
  obtain ⟨here,q,walk,spells⟩ :=
    G.restrict_trace S closed (G.component_stem positive c j) rootIn
  have atEnd : (⟨G.vertex (G.circuitStart positive j.val).val,here⟩ : (R).V) = (m).vertex j :=
    Subtype.ext (G.restrict_vertex S closed ((m).start j)).symm
  have oldPath : Trace (R).src (R).dst (root) q ((m).vertex j) := by
    rw [← atEnd]
    exact walk
  obtain ⟨_,treePath,treeClass⟩ := (m).tree_circuit (t) (G.component_tree_root c) j
  let treeLoop := (R).basedCircuit (root) ((m).start j) ((m).length j) ((m).closed j) treePath
  let oldLoop := (R).basedCircuit (root) ((m).start j) ((m).length j) ((m).closed j) oldPath
  let inc : (R).loopGroup (root) ≃* G.loopGroup (G.componentBase c) :=
    G.restrictLoopEquiv S closed (root)
  have inBasis : (R).loopBasis (t) (G.component_tree_root c) ((m).basisTarget (t) j) = treeLoop :=
    treeClass.symm
  have old : inc oldLoop = G.componentRim positive c j := by
    apply Subtype.ext
    let name : (R).E' → G.E' := Subtype.val
    let stem : Word (R).E' := q
    have names : rename name stem = G.componentStem positive c j := spells
    have stemRead : FreeGroup.map name (value FreeGroup.of stem) =
        value FreeGroup.of (G.componentStem positive c j) :=
      (G.map_component_word c stem).trans (congrArg (value FreeGroup.of) names)
    have wordRead : FreeGroup.map name (value FreeGroup.of ((m).word j)) =
        value FreeGroup.of ((G.firstPhaseMarking positive).word j.val) :=
      (G.map_component_word c ((m).word j)).trans
        (congrArg (value FreeGroup.of) (G.componentMarking_word positive c j))
    change FreeGroup.map name (value FreeGroup.of stem * value FreeGroup.of ((m).word j) *
      (value FreeGroup.of stem)⁻¹) =
      value FreeGroup.of (G.componentStem positive c j) *
        value FreeGroup.of ((G.firstPhaseMarking positive).word j.val) *
        (value FreeGroup.of (G.componentStem positive c j))⁻¹
    simp only [map_mul,map_inv,stemRead,wordRead]
  obtain ⟨k,equal⟩ := (R).basedCircuit_conjugate (root) ((m).start j) ((m).length j) ((m).closed j)
    treePath oldPath
  let basis := G.componentBasis c
  refine ⟨basis.symm (inc k),basis.injective ?_⟩
  calc
    _ = inc treeLoop := congrArg inc inBasis
    _ = inc (k * oldLoop * k⁻¹) := congrArg inc equal
    _ = inc k * G.componentRim positive c j * (inc k)⁻¹ := by simp only [map_mul,map_inv,old]
    _ = _ := by simp only [basis,map_mul,map_inv,MulEquiv.apply_symm_apply]


/-- Realize a replacement over the actual component with precisely
the marks used by the ambient map. -/
theorem component_familyCover [Finite I]
    (S : FreePairFamily ((m).basisTarget (t)))
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i)) :
    ∃ H : PeripheralGraph w, ∃ C : VisitCover H (R) S.sheets,
      H.eulerDefect = S.defect ∧ H.EdgesRead ∧ Nonempty C.Immersion := by
  classical
  let _ := Fintype.ofFinite (G.ComponentCircuits positive c)
  have nonempty (j : G.ComponentCircuits positive c) : (m).word j ≠ [] := by
    intro h
    have spell := (G.componentMarking_word positive c j).symm
    rw [h] at spell
    exact G.firstPhaseMarking_nonempty positive j.val spell
  obtain ⟨H,C,defect,read,immersed⟩ := (m).relativeFamilyCover (t) ((m).restoreBasedFamily (t) S)
    ((m).word_cyclicallyReduced ((R).noBacktracking_of_reduced reduced)) nonempty
  rw [CircuitMarking.restoreBasedFamily_defect] at defect
  revert C immersed
  rw [CircuitMarking.restoreBasedFamily_sheets]
  exact fun C immersed => ⟨H,C,defect,read,immersed⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph
open WellNestedWordProblem.RelativeSurfaceMaps.Relative

variable {I E : Type} [Fintype I] {w : Multiword I E}
variable (M : Competitor w) (positive : ∀ i, 0 < (w i).length) (c : M.Components)

local notation "B" => CircuitMarking.basisTarget (M.graph.componentMarking positive c) (M.graph.componentTree c)

/-- The essential ambient map on precisely the same peripheral words
that are used in the spanning-tree formulation of the replacement. -/
noncomputable def componentTreeMap : Hom (fun i => FreeGroup.mk (w i)) (B) :=
  let conjugate := M.graph.component_basisTarget_conjugate positive c
  let F := Hom.signedLabels (B) (M.freeRim positive c) (MonoidHom.id _)
    Function.injective_id (fun _ => true) (fun j => (conjugate j).choose) (fun j => by
      simp only [MonoidHom.id_apply,signed,ite_true]
      change (B) j = (conjugate j).choose *
        (M.graph.componentBasis c).symm (M.graph.componentRim positive c j) * ((conjugate j).choose)⁻¹
      exact (conjugate j).choose_spec)
  (M.componentFreeMap positive c).comp F

theorem componentTreeMap_port (j : M.Marks positive c) :
    (M.componentTreeMap positive c).port j = (M.componentFreeMap positive c).port j := rfl

theorem componentTreeMap_degree (j : M.Marks positive c) :
    (M.componentTreeMap positive c).degree j = (M.componentFreeMap positive c).degree j := by
  change (M.componentFreeMap positive c).degree j * 1 = _
  exact Nat.mul_one _

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.component_basisTarget_conjugate
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.component_familyCover
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.componentTreeMap
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.componentTreeMap_degree
