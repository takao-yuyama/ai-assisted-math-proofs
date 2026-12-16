import WellNestedWordProblem.RelativeSurfaceMaps.CompletedPortSystem
import WellNestedWordProblem.RelativeSurfaceMaps.MarkedTreeFlags
import WellNestedWordProblem.RelativeSurfaceMaps.AllEdgeGenerators
import WellNestedWordProblem.RelativeSurfaceMaps.RigidNormalCover

/-! Apply the rigid replacement theorem to the completed port charts.
The original peripheral indexing and degrees are preserved. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.Refinement WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.RelativeSurfaceMaps.Relative WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies WellNestedWordProblem.RelativeSurfaceMaps.PeripheralFlags
attribute [local instance] WNPlane.projectInstance

variable {E I : Type} [Fintype E] [Fintype I]
variable {D : CyclicDecomposition E 0} {mark : I → FreeGroup E}
variable (fixed : ∀ i, ∃ v, D.act.act (mark i) v = v)
variable (live : ∀ i, mark i ≠ 1)

local notation "G" => FreeGroup E
local notation "U" => D.atlas.ExtendedVertex mark
local notation "B" => D.atlas.extendedAction mark fixed
local notation "A" => D.atlas

variable (R : Atlas (D.atlas.extendedAction mark fixed)) (sideR : R.side = D.atlas.extendedSide mark fixed)
variable (P : CompletedPortSystem fixed R)

include live sideR in
set_option maxHeartbeats 2000000 in
/-- One nongeometric old vertex in the completed decomposition gives
a strictly better admissible free-pair family. -/
theorem improvement_of_completed_ports (leafless : ∀ v, ¬ Pruning.Terminal D.tree v)
    (nongeometric : ∃ o : R.Old, ¬ PantsRows (P.chart o).word) :
    ∃ S : FreePairFamily mark, (S.sheets : ℤ) * ((Nat.card E : ℤ) - 1) < S.defect := by
  classical
  have tf (x : G) : IsOfFinOrder x → x = 1 := (isOfFinOrder_iff_eq_one x).mp
  have cyclic (x : G) (hx : x ≠ 1) : IsCyclic (Atlas.Cyclic x) := free_centralizer x hx
  obtain ⟨x,y,ne,_,_⟩ := Pruning.branch D.tree.root (leafless D.tree.root)
  let _ : Nontrivial U := ⟨.inl x,.inl y,fun h => ne (Sum.inl.inj h)⟩
  let _ := R.finite_orbits
  let _ := WellNestedWordProblem.BassSerre.finite_edge_classes R.edges
  let _ := Fintype.ofFinite (Orbit B)
  let portFinite (o : Orbit B) : Fintype (Ports R.domain o) := Fintype.ofFinite _
  let _ : ∀ o : Orbit B, Fintype (Ports R.domain o) := portFinite
  let red (o : Orbit B) := R.side o = false
  let old (o : {q : Orbit B // ¬ red q}) : R.Old := ⟨o.val,Bool.eq_true_of_not_eq_false o.property⟩
  let rigid (q : Orbit B) := ∃ h : R.side q = true, ¬ PantsRows (P.chart ⟨q,h⟩).word
  have rigidOld (q : Orbit B) (h : rigid q) : ¬ red q := by
    obtain ⟨old,_⟩ := h
    change R.side q ≠ false
    rw [old]
    decide
  have someRigid : Nonempty (RigidVertex rigid) := by
    obtain ⟨o,bad⟩ := nongeometric
    exact ⟨⟨o.val,⟨o.property,bad⟩⟩⟩
  obtain ⟨z,agrees,spans,infinite⟩ := R.all_edge_generators tf
  let X (o : {q : Orbit B // ¬ red q}) := P.X (old o)
  let _ (o : {q : Orbit B // ¬ red q}) : Fintype (X o) := P.finite (old o)
  let _ (o : {q : Orbit B // ¬ red q}) : DecidableEq (X o) := P.compare (old o)
  let _ (o : {q : Orbit B // ¬ red q}) : Nontrivial (X o) := P.nontrivial (old o)
  let word (o : {q : Orbit B // ¬ red q}) : Multiword (Ports R.domain o.val) (X o) := (P.chart (old o)).word
  have generators : (fun q => z (representative R.domain q)) = R.gen := funext agrees
  have chart (o : {q : Orbit B // ¬ red q}) : Marked R.domain o.val (fun q => z (representative R.domain q)) (word o) := by
    rw [generators]
    exact (P.chart (old o)).chart
  have minimum (o : {q : Orbit B // ¬ red q}) : @Minimal (X o) (Ports R.domain o.val) (portFinite o.val) (word o) := by
    have eq : R.portFinite (old o) = portFinite o.val := Subsingleton.elim _ _
    exact eq ▸ (P.chart (old o)).minimal
  let site := (A).markedSite mark fixed live cyclic tf
  have move (g : G) (p : Flag mark) : site (g • p) = (B).act g (site p) :=
    (A).markedSite_move mark fixed live cyclic tf g p
  have bipartite (e : Edge ((A).extendedTree mark fixed)) : ¬ red (orbitOf B e.src) ∨ ¬ red (orbitOf B e.dst) := by
    have switch := (A).extended_bipartite mark fixed _ _ e.edge
    rw [← sideR] at switch
    by_cases h : R.side (orbitOf B e.src) = false
    · refine Or.inr ?_
      change R.side (orbitOf B e.dst) ≠ false
      rw [switch,h]
      decide
    · exact Or.inl h
  have redCyclic (v : U) (h : red (orbitOf B v)) : IsCyclic (Fix B v) := by
    have actual : (A).extendedSide mark fixed (orbitOf B v) = false := by
      rw [← sideR]
      exact h
    obtain ⟨f⟩ := (A).extended_center_group mark fixed live cyclic tf v actual
    exact isCyclic_of_surjective f.toMonoidHom f.surjective
  have oldNoncyclic (v : U) (h : ¬ red (orbitOf B v)) : ¬ IsCyclic (Fix B v) := by
    apply (A).extended_noncyclic mark fixed D.nonabelian v
    rw [← sideR]
    exact h
  have many (v : U) (h : red (orbitOf B v)) :
    Nontrivial (WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut.VertexStar ((A).extendedTree mark fixed)
      (VertexPeripherals site) v) := by
    apply (A).extended_cyclic_flags mark fixed live cyclic tf leafless v
    rw [← sideR]
    exact h
  have placed (p : Flag mark) : red (orbitOf B (site p)) := by
    change R.side (orbitOf B (site p)) = false
    rw [sideR]
    exact (A).markedSite_side mark fixed live cyclic tf p
  have notPants (o : {q : Orbit B // ¬ red q}) (h : rigid o.val) : ¬ PantsRows (word o) := by
    obtain ⟨yes,no⟩ := h
    exact no
  exact rigid_competitor_of_marked_cyclic_decomposition R.domain red rigid R.no R.edges z spans infinite
    word chart minimum (fun o => (P.chart (old o)).positive) (fun o => (P.chart (old o)).nonsplit)
    site move mark (base mark) (orbit_names mark) (base_stabilizer mark) (fun i h => live i (tf _ h))
    (MulEquiv.refl G) bipartite rigidOld someRigid redCyclic oldNoncyclic many placed
    (fun o _ => (P.chart (old o)).no_amalgam) (fun o _ => (P.chart (old o)).no_hnn) notPants

end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.improvement_of_completed_ports
