import WellNestedWordProblem.RelativeSurfaceMaps.ReducedContractions
import WellNestedWordProblem.RelativeSurfaceMaps.RestrictedWhiteheadLinks
import WellNestedWordProblem.RelativeSurfaceMaps.ComponentTreeRims
import WellNestedWordProblem.RelativeSurfaceMaps.ReducedCircuitMarks

/-! Local valence supplies two occurrences of a surviving generator.
In a cyclic component this excludes a single primitive peripheral. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open Function WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open scoped BigOperators

variable {I E J : Type} {w : Multiword I E} (G : PeripheralGraph w)

private def passage (f : Flag G.Visit) : G.Visit :=
  if f.2 then f.1 else G.next.symm f.1

private theorem passage_edge (f : Flag G.Visit) :
    (G.dart (G.passage f)).1 = (G.flagDart f).1 := by
  rcases f with ⟨s,b⟩
  cases b <;> rfl

private theorem flag_eq_of_passage {f g : Flag G.Visit} (dart : G.flagDart f = G.flagDart g)
    (visit : G.passage f = G.passage g) : f = g := by
  rcases f with ⟨x,b⟩
  rcases g with ⟨y,c⟩
  cases b <;> cases c
  · exact congrArg (fun z => (z,false)) (G.next.symm.injective visit)
  · change G.next.symm x = y at visit
    change flip (G.dart (G.next.symm x)) = G.dart y at dart
    rw [visit] at dart
    exact ((Bool.not_eq_self _).mp (congrArg Prod.snd dart)).elim
  · change x = G.next.symm y at visit
    change G.dart x = flip (G.dart (G.next.symm y)) at dart
    rw [← visit] at dart
    exact ((Bool.not_eq_self _).mp (congrArg Prod.snd dart.symm)).elim
  · exact congrArg (fun z => (z,true)) visit

/-- Two flags at one oriented dart correspond to two distinct
physical passages through the edge. -/
theorem two_passages_of_link_degree [Fintype I] (read : G.EdgesRead)
    (uncut : ∀ v, (G.localPiece v).Uncut) (e : G.E') :
    ∃ x y : G.Visit, x ≠ y ∧ (G.dart x).1 = e ∧ (G.dart y).1 = e := by
  obtain ⟨s,hit⟩ := read e
  obtain ⟨f,fd,_⟩ := G.flag_over s (e,true) hit
  let u := G.vertex f.1
  let d : G.Darts u := ⟨(e,true),f,rfl,fd⟩
  let L := G.localPiece u
  obtain ⟨a,b,different,atA,atB⟩ := (uncut u).degree d
  let visitFlag (q : Active L.used) : Flag G.Visit :=
    (G.visitOf u q.val.1 q.property,q.val.2)
  have injective : Injective visitFlag := by
    intro p q eq
    apply Subtype.ext
    have at_ := congrArg (fun r : Flag G.Visit => G.phase r.1) eq
    exact Prod.ext ((G.visit_phase u p.val.1 p.property).symm.trans
      (at_.trans (G.visit_phase u q.val.1 q.property))) (congrArg (fun z : Flag G.Visit => z.2) eq)
  have aDart : G.flagDart (visitFlag a) = d.val := congrArg Subtype.val atA
  have bDart : G.flagDart (visitFlag b) = d.val := congrArg Subtype.val atB
  refine ⟨G.passage (visitFlag a),G.passage (visitFlag b),?_,?_,?_⟩
  · exact fun equal => different (injective (G.flag_eq_of_passage (aDart.trans bDart.symm) equal))
  · exact (G.passage_edge _).trans (congrArg Prod.fst aDart)
  · exact (G.passage_edge _).trans (congrArg Prod.fst bDart)

namespace CircuitMarking

variable {G} (mark : CircuitMarking G J) (t : Choice G.src G.dst)

open scoped Classical in
private theorem contract_count_ofFn {n : ℕ} (read : Fin n → Lit G.E') :
    (contract t (List.ofFn read)).length =
      ∑ k, if inTree t (read k).1 then (0:ℕ) else 1 := by
  classical
  induction n with
  | zero => simp [contract]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    change (save t (read 0) ++ contract t (List.ofFn (read ∘ Fin.succ))).length =
      (if inTree t (read 0).1 then 0 else 1) + ∑ k : Fin n, if inTree t (read k.succ).1 then 0 else 1
    rw [List.length_append,ih]
    by_cases h : inTree t (read 0).1 <;> simp [save,h]

/-- The total length of the contracted circuit words is the number of
actual peripheral visits using edges outside the spanning tree. -/
theorem total_contracted_length [Fintype J] :
    (∑ j, (contract t (mark.word j)).length) =
      Nat.card {s : G.Visit // ¬ inTree t (G.dart s).1} := by
  classical
  let Slot := (j : J) × Fin (mark.length j)
  let p (q : Slot) := ¬ inTree t (G.dart (mark.slots q)).1
  have each (j : J) :
      (contract t (mark.word j)).length = ∑ k : Fin (mark.length j), if p ⟨j,k⟩ then 1 else 0 := by
    rw [show (mark.word j) = List.ofFn (fun k : Fin (mark.length j) =>
      G.dart (G.next^[k.val] (mark.start j))) from rfl, contract_count_ofFn]
    apply Finset.sum_congr rfl
    intro k _
    simp only [p,mark.slot_eq,ite_not]
  have collect : (∑ j, ∑ k : Fin (mark.length j), if p ⟨j,k⟩ then 1 else 0) =
      ∑ q : Slot, if p q then 1 else 0 :=
    (Fintype.sum_sigma (f := fun q : Slot => if p q then 1 else 0)).symm
  rw [show (∑ j, (contract t (mark.word j)).length) = _ from
    Finset.sum_congr rfl (fun j _ => each j), collect]
  rw [Finset.sum_boole, ← Fintype.card_subtype p, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv mark.slots (fun _ => Iff.rfl))

theorem total_basis_norm [Fintype J] [DecidableEq (NonTree t)] (noBack : G.NoBacktracking) :
    (∑ j, FreeGroup.norm (mark.basisTarget t j)) =
      Nat.card {s : G.Visit // ¬ inTree t (G.dart s).1} := by
  have each (j : J) : FreeGroup.norm (mark.basisTarget t j) = (contract t (mark.word j)).length := by
    rw [basisTarget,← mk_eval]
    exact norm_of_reduced (G.trace_contract_reduced t (mark.trace j) ((mark.word_cyclicallyReduced noBack j).isReduced))
  exact (Finset.sum_congr rfl (fun j _ => each j)).trans (mark.total_contracted_length t)

theorem two_le_total_basis_norm [Fintype I] [Fintype J] [DecidableEq (NonTree t)]
    (noBack : G.NoBacktracking) (read : G.EdgesRead) (uncut : ∀ u, (G.localPiece u).Uncut)
    (edge : NonTree t) : 2 ≤ ∑ j, FreeGroup.norm (mark.basisTarget t j) := by
  obtain ⟨a,b,distinct,readA,readB⟩ := G.two_passages_of_link_degree read uncut edge.val
  let P := {s : G.Visit // ¬ inTree t (G.dart s).1}
  let _ : Nontrivial P := ⟨⟨⟨a,readA.symm ▸ edge.property⟩,⟨b,readB.symm ▸ edge.property⟩,
    fun eq => distinct (congrArg Subtype.val eq)⟩⟩
  rw [mark.total_basis_norm t noBack]
  exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance

end CircuitMarking
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open scoped BigOperators

variable {I E : Type} [Fintype I] {w : Multiword I E} (M : Competitor w)
variable (positive : ∀ i, 0 < (w i).length) (c : M.Components)

/-- Every component is reached by at least one actual peripheral. -/
theorem component_marks_nonempty : Nonempty (M.Marks positive c) := by
  let G := M.graph
  let S : Set G.V := {v | component G.src G.dst v = c}
  obtain ⟨s,_⟩ := G.restrict_vertices_visited S (G.componentClosed c) M.visited (G.componentRoot c)
  obtain ⟨q,_⟩ := (G.componentMarking positive c).slots.surjective s
  exact ⟨q.1⟩

theorem component_basisRim_ne_one (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i))
    (j : M.Marks positive c) :
    (M.graph.componentMarking positive c).basisTarget (M.graph.componentTree c) j ≠ 1 := by
  let G := M.graph
  let H := G.connectedPart c
  let mark := G.componentMarking positive c
  have nonempty : mark.word j ≠ [] := by
    intro zero
    have spelling := (G.componentMarking_word positive c j).symm
    rw [show (G.componentMarking positive c).word j = [] from zero] at spelling
    exact G.firstPhaseMarking_nonempty positive j.val spelling
  exact mark.basisTarget_nontrivial (G.componentTree c) j
    (mark.word_cyclicallyReduced (H.noBacktracking_of_reduced reduced) j) nonempty

include positive in
/-- The component basis always has a generator. -/
theorem componentAlphabet_nonempty (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i)) :
    Nonempty (M.ComponentAlphabet c) := by
  by_contra h
  let _ : IsEmpty (M.ComponentAlphabet c) := not_nonempty_iff.mp h
  obtain ⟨j⟩ := M.component_marks_nonempty positive c
  exact M.component_basisRim_ne_one positive c reduced j (Subsingleton.elim _ _)

/-- In particular, a rank-one component has total absolute
peripheral exponent at least two in its one-generator basis. -/
theorem component_two_le_total_basis_norm [DecidableEq (M.ComponentAlphabet c)]
    [Fintype (M.Marks positive c)] (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i)) :
    2 ≤ ∑ j, FreeGroup.norm ((M.graph.componentMarking positive c).basisTarget (M.graph.componentTree c) j) := by
  let G := M.graph
  let H := G.connectedPart c
  let S : Set G.V := {v | component G.src G.dst v = c}
  obtain ⟨generator⟩ := M.componentAlphabet_nonempty positive c reduced
  have uncut (u : H.V) : (H.localPiece u).Uncut :=
    (G.restrictLinkEquiv S (G.componentClosed c) u).symm.uncut (M.links u.val).1
  exact (G.componentMarking positive c).two_le_total_basis_norm (G.componentTree c)
    (H.noBacktracking_of_reduced reduced) (G.restrict_edgesRead S (G.componentClosed c) M.edgesRead)
    uncut generator

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.two_passages_of_link_degree
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.two_le_total_basis_norm
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.component_two_le_total_basis_norm
