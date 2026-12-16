import WellNestedWordProblem.RelativeSurfaceMaps.CompletedRigidImprovement
import WellNestedWordProblem.RelativeSurfaceMaps.CompletedSurfaceGluing
import WellNestedWordProblem.RelativeSurfaceMaps.NormalizedPortSurfaces
import WellNestedWordProblem.RelativeSurfaceMaps.TerminalMarkedPairs

/-! A cyclic splitting of an irreducible marked free pair leads to
an essential uniform quadratic family or to a strict improvement. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.Refinement WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
open WellNestedWordProblem.RelativeSurfaceMaps.Relative
attribute [local instance] WNPlane.projectInstance

variable {E I : Type} [Fintype E] [DecidableEq E] [Fintype I]

set_option maxHeartbeats 1600000 in
theorem family_or_improvement_from_cyclic_tree
    (mark : I → FreeGroup E) (live : ∀ i, mark i ≠ 1)
    (nonabelian : ¬ IsMulCommutative (FreeGroup E))
    (unsplit : ¬ HasFreeSplitting (fun i => (mark i).toWord))
    (D : CyclicDecomposition E 0) (start : Carries D mark) :
    Nonempty (QuadraticFamily mark) ∨
      ∃ S : FreePairFamily mark, (S.sheets : ℤ) * ((Nat.card E : ℤ) - 1) < S.defect := by
  classical
  let G := FreeGroup E
  have tf (g : G) : IsOfFinOrder g → g = 1 := (isOfFinOrder_iff_eq_one g).mp
  have cyclic (x : G) (non : x ≠ 1) : IsCyclic (Atlas.Cyclic x) := free_centralizer x non
  obtain ⟨T,c,sites,terminal⟩ := exists_terminal_stars mark live nonabelian unsplit D start
  have fixed (i : I) : ∃ v, T.act.act (mark i) v = v := ⟨(sites i).val,(sites i).property⟩
  obtain ⟨R,side,distinct⟩ := T.atlas.extended_atlas mark fixed live cyclic tf T.distinct
  obtain ⟨ports⟩ := completed_port_system fixed R side sites live cyclic tf terminal
  by_cases bad : ∃ o : R.Old, ¬ PantsRows (ports.chart o).word
  · exact Or.inr (improvement_of_completed_ports fixed live R side ports c.leafless bad)
  · refine Or.inl (T.atlas.completed_geometric_family mark fixed live cyclic tf R side (MulEquiv.refl G)
      c.leafless (fun o => ?_))
    apply (ports.chart o).pants_model
    by_contra neg
    exact bad ⟨o,neg⟩

theorem family_or_improvement_from_explicit_splitting (w : Multiword I E)
    (live : ∀ i, eval (w i) ≠ 1) (nonabelian : ¬ IsMulCommutative (FreeGroup E))
    (unsplit : ¬ HasFreeSplitting w) (split : RelativeAmalgam w ∨ RelativeHNN w) :
    Nonempty (QuadraticFamily (fun i => eval (w i))) ∨
      ∃ S : FreePairFamily (fun i => eval (w i)), (S.sheets : ℤ) * ((Nat.card E : ℤ) - 1) < S.defect := by
  obtain ⟨D,leafless,no,mark⟩ := initial_of_explicit_splitting w split
  refine family_or_improvement_from_cyclic_tree (fun i => eval (w i)) live nonabelian ?_ D ⟨leafless,no,mark⟩
  intro h
  apply unsplit
  apply HasFreeSplitting.of_conjugate_equiv (MulEquiv.refl _) _ h
  intro i
  exact ⟨1,by simp only [MulEquiv.refl_apply,one_mul,inv_one,mul_one,← mk_eval,FreeGroup.mk_toWord]⟩

end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.family_or_improvement_from_explicit_splitting
