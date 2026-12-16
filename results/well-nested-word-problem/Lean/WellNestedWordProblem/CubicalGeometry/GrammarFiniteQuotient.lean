import WellNestedWordProblem.CubicalGeometry.CompositeCubicalQuotient

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

/-- A single original wall system works for every finite set to be protected.
All hypotheses beyond the word problem concern the class of local groups. -/
theorem finite_cells_of_discrete_families {P:GroupProperty} (cls:LocalFillingClass P)
    (init:∀(A:Type) [g:Group A] [Group.FG A],(∃F:Subgroup A,F.FiniteIndex ∧ IsFreeGroup F) → P A g)
    (m:MullerSchupp.CenterGeometry.Marking ev) (families:DiscretePointFamilies m):
    ∃(seeds:List (Set G)) (disc:Discrete seeds), Nonempty (LocalFamily seeds) ∧ ∀s:Finset G,FiniteCubicalQuotient disc s:=by
  obtain ⟨C,hyp,seeds,disc,L,good⟩:=families
  refine ⟨seeds,disc,⟨L⟩,fun s=>composite_cubical_quotient cls m C hyp disc L (fun i=>(good i).1) ?_ s⟩
  intro i
  obtain ⟨Q,convex⟩:=(good i).1
  let _ : Group.FG (pointGroup i.val):=(Group.fg_iff_subgroup_fg _).mpr (finite_generators m _ Q convex)
  exact init _ ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup _).mp (good i).2)

end WellNestedWordProblem.Geometry.Walls.CubicalCenter

namespace WellNestedWordProblem.Classification
open WellNestedWordProblem.Geometry.Walls.CubicalCenter WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem grammar_finite_cell_images {P:GroupProperty} (cls:LocalFillingClass P)
    (init:∀(A:Type) [g:Group A] [Group.FG A],(∃F:Subgroup A,F.FiniteIndex ∧ IsFreeGroup F) → P A g)
    (m:MullerSchupp.CenterGeometry.Marking ev) (wp:WellNestedMCFG.IsWellNestedMCFL {w|read ev w=1}):
    ∃(seeds:List (Set G)) (disc:Discrete seeds), Nonempty (LocalFamily seeds) ∧ ∀s:Finset G,FiniteCubicalQuotient disc s:=
  finite_cells_of_discrete_families cls init m (cube_discrete_point_families m wp)

#print axioms grammar_finite_cell_images
end WellNestedWordProblem.Classification
