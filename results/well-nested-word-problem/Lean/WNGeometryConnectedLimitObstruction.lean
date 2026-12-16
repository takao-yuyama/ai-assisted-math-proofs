import WNGeometryIntrinsicLimitCriterion
import WNBoundaryFreeConverse
import WNGeometryFiberLimitSets

/-! A connected nondegenerate limiting fibre cannot have a finitely
generated virtually free stabilizer. The ambient limiting set is
identified with the intrinsic boundary before applying the criterion. -/
namespace WellNestedWordProblem.Classification
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary WNPlane Set
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem connected_limit_obstructs_free (m:Marking ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (H:Subgroup G) (fg:H.FG) (connected:IsPreconnected (boundaryLimitOfSet m (H:Set G)))
    (large:(boundaryLimitOfSet m (H:Set G)).Nontrivial):¬∃K:Subgroup H,K.FiniteIndex ∧ IsFreeGroup K:=by
  intro free
  let _ : Group.FG H:=(Group.fg_iff_subgroup_fg _).mpr fg
  obtain ⟨U,v,⟨small⟩⟩:=fg_marking H
  let n:=TreeAdjoiningLanguages.MonoidWordMarking.symmetrize small
  obtain ⟨e⟩:=subgroup_limit_homeomorph m H n wp
  let sub:=subgroup_word_problem (val:=MullerSchupp.FreeWordProblem.letter v) (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) n.letters n.all
    H.subtype H.subtype_injective (map_one H.subtype) (map_mul H.subtype) wp
  let _ := (free_iff_boundary n sub).mp free
  let _ : TotallyDisconnectedSpace (boundaryLimitOfSet m (H:Set G)):=
    e.symm.isEmbedding.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have td:IsTotallyDisconnected (boundaryLimitOfSet m (H:Set G)):=totallyDisconnectedSpace_subtype_iff.mp inferInstance
  exact (td _ Subset.rfl connected).not_nontrivial large

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.connected_limit_obstructs_free
