import WNGeometrySubgroupBoundary
import WNGeometryCircleSubgroups
import WNBoundaryFreeCriterion

/-! The subgroup boundary theorem removes all torsion assumptions in
the criterion using a disconnected limit set, and in the circle corollary. -/
namespace WellNestedWordProblem.Classification
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary WNPlane Set
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem subgroup_limit_homeomorph (m:Marking ev) (H:Subgroup G) {U:Type} {gen:U→H} (n:Marking gen)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}):
    Nonempty (Boundary (wordDistance n) (1:H)≃ₜ(boundaryLimitOfSet m (H:Set G))):=by
  obtain ⟨e⟩:=subgroup_boundary_homeomorph m n H.subtype H.subtype_injective wp
  have eq:orbitLimit m H.subtype=boundaryLimitOfSet m (H:Set G):=by
    ext z;constructor
    · rintro ⟨B,near⟩
      refine ⟨B,?_⟩;intro i;obtain ⟨x,h⟩:=near i;exact ⟨x,x.property,h⟩
    · rintro ⟨B,near⟩
      refine ⟨B,?_⟩;intro i;obtain ⟨x,hx,h⟩:=near i;exact ⟨⟨x,hx⟩,h⟩
  exact ⟨e.trans (Homeomorph.setCongr eq)⟩

theorem free_of_ambient_limit (m:Marking ev) (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (H:Subgroup G) (fg:H.FG) (disconnected:IsTotallyDisconnected (boundaryLimitOfSet m (H:Set G))):
    ∃K:Subgroup H,K.FiniteIndex ∧ IsFreeGroup K:=by
  let _ : Group.FG H:=(Group.fg_iff_subgroup_fg _).mpr fg
  obtain ⟨U,v,⟨small⟩⟩:=fg_marking H
  let n:=TreeAdjoiningLanguages.MonoidWordMarking.symmetrize small
  obtain ⟨e⟩:=subgroup_limit_homeomorph m H n wp
  let _ : TotallyDisconnectedSpace (boundaryLimitOfSet m (H:Set G)):=totallyDisconnectedSpace_subtype_iff.mpr disconnected
  let _ : TotallyDisconnectedSpace (Boundary (wordDistance n) (1:H)):=
    e.isEmbedding.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have sub:=subgroup_word_problem (val:=MullerSchupp.FreeWordProblem.letter v) (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) n.letters n.all
    H.subtype H.subtype_injective (map_one H.subtype) (map_mul H.subtype) wp
  exact free_of_boundary n sub

theorem circle_all_infinite_index_subgroups (m:Marking ev) (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (circle:Boundary (wordDistance m) (1:G)≃ₜCircle) (H:Subgroup G) (fg:H.FG) (idx:¬H.FiniteIndex):
    ∃K:Subgroup H,K.FiniteIndex ∧ IsFreeGroup K:=by
  obtain ⟨Q,qv⟩:=locally_quasiconvex m wp _ fg
  obtain ⟨C,hyp⟩:=(geometric_conclusions m wp).1
  exact free_of_ambient_limit m wp H fg (circle_limit_td m (Group.ext rfl) C hyp circle H idx Q qv)

#print axioms free_of_ambient_limit
#print axioms circle_all_infinite_index_subgroups
end WellNestedWordProblem.Classification
