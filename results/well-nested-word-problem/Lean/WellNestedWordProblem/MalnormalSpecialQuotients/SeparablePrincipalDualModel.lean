import WellNestedWordProblem.CubicalGeometry.CrossingContactCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalDualWallStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteEdgeTorsionCover

/-! The final special model follows from quasiconvex subgroup
separability and compatible torsion-free vertex kernels.
The same conclusion applies when the common edge group is infinite. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.CubicalGeometry.Depth
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T → G}
variable {seeds : List (Set G)} {X : SimpleGraph V}
local instance instMulActionOrientedWalls_wNMSQTSeparablePrincipalDualModel : MulAction G (OrientedWalls seeds) := orientedWallAction seeds

theorem special_model_of_quasiconvex_separability_and_compatible_covers
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (disc : Discrete seeds) (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds,Finite (MulAction.stabilizer G x))
    (sep : QuasiconvexSubgroupSeparability m)
    (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (single : ∀ x y,X.Adj x y → Cross G a b x y)
    (K : ∀ i : Orbit G V,FiniteIndexNormalSubgroup (MulAction.stabilizer G i.out))
    (torsion : ∀ i g,g∈(K i).toSubgroup → IsOfFinOrder g → g=1)
    (compatible : ∀ g : edgeGroup G a b,
      vertexCocycle G g.val a∈(K (vertexClass G a)).toSubgroup  ↔
      vertexCocycle G g.val b∈(K (vertexClass G b)).toSubgroup) :
    VirtualFiniteSpecialModel G := by
  obtain ⟨N,free,_⟩ := torsionfree_cover_of_compatible_vertex_kernels tree moves safe edge single K torsion compatible
  have qc := principal_wall_stabilizers_quasiconvex disc m C hyp family stabs
  apply virtual_special_of_separable_wall_contacts disc family stabs ⟨N,free⟩
  intro x y
  obtain ⟨P,hP⟩ := qc x
  obtain ⟨Q,hQ⟩ := qc y
  exact double_product_separable m C hyp sep _ _ hP hQ

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.special_model_of_quasiconvex_separability_and_compatible_covers
