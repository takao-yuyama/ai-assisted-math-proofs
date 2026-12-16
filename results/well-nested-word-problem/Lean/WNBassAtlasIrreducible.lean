import WNBassAtlasDegrees
namespace WellNestedWordProblem.BassSerre.CyclicVertex.CylinderAtlas
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.Geometry.RayBoundary
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] (A:CylinderAtlas G) {ev:T→G}
theorem port_nonunit (l:A.Old) (i:Ports A.d l.val):valueAtPort A.d l.val A.z i≠1:=by
  let c:=A.target l i
  let v:=valueAtPort A.d (far A.d l.val i) A.z (opposite A.d l.val i)
  have live:(A.base c:G)^A.weight l i≠1:=by
    rw [←WNPlane.natPow_project]
    exact A.infinite c _ (A.positive _ _)
  have non:(v:G)≠1:=by
    rcases A.power c (opposite A.d l.val i) with pow|pow
    · exact fun eq=>live ((congrArg Subtype.val pow).symm.trans eq)
    · exact fun eq=>live (inv_eq_one.mp ((congrArg Subtype.val pow).symm.trans eq))
  intro one
  have eq:(MulAut.conj (across A.d l.val i)) (v:G)=1:=(across_value A.d l.val A.z i).symm.trans (congrArg Subtype.val one)
  exact non ((MulAut.conj _).injective (eq.trans (map_one _).symm))
theorem pair_irreducible (m:MullerSchupp.CenterGeometry.Marking ev) (one:OneEnded ev) (l:A.Old):
    ¬HasFreeSplitting (multiword A.d l.val A.z (A.chosen l).basis):=
  nonsplit A.d l.val A.z (A.chosen l).basis A.no A.spans m one
#print axioms port_nonunit
#print axioms pair_irreducible
end WellNestedWordProblem.BassSerre.CyclicVertex.CylinderAtlas
