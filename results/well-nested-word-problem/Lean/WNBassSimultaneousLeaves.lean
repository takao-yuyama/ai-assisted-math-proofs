import WNBassFoldedLeaf
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.Geometry.RayBoundary
attribute [local instance] WNPlane.projectInstance
variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G} (d:Domain a) (o:Orbit a)
variable (z:∀q,Rim (a:=a) (representative d q))
variable (span:∀q (w:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=w)

include span in
/-- The edge generator system can be fixed for the whole action before
the extremal realization at any individual vertex is chosen. -/
theorem shared_marking (m:MullerSchupp.CenterGeometry.Marking ev) (end_:OneEnded ev) (no:NoInversion a) (fin:FiniteEdgeOrbits a)
    (cyclic:CyclicEdges a) (live:LiveRims a) (free:IsFreeGroup (Fix a (d.point o))) (large:¬IsMulCommutative (Fix a (d.point o))) :
    ∃(X:Type) (_:Fintype X) (_:DecidableEq X) (_:Nontrivial X) (u:Fix a (d.point o)≃*FreeGroup X) (W:FoldedLeaf d o u),
      W.generator=z:=by
  classical
  let _:=free
  let H:=Fix a (d.point o)
  let X:=IsFreeGroup.Generators H
  let basis:H≃*FreeGroup X:=IsFreeGroup.toFreeGroup H
  let _ : Nontrivial X:=many_basis basis large
  let _ : Finite X:=finite_basis d o basis no fin cyclic m end_
  let _ : Fintype X:=Fintype.ofFinite X
  let _ : Finite (EdgeClass a):=finite_edge_classes fin
  let _ : Fintype (Ports d o):=Fintype.ofFinite _
  obtain ⟨v,rep,⟨M⟩⟩:=folded_maximum _ (nonsplit d o z basis no span m end_)
  obtain ⟨mark⟩:=marked d o z basis rep
  exact ⟨X,inferInstance,inferInstance,inferInstance,basis,⟨z,span,v,rep,M,rows_positive d o z basis rep live span,mark⟩,rfl⟩

#print axioms shared_marking
end WellNestedWordProblem.BassSerre.CyclicVertex
