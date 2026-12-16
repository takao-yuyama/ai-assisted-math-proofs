import WNGeometryRationalCutSeparation
import Mathlib.Topology.Connected.LocallyConnected

/-! Point separation in the rational quotient implies local
connectedness even if the source continuum is not locally connected. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Filter Topology
variable {X:Type} [TopologicalSpace X] [ConnectedSpace X] [CompactSpace X]

theorem locally_connected_of_singleton_separation
    (split:∀x y:X,x≠y → ∃(p:X)(A:SingletonCut p),x∈A.rightᶜ ∧ y∈A.leftᶜ):LocallyConnectedSpace X:=by
  classical
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U neigh
  obtain ⟨O,sub,op,xo⟩:=mem_nhds_iff.mp neigh
  let J:={y:X // y∉O}
  choose p A left right using (fun y:J=>split x y (fun same=>y.2 (same ▸ xo)))
  let V:=fun j:J=>(A j).leftᶜ
  have cover:Oᶜ⊆⋃j,V j:=fun y yo=>mem_iUnion.mpr ⟨⟨y,yo⟩,right _⟩
  obtain ⟨t,all⟩:=op.isClosed_compl.isCompact.elim_finite_subcover V (fun j=>(A j).leftClosed.isOpen_compl) cover
  let S (s:Finset J):Set X:=⋂j∈s,(A j).left
  have cl (s:Finset J):IsClosed (S s):=isClosed_iInter (fun j=>isClosed_iInter (fun _=>(A j).leftClosed))
  have co (s:Finset J):IsPreconnected (S s):=by
    induction s using Finset.induction_on with
    | empty => simpa [S] using (isPreconnected_univ:IsPreconnected (univ:Set X))
    | insert j s _ ih =>
      have e:S (insert j s)=S s∩(A j).left:=by simp [S,inter_comm]
      rw [e];exact SingletonCut.inter_preconnected _ _ (cl s) ih
  have xS:S t∈𝓝 x:=by
    apply (biInter_finset_mem t).mpr
    intro j _
    exact mem_of_superset ((A j).rightClosed.isOpen_compl.mem_nhds (left j))
      (fun u h=>(show u∈(A j).left∪(A j).right from (A j).cover ▸ mem_univ _).resolve_right h)
  refine ⟨S t,xS,co t,fun y m=>sub ?_⟩
  by_contra yo
  obtain ⟨j,hj,out⟩:=mem_iUnion₂.mp (all yo)
  exact out (mem_iInter₂.mp m j hj)

theorem rational_quotient_locally_connected [T2Space X]:LocallyConnectedSpace (RationalQuot X):=by
  apply locally_connected_of_singleton_separation
  intro x y ne
  obtain ⟨p,A,hx,hy⟩:=rational_separates ne
  exact ⟨rationalProjection p,A,hx,hy⟩

#print axioms rational_quotient_locally_connected
end WellNestedWordProblem.Geometry.RayBoundary
