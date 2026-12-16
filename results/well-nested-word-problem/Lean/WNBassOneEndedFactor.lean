import WNBassEnds
import WNResidualFreeObstruction

namespace WellNestedWordProblem.BassSerre
open WellNestedWordProblem.ResidualFreeFactors WellNestedWordProblem.Classification
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G]

theorem one_ended_of_indecomposable {T:Type} {ev:T→G} (m:Marking ev)
    (nt:∀g:G,IsOfFinOrder g→ g=1) (indecomp:Indecomposable G)
    (bad:¬∃L:Subgroup G,L.FiniteIndex ∧ IsFreeGroup L) : WellNestedWordProblem.Geometry.RayBoundary.OneEnded ev := by
  cases one_ended_or_cyclic m nt indecomp with
  | inl ends => exact ends
  | inr has =>
    let e := Classical.choice has
    let _ : IsFreeGroup G := IsFreeGroup.ofMulEquiv ((FreeGroup.mulEquivIntOfUnique (α:=Unit)).trans e)
    exact (bad ⟨⊤,inferInstance,IsFreeGroup.ofMulEquiv (Subgroup.topEquiv).symm⟩).elim

/-- A putative counterexample with a torsion-free residually finite
subgroup of finite index contains a one-ended, non-virtually-free,
finitely generated group with the actual well-nested word problem. -/
theorem one_ended_factor (H:Subgroup G) [H.FiniteIndex] [Group.FG H] [Group.ResiduallyFinite H]
    (nt:∀x∈H,IsOfFinOrder x→ x=1) (wp:HasWellNestedWordProblem G)
    (bad:¬∃L:Subgroup G,L.FiniteIndex ∧ IsFreeGroup L) :
    ∃(J:Type) (_:Group J) (ι:J→*G),Function.Injective ι ∧ Group.FG J ∧ Indecomposable J ∧ HasWellNestedWordProblem J ∧
      (∀x:J,IsOfFinOrder x→ x=1) ∧ (¬∃P:Subgroup J,P.FiniteIndex ∧ IsFreeGroup P) ∧
      (∃p:FreeGroup Bool→*J,Function.Injective p) ∧
      ∀{T:Type} {ev:T→J},Marking ev → WellNestedWordProblem.Geometry.RayBoundary.OneEnded ev := by
  classical
  have notSmall : Nontrivial H := by
    by_contra! small
    let _ : Subsingleton H := small
    let _ : Finite H := Finite.of_subsingleton
    exact bad ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mp (WNPlane.finite_index_extension H WNPlane.finite_free))
  let _ := notSmall
  obtain ⟨J,group,ι,inject,fg,ind,lang,tf,nvf,free⟩ := indecomposable_counterexample H nt wp bad
  exact ⟨J,group,ι,inject,fg,ind,lang,tf,nvf,free,fun m=>one_ended_of_indecomposable m tf ind nvf⟩

#print axioms one_ended_factor
end WellNestedWordProblem.BassSerre
