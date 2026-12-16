import Mathlib.SetTheory.Cardinal.Free
import WNBassOneEndedFactor
import WNPlaneHyperbolicFiniteIndex
import WNGrammarHyperbolicity

namespace WellNestedWordProblem.Classification
open WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G H:Type} [Group G] [Group H]

theorem residual_of_embedding [Group.ResiduallyFinite G] (f:H→*G) (inj:Function.Injective f) :
    Group.ResiduallyFinite H := by
  apply Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mpr
  intro h ne
  obtain ⟨K,hk⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (f h) (fun eq=>ne (inj (eq.trans (map_one f).symm)))
  exact ⟨FiniteIndexNormalSubgroup.comap f K,hk⟩

/-- For residually finite groups the word problem alone constructs the
finite-index torsion-free group needed before the free product reduction.
The resulting one-ended witness has the actual induced word problem. -/
theorem residual_one_ended [Group.FG G] [Group.ResiduallyFinite G]
    (wp:HasWellNestedWordProblem G) (bad:¬∃S:Subgroup G,S.FiniteIndex ∧ IsFreeGroup S) :
    ∃(J:Type) (_:Group J) (f:J→*G),Function.Injective f ∧ Group.FG J ∧ Infinite J ∧
      HasWellNestedWordProblem J ∧ (∀x:J,IsOfFinOrder x→x=1) ∧ (¬∃S:Subgroup J,S.FiniteIndex ∧ IsFreeGroup S) ∧
      ∀{T:Type} {v:T→J},Marking v→OneEnded v := by
  obtain ⟨A,e,⟨mark⟩⟩ := fg_marking G
  let m := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mark
  have w := (hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mp wp
  obtain ⟨C,hyp⟩ := (geometric_conclusions m w).1
  obtain ⟨H,_,idx,no⟩ := HyperbolicTorsion.residually_finite m hyp
  let _ := idx
  let _ : Group.ResiduallyFinite H := residual_of_embedding H.subtype H.subtype_injective
  obtain ⟨J,grp,f,inj,fg,_,jw,tf,nvf,⟨embed,inject⟩,ends⟩ := BassSerre.one_ended_factor H no wp bad
  exact ⟨J,grp,f,inj,fg,Infinite.of_injective embed inject,jw,tf,nvf,ends⟩

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.residual_one_ended
