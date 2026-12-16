import WNPolynomialGrowth
import WNPlaneCommensurator

/-! Two applications of polynomial growth to the torsion reduction. -/
namespace WNPlane
open PolynomialGrowth WellNestedMCFG
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] projectInstance

theorem finite_of_polynomial_torsion {X : Type} [Group X] [Group.FG X]
    (poly : HasPolynomialGrowth X) (tor : IsMulTorsion X) : Finite X := by
  obtain ⟨H,nilp,idx⟩ := (PolynomialGrowth.hasPolynomialGrowth_iff_isVirtuallyNilpotent X).mp poly
  apply H.finite_iff_finite_and_finiteIndex.mpr
  refine ⟨?_,idx⟩
  rcases center_axis_or_finite H with finite|⟨z,axis,_⟩
  · exact finite
  · exact False.elim ((injective_zpow_iff_not_isOfFinOrder.mp axis) (tor.subgroup H z))

/-- This equivalence identifies exactly the missing growth estimate for
finitely generated torsion groups; it does not assume amenability. -/
theorem torsion_finite_iff_polynomial : TorsionFiniteWP ↔
    ∀ (X T : Type) [Group X] (v : T→X) (_m : Marking v),
      IsWellNestedMCFL {w | read v w=1} → IsMulTorsion X → HasPolynomialGrowth X := by
  constructor
  · intro fin X T _ v m wp tor
    let _ : Finite X := fin X T v m wp tor
    exact OMA.finite_case.1
  · intro pol X T _ v m wp tor
    let _ : Group.FG X := fg_of_marking m
    exact finite_of_polynomial_torsion (pol X T v m wp tor) tor

#print axioms finite_of_polynomial_torsion
#print axioms torsion_finite_iff_polynomial
end WNPlane
