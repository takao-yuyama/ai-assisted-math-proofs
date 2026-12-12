import Edt0lWordProblem.CayleyGrowth
import Edt0lWordProblem.Finite
import Edt0lWordProblem.Gromov
import Edt0lWordProblem.Torsion
import Edt0lWordProblem.VirtuallyNilpotent

namespace Edt0lWordProblem

/-- A finitely generated group is finite if and only if its word problem is
EDT0L over some finite monoid generating alphabet. -/
theorem finite_iff_hasEDT0LWordProblem (G : Type u) [Group G] [Group.FG G] :
    Finite G ↔ HasEDT0LWordProblem G := by
  constructor
  · intro h
    exact hasEDT0LWordProblem_of_finite
  · intro h
    rcases finite_or_infinite G with hfin | hinf
    · exact hfin
    · have hg := h.hasPolynomialExchange.hasPolynomialGrowth
      exact finite_of_isVirtuallyNilpotent_of_isMulTorsion G
        ((hasPolynomialGrowth_iff_isVirtuallyNilpotent G).mp hg) h.isMulTorsion

end Edt0lWordProblem
