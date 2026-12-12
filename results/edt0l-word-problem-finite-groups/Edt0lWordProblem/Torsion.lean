import Edt0lWordProblem.MaskReduction
import Edt0lWordProblem.MaskApproximation
import Edt0lWordProblem.BalancedObstruction
import Edt0lWordProblem.NowhereDense

namespace Edt0lWordProblem

open Set MeasureTheory
open scoped ENNReal symmDiff

/-- A balanced language cannot be covered by sweeps with bounded numbers of intervals,
bounded steps and bounded colour discrepancy. -/
theorem not_masked : ¬ Masked := by
  intro h
  obtain ⟨K, hK, hn, hsub, hhalf⟩ := exists_closed_nowhereDense_volume_half
  have hfin : volume K ≠ ∞ := measure_ne_top_of_subset hsub (by simp)
  obtain ⟨r, a, ha, hc, hd⟩ := h.exists_admissible_endpoints (monotone_cumulativeVolume hfin)
    (lipschitzWith_cumulativeVolume hK.measurableSet hfin) (cumulativeVolume_zero hsub)
    ((cumulativeVolume_one hsub).trans hhalf)
  apply not_balanced_flow hK hn hsub r (fun t => IntervalState.region (a t))
    (fun t ht => IntervalState.of_region (ha t ht))
  · intro s hs t ht
    rw [← IntervalState.separation_eq_symmDiff (ha s hs) (ha t ht)]
    exact hd s hs t ht
  · intro t ht
    rw [← IntervalState.content_eq_inter_volume hK.measurableSet
      (fun x y hxy => by simpa [inter_comm] using cumulativeVolume_sub hK.measurableSet hfin hxy)
      (ha t ht)]
    exact hc t ht

/-- Every element of a group with EDT0L word problem has finite order. -/
theorem HasEDT0LWordProblem.isMulTorsion {G : Type u} [Group G]
    (h : HasEDT0LWordProblem G) : IsMulTorsion G := by
  rcases finite_or_infinite G with hfin | hinf
  · exact isMulTorsion_of_finite
  · intro g
    by_contra hg
    exact not_masked (h.masked hg)

end Edt0lWordProblem
