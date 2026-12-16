import KanazawaSalvati.FiniteRank.Polygon
import KanazawaSalvati.FiniteRank.Polygonal

namespace WellNestedWordProblem.MCFG.FiniteRank.Polygon
open WellNestedWordProblem.MCFG.RankThree Set

/-- The three internal vertices suffice as knots for one full turn. -/
theorem square_affineOff : AffineOff (Icc (0:ℝ) 7) {7/4,7/2,21/4} square := by
  classical
  let knots : Finset ℝ := {7/4,7/2,21/4}
  intro x hx y hy _ hknots
  have split (z : ℝ) (hz : z ∈ knots) : y ≤ z ∨ z ≤ x := by
    by_contra! fail
    exact hknots z hz ⟨fail.2,fail.1⟩
  have within (k : ℤ) (hl : 7*(k:ℝ)/4 ≤ x) (hh : y ≤ 7*((k:ℝ)+1)/4) :
      ∃ m b : Plane, ∀ t ∈ Ioo x y, square t = t • m+b := by
    obtain ⟨m,b,h⟩ := square_side_affine k
    exact ⟨m,b,fun t ht => h t (hl.trans ht.1.le) (ht.2.le.trans hh)⟩
  rcases split (7/4) (by simp [knots]) with h₁ | h₁
  · apply within 0 <;> norm_num at * <;> linarith [hx.1]
  rcases split (7/2) (by simp [knots]) with h₂ | h₂
  · apply within 1 <;> norm_num at * <;> linarith
  rcases split (21/4) (by simp [knots]) with h₃ | h₃
  · apply within 2 <;> norm_num at * <;> linarith
  · apply within 3 <;> norm_num at * <;> linarith [hy.2]

theorem square_piecewiseAffine : PiecewiseAffineOn (Icc (0:ℝ) 7) square :=
  ⟨continuous_square.continuousOn,_,square_affineOff⟩

end WellNestedWordProblem.MCFG.FiniteRank.Polygon
