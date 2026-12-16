import KanazawaSalvati.FiniteRank.PolygonResult
import KanazawaSalvati.FiniteRank.ObservationCheck

/-! Extract a rational finite comparison system from the geometric obstruction.
Even relaxing the length and balance requirements by a positive rational
tolerance leaves the system infeasible. -/
namespace WellNestedWordProblem.MCFG.FiniteRank.Polygon
open WellNestedWordProblem.MCFG.RankThree Set WellNestedWordProblem.MCFG.FiniteRank.ObservationEncoding

theorem Obstruction.rational_certificate {r : ℕ} (C : Obstruction r) :
    let D := dyadicTimes C.positive.le C.level
    ∃ (clock : D → ℚ) (X Y : RationalExpr Unit) (ε : ℚ),
      (∀ t : D, (clock t:ℝ) = t.val.val) ∧ EqOn C.curve (curveOf X Y) (Icc 0 7) ∧
      0 < ε ∧ ¬ ∃ y : (D × Fin r × Bool) → ℚ, RationalExpr.Satisfied (rows r clock X Y ε) y := by
  classical
  let D := dyadicTimes C.positive.le C.level
  choose clock times using fun t : D => C.observation_times_rational t.prop
  obtain ⟨X,Y,coords⟩ := C.rational.exists_coordinate_expr
  have coord : EqOn C.curve (curveOf X Y) (Icc 0 7) := fun _ ht => coords _ ht
  obtain ⟨d,hd,exclude⟩ := observation_gap C.continuous C.infeasible
  obtain ⟨ε,hε,small⟩ := exists_rat_btwn hd
  refine ⟨clock,X,Y,ε,times,coord,by exact_mod_cast hε,fun model => ?_⟩
  obtain ⟨y,hy⟩ := model
  have ok : RationalExpr.Satisfied (rows r clock X Y ε) (fun i => (y i:ℝ)) := by
    simpa only [RationalExpr.Satisfied,RationalExpr.eval_cast,Rat.cast_le] using hy
  obtain ⟨P,hP⟩ := (real_rows_iff clock times X Y ε).1 ⟨_,ok⟩
  obtain ⟨mass,balanced,nest⟩ := (observes_congr coord _ P).2 hP
  exact exclude P ⟨fun t => (mass t).trans small.le, fun t => (balanced t).trans small.le,nest⟩

/-- The curve formulas, sorted clock table, and tolerance are finite rational
inputs to the executable check. Its negative answer certifies this obstruction. -/
theorem Obstruction.checked_certificate {r : ℕ} (C : Obstruction r) :
    let D := dyadicTimes C.positive.le C.level
    ∃ (clock : Fin D.card → ℚ) (X Y : RationalExpr Unit) (ε : ℚ),
      (∀ i, (clock i:ℝ) = (D.orderIsoOfFin rfl i).val.val) ∧
      EqOn C.curve (curveOf X Y) (Icc 0 7) ∧ 0 < ε ∧ check r clock X Y ε = false := by
  classical
  let D := dyadicTimes C.positive.le C.level
  let order := D.orderIsoOfFin rfl
  obtain ⟨clock,X,Y,ε,times,coord,hε,exclude⟩ := C.rational_certificate
  refine ⟨clock ∘ order,X,Y,ε,fun i => times (order i),coord,hε,?_⟩
  apply Bool.eq_false_iff.mpr
  exact fun h => exclude ((check_orderIso_iff order.symm r clock X Y ε).1 h)

end WellNestedWordProblem.MCFG.FiniteRank.Polygon
