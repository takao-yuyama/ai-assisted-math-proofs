import WellNestedWordProblem.CubicalGeometry.RationalGluing
import InvariantGraphColoring.InvariantMeasure
import Mathlib.MeasureTheory.Measure.Real

namespace WellNestedWordProblem.CubicalGeometry.Gluing
open Classical Finset Set MeasureTheory
open scoped BigOperators

private theorem restricted_sum {R I:Type} [Ring R] [Fintype I] [DecidableEq I]
    (s:Finset I) (w:I→R) :
    (∑i,(if i∈s then (1:R) else 0)*w i)=∑i∈s,w i := by
  simp only [ite_mul,one_mul,zero_mul,←Finset.sum_filter]
  simp

theorem integer_balances {I:Type} [Fintype I] (w:I→ℝ) (nonneg:∀i,0≤w i) :
    ∃a:I→ℕ,(∀i,0<a i ↔ 0<w i) ∧
    ∀s t:Finset I,(∑i∈s,w i)=(∑i∈t,w i) → (∑i∈s,a i)=(∑i∈t,a i) := by
  classical
  obtain ⟨a,support,linear⟩:=integer_weights w nonneg
  refine ⟨a,support,?_⟩
  intro s t eq
  let row (i:I):ℚ:=(if i∈s then 1 else 0)-(if i∈t then 1 else 0)
  have balance:=linear row (by
    simp only [row,Rat.cast_sub,apply_ite (fun q:ℚ=>(q:ℝ)),Rat.cast_one,Rat.cast_zero,sub_mul,
      Finset.sum_sub_distrib,restricted_sum,eq,sub_self])
  simp only [row,sub_mul,Finset.sum_sub_distrib,restricted_sum,sub_eq_zero] at balance
  exact_mod_cast balance

/-- When the incident coloured chambers on either side partition the
same face event after a measure-preserving change of representatives,
one can assign integer multiplicities with equal totals on every
face and with exactly the support of the original law. -/
theorem measured_gluing {Ω I F:Type} [MeasurableSpace Ω] [Fintype I] (μ:Measure Ω) [IsFiniteMeasure μ]
    (chamber:I→Set Ω) (meas:∀i,MeasurableSet (chamber i)) (left right:F→Finset I)
    (apart_left:∀f,Set.PairwiseDisjoint (left f:Set I) chamber)
    (apart_right:∀f,Set.PairwiseDisjoint (right f:Set I) chamber)
    (change:F→Ω→Ω) (move:∀f,MeasurePreserving (change f) μ μ)
    (face:∀f,(change f) ⁻¹' (⋃i∈right f,chamber i)=⋃i∈left f,chamber i) :
    ∃a:I→ℕ,(∀i,0<a i ↔ μ (chamber i)≠0) ∧ ∀f,(∑i∈left f,a i)=(∑i∈right f,a i) := by
  classical
  obtain ⟨a,support,balance⟩:=integer_balances (fun i=>μ.real (chamber i)) (fun _=>measureReal_nonneg)
  refine ⟨a,fun i=>(support i).trans ?_,fun f=>balance _ _ ?_⟩
  · exact ENNReal.toReal_pos_iff.trans (by simp [measure_ne_top,pos_iff_ne_zero])
  · have measurable_:MeasurableSet (⋃i∈right f,chamber i):=Finset.measurableSet_biUnion _ (fun i _=>meas i)
    have same:=congrArg ENNReal.toReal ((move f).measure_preimage measurable_.nullMeasurableSet)
    rw [face] at same
    change μ.real (⋃i∈left f,chamber i)=μ.real (⋃i∈right f,chamber i) at same
    rw [measureReal_biUnion_finset (μ:=μ) (apart_left f) (fun i _=>meas i),
      measureReal_biUnion_finset (μ:=μ) (apart_right f) (fun i _=>meas i)] at same
    exact same

end WellNestedWordProblem.CubicalGeometry.Gluing
#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.measured_gluing
