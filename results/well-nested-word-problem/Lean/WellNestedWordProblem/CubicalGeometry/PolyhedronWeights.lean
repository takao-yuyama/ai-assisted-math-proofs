import WellNestedWordProblem.CubicalGeometry.ColorGluing
import WellNestedWordProblem.CubicalGeometry.DescendingColors

namespace WellNestedWordProblem.CubicalGeometry.Gluing
open Classical Set MeasureTheory
open scoped BigOperators
variable {P Ω:Type} [Fintype P] [MeasurableSpace Ω]

/-- A finite family of finite-valued observations admits positive
integer sheet numbers with common total degree, respecting every
equality of probabilities between events of any two observations. -/
theorem finite_label_weights (μ:Measure Ω) [IsProbabilityMeasure μ]
    (A:P→Type) [∀i,Fintype (A i)] (obs:∀i,Ω→A i)
    (meas:∀i t,MeasurableSet ((obs i) ⁻¹' {t})) :
    ∃d:ℕ,0<d ∧ ∃a:∀i,A i→ℕ,(∀i,∑t,a i t=d) ∧
      (∀i t,0<a i t ↔ μ ((obs i) ⁻¹' {t})≠0) ∧
      ∀i j (s:Finset (A i)) (t:Finset (A j)),
        μ ((obs i) ⁻¹' (s:Set (A i)))=μ ((obs j) ⁻¹' (t:Set (A j))) →
        (∑u∈s,a i u)=(∑u∈t,a j u) := by
  classical
  let U:=Option ((i:P) × A i)
  let E:U→Set Ω
    | none=>Set.univ
    | some ⟨i,t⟩=>(obs i) ⁻¹' {t}
  let lift_ (i:P):A i↪U:=⟨fun v=>some ⟨i,v⟩,fun _ _ h=>sigma_mk_injective (Option.some.inj h)⟩
  obtain ⟨a,live,balances⟩:=integer_balances (fun u:U=>μ.real (E u)) (fun _=>measureReal_nonneg)
  have mass (i:P) (s:Finset (A i)) :
      (∑u∈s.map (lift_ i),μ.real (E u))=μ.real ((obs i) ⁻¹' (s:Set (A i))) := by
    rw [Finset.sum_map]
    exact sum_measureReal_preimage_singleton (μ:=μ) s (fun u _=>meas i u)
  refine ⟨a none,(live none).mpr (by simp [E]),fun i t=>a (lift_ i t),?_,?_,?_⟩
  · intro i
    have eq:=(balances (Finset.univ.map (lift_ i)) {none} (by rw [mass]; simp [E]))
    simpa using eq
  · intro i t
    apply (live _).trans
    change 0 < (μ ((obs i) ⁻¹' {t})).toReal ↔ _
    simp [ENNReal.toReal_pos_iff,pos_iff_ne_zero]
  · intro i j s t eq
    have equal:=balances (s.map (lift_ i)) (t.map (lift_ j)) (by rw [mass,mass]; exact congrArg ENNReal.toReal eq)
    simpa using equal

end WellNestedWordProblem.CubicalGeometry.Gluing
#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.finite_label_weights
