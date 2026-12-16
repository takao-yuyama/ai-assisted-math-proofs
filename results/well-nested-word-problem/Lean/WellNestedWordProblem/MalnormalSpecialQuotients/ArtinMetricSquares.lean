import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMetricMedians

/-! A nondegenerate square in the Artin word metric consists of
exactly two commuting signed generator directions. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

variable {L : Type} (E : L → L → Prop)

theorem metric_square_letters {a b c d : Artin E}
    (ab : Step E a b) (bd : Step E b d) (ac : Step E a c) (cd : Step E c d)
    (endpoints : a ≠ d) (middle : b ≠ c) :
    ∃ u v : L × Bool, link E u.1 v.1 ∧ b = a*letter E u ∧ c = a*letter E v ∧
      d = b*letter E v ∧ d = c*letter E u := by
  have at_b : dist E b a = 1 := ((wordMetric E).symm b a).trans (step_one E ab)
  have at_d : dist E d a = 2 := by
    rcases neighbor_levels E a b d bd with up | down
    · change dist E b a + 1 = dist E d a at up
      omega
    · change dist E d a + 1 = dist E b a at down
      have zero : dist E d a = 0 := by omega
      exact (endpoints (inv_mul_eq_one.mp (size_separates E _ zero)).symm).elim
  have len : dist E a d = 2 := ((wordMetric E).symm a d).trans at_d
  obtain ⟨⟨i,s⟩,ar⟩ := ab
  obtain ⟨⟨j,t⟩,as⟩ := ac
  obtain ⟨u,br⟩ := bd
  obtain ⟨v,cr⟩ := cd
  have first : eval E [(i,s),u] = a⁻¹*d := by
    rw [br,ar,cons_eval,cons_eval,nil_eval,mul_one,mul_assoc,inv_mul_cancel_left]
  have second : eval E [(j,t),v] = a⁻¹*d := by
    rw [cr,as,cons_eval,cons_eval,nil_eval,mul_one,mul_assoc,inv_mul_cancel_left]
  have shortest₁ : Minimal E [(i,s),u] := optimal_of_length E _ (by rw [first]; exact len.symm)
  have shortest₂ : Minimal E [(j,t),v] := optimal_of_length E _ (by rw [second]; exact len.symm)
  rcases initial_diamond E i j s t [u] [v] shortest₁ shortest₂ (first.trans second.symm) with same |
    ⟨_,comm,w,left,right⟩
  · exact (middle (ar.trans ((congrArg (fun z => a*letter E z) same).trans as.symm))).elim
  have empty : w = [] := by
    apply List.length_eq_zero_iff.mp
    have l := swaps_length E left
    simp only [List.length_cons,List.length_nil] at l
    omega
  subst w
  have swapped₁ := (swaps_eval E left).symm.trans first
  have swapped₂ := (swaps_eval E right).symm.trans second
  refine ⟨(i,s),(j,t),comm,ar,as,?_,?_⟩
  · rw [ar]
    calc
      d = a*eval E [(i,s),(j,t)] := by rw [swapped₁,mul_inv_cancel_left]
      _ = a*letter E (i,s)*letter E (j,t) := by
        simp only [cons_eval,nil_eval,mul_one,mul_assoc]
  · rw [as]
    calc
      d = a*eval E [(j,t),(i,s)] := by rw [swapped₂,mul_inv_cancel_left]
      _ = a*letter E (j,t)*letter E (i,s) := by
        simp only [cons_eval,nil_eval,mul_one,mul_assoc]

end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords.metric_square_letters
