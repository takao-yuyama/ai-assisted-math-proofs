import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMetricSquares

/-! The Artin displacement of a unit step records both its colour
and its direction. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

variable {L : Type} (E : L → L → Prop)

theorem singleton_minimal (k : L) (sgn : Bool) : Minimal E [(k,sgn)] := by
  classical
  apply minimal_of_reduced E 1
  intro b
  by_cases eq : b = k
  · subst b
    simp only [trace]
    exact FreeGroup.IsReduced.singleton
  · simp only [trace,ite_eq_right eq]
    exact FreeGroup.IsReduced.nil

/-- Two equal signed Artin letters have the same generator and sign. -/
theorem letter_injective : Function.Injective (letter E) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ eq
  have val : eval E [(a,s)] = eval E [(b,t)] := by
    simpa only [cons_eval,nil_eval,mul_one] using eq
  rcases initial_diamond E a b s t [] [] (singleton_minimal E a s) (singleton_minimal E b t) val with
    same | ⟨_,_,w,sw,other⟩
  · exact same
  · have len := swaps_length E sw
    simp only [List.length_cons,List.length_nil] at len
    omega

end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords.letter_injective
