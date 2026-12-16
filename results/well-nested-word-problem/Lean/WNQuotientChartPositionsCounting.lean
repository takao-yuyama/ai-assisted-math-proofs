import WNQuotientChartPositionsRowBits

namespace WellNestedWordProblem.Quotient.ChartPositions
open Finset
variable {J:Type} [Fintype J]

theorem part_sum (cells:J→Finset ℕ) (apart:∀i j,i≠j→Disjoint (cells i) (cells j)) :
    (∑i,(cells i).card)=(Finset.univ.biUnion cells).card := by
  classical
  apply (Finset.card_biUnion _).symm
  intro a _ b _ ne; exact apart a b ne

theorem all_false (o:ℕ) (w:List Bool) (none:spots o w=∅) : ∀v∈w,v=false := by
  induction w generalizing o with
  | nil => simp
  | cons b w ih =>
    cases b with
    | false =>
      intro v mem
      rcases List.mem_cons.mp mem with rfl|tail
      · rfl
      · exact ih (o+1) none _ tail
    | true => simp [spots] at none

#print axioms part_sum
end WellNestedWordProblem.Quotient.ChartPositions
