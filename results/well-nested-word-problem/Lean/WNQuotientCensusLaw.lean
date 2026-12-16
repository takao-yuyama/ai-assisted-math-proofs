import WNQuotientRowCensus

/-! Measurements on a single receiving tester suffice for every donor
in its record class. All row and region bounds refer to actual words. -/
namespace WellNestedWordProblem.Quotient.RowCensus
open WellNestedMCFG WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.RepeatedRows
variable {U S N:Type} (Γ:Grammar (Tag U S) N)

def CensusLaw : Prop := ∀{I:Type} {n l p M D k B:Nat} {word:I→List (U×Bool)} {gate:List S}
    {z:Fin n→I},0<n → (∀i,(word i).length=l) → (∀i,WellNestedWordProblem.MCFG.value flag (word i)=p) →
    (∀A,Γ.arity A≤k) → D<p → ∀snap:Snapshot Γ word gate z M D k B,Nonempty (Census snap.cut z word l p M D (3*k))

end WellNestedWordProblem.Quotient.RowCensus
