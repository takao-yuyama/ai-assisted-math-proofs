import WNQuotientPeriodicBankWords
import ThreeTreeContext

namespace WellNestedWordProblem.Quotient.PeriodicBank
open Filter WellNestedWordProblem.Quotient.WordSegments WellNestedWordProblem.Quotient.PeriodicGaps WellNestedWordProblem.Quotient.PeriodicCancellation
open scoped Filter
open WellNestedMCFG (Word)
open WellNestedWordProblem.Exchange.Word (value value_append)
open WellNestedWordProblem.ThreeTree.Grammar (Context plug holes)
variable {T I F K:Type} [Group F] [Group K]

def context : List (Side T)→List Nat → Context T
  | [],_ => []
  | s::_,[] => (s.left++s.right).map Sum.inl
  | s::ss,j::js => (s.left++s.right).map Sum.inl++Sum.inr j::context ss js

private theorem plug_constants (w:Word T) (v:Nat→Word T) : plug (w.map Sum.inl) v=w := by
  induction w with | nil => rfl | cons t w ih => exact congrArg (t::·) ih

theorem context_value (e:T→F) (v:Nat→Word T) (sides:List (Side T)) (js:List Nat) :
    value e (plug (context sides js) v)=(coeffs e v sides js).prod := by
  induction sides generalizing js with
  | nil => rfl
  | cons s ss ih =>
    cases js with
    | nil => simp only [context,plug_constants,coeffs,value_append,List.prod_cons,List.prod_nil,mul_one]
    | cons j js =>
      change value e (plug (((s.left++s.right).map Sum.inl)++Sum.inr j::context ss js) v)=_
      rw [show plug (((s.left++s.right).map Sum.inl)++Sum.inr j::context ss js) v =
        plug ((s.left++s.right).map Sum.inl) v++(v j++plug (context ss js) v) from List.flatMap_append]
      simp only [plug_constants,coeffs,ih,value_append,List.prod_cons,mul_assoc]

theorem context_holes (sides:List (Side T)) (js:List Nat) (bound:js.length ≤ sides.length) :
    holes (context sides js)=js := by
  induction sides generalizing js with
  | nil => cases js <;> simp_all [context,holes]
  | cons s ss ih =>
    have empty (w:Word T) : holes (w.map Sum.inl)=[] := by
      induction w with | nil => rfl | cons t w h => exact h
    cases js with
    | nil => exact empty _
    | cons j js =>
      have len : js.length ≤ ss.length := by simpa using bound
      change List.filterMap _ (_++_)=_
      rw [List.filterMap_append]
      change holes ((s.left++s.right).map Sum.inl)++j::holes (context ss js)=_
      rw [empty,ih _ len]; rfl

/-- The same coefficients work for every donor of a cofinally occurring
type. The donor may be fixed after the cofinal receiver type is chosen. -/
theorem uniform_context [Fintype T] (ρ:F→*MulAut K) (e:T→F) (r:Word T)
    (period:QuotientGroup.mk' (WellNestedWordProblem.FixedAction.almost ρ) (value e r)=1)
    (view:Finset F→Segments T) (n:Finset F→Nat) (sel:Finset F→Prop) (js:List Nat)
    (good:(Nat→Word T)→Prop)
    (hit:∃ᶠi in atTop,sel i ∧ keys (view i)=js ∧ ∀w∈gaps (view i),w<:+:repeatWord r (n i))
    (accept:∀i,sel i→∀v,good v→value e (words (view i) v).flatten∈
      WellNestedWordProblem.Quotient.FourBlockTransfer.stabilizer ρ (WellNestedWordProblem.Quotient.DetectorLimit.detector ρ i)) :
    ∃c:Context T,holes c=js ∧ ∀v,good v→QuotientGroup.mk' (WellNestedWordProblem.FixedAction.almost ρ) (value e (plug c v))=1 := by
  classical
  let selected i := sel i ∧ keys (view i)=js
  obtain ⟨ss,_,often⟩ := common r (js.length+1) (fun i=>gaps (view i)) n selected (hit.mono (by
    rintro i ⟨ok,eq,parts⟩
    exact ⟨⟨ok,eq⟩,by rw [gaps_length,eq],parts⟩))
  obtain ⟨i,⟨_,order⟩,consistent⟩ := often.exists
  have len := consistent.length_eq.trans ((gaps_length (view i)).trans (by rw [order]))
  refine ⟨context ss js,context_holes ss js (by omega),?_⟩
  intro v hv
  let S i := WellNestedWordProblem.Quotient.FourBlockTransfer.stabilizer ρ (WellNestedWordProblem.Quotient.DetectorLimit.detector ρ i)
  let as := coeffs e v ss js
  have possible : ∃ᶠi in atTop,∃f:Nat→Nat,expand (value e r) f as∈S i := by
    apply often.mono
    rintro i ⟨⟨ok,eq⟩,matching⟩
    obtain ⟨f,h⟩ := expansion e r v matching js
    refine ⟨f,?_⟩
    change expand (value e r) f (coeffs e v ss js)∈_
    rw [h,←eq,splice_segments]
    exact accept i ok v hv
  let n' (i:Finset F) := if h:∃f:Nat→Nat,expand (value e r) f as∈S i then h.choose else fun _=>0
  rw [context_value]
  exact extract _ S (WellNestedWordProblem.Quotient.DetectorLimit.converges ρ) _ period as n' (possible.mono (fun i h=>by
    simpa only [n',dite_eq_left h] using h.choose_spec))

#print axioms uniform_context
end WellNestedWordProblem.Quotient.PeriodicBank
