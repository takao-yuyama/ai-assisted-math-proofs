import WNQuotientWordSegments
import WNQuotientDetectorLimit
import WNExchangeWord

/-! A finite exterior gap type supplies fixed coefficients. Substitution
in the marked positions changes only the letters between those
coefficients. The numbers of copies in the exterior are unrestricted. -/
namespace WellNestedWordProblem.Quotient.PeriodicBank
open WellNestedMCFG (Word)
open WellNestedWordProblem.Quotient.WordSegments WellNestedWordProblem.Quotient.PeriodicGaps WellNestedWordProblem.Quotient.PeriodicCancellation
open WellNestedWordProblem.Exchange.Word (value value_append)
variable {T G:Type} [Group G]

def splice (v:Nat→Word T) : List (Word T)→List Nat→Word T
  | [],_ => []
  | g::_,[] => g
  | g::gs,j::js => g++v j++splice v gs js

theorem splice_segments (s:Segments T) (v:Nat→Word T) :
    splice v (gaps s) (keys s)=(words s v).flatten := by
  rcases s with ⟨front,rest⟩
  induction rest generalizing front with
  | nil => simp [gaps,keys,words,splice]
  | cons x xs ih =>
    rcases x with ⟨j,w⟩
    simpa only [gaps,keys,words,List.map_cons,List.flatMap_cons,List.cons_append,List.nil_append,
      List.flatten_cons,splice,List.append_assoc] using congrArg (fun z=>front++v j++z) (ih w)

theorem repeat_value (e:T→G) (r:Word T) (m:Nat) : value e (repeatWord r m)=(value e r)^m := by
  induction m with
  | zero => simp [repeatWord,value]
  | succ n ih => rw [repeat_succ,value_append,ih,pow_succ']

def coeffs (e:T→G) (v:Nat→Word T) : List (Side T)→List Nat→List G
  | [],_ => []
  | s::_,[] => [value e s.left,value e s.right]
  | s::ss,j::js => value e s.left::value e s.right::value e (v j)::coeffs e v ss js

def prepend (m:Nat) (n:Nat→Nat) : Nat→Nat
  | 0 => m
  | j+1 => n j

theorem expansion (e:T→G) (r:Word T) (v:Nat→Word T) {sides:List (Side T)} {ws:List (Word T)}
    (fitsAll:List.Forall₂ (fun s w => ∃m,fits r s m w) sides ws) (js:List Nat) :
    ∃n:Nat→Nat, expand (value e r) n (coeffs e v sides js)=value e (splice v ws js) := by
  induction fitsAll generalizing js with
  | nil => exact ⟨fun _=>0,rfl⟩
  | cons head _ ih =>
    obtain ⟨m,eq⟩ := head
    unfold fits at eq
    subst_vars
    cases js with
    | nil =>
      refine ⟨prepend m (fun _=>0),?_⟩
      simp [coeffs,expand,splice,prepend,value_append,repeat_value,mul_assoc]
    | cons j js =>
      obtain ⟨n,rec⟩ := ih js
      refine ⟨prepend m (prepend 0 (prepend 0 n)),?_⟩
      simp only [coeffs,expand,splice,prepend,value_append,repeat_value,pow_zero,mul_one,rec,mul_assoc]

#print axioms expansion
end WellNestedWordProblem.Quotient.PeriodicBank
