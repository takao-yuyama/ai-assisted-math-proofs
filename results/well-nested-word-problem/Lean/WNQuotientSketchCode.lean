import WNQuotientSketchBounds

/-! A bounded alphabet and a linear-length, uniquely readable code for
every compressed routing tree. The estimate charges every genuine branch
against its two or more positive descendants. -/
namespace WellNestedWordProblem.Quotient.SketchCode
open WellNestedWordProblem.Quotient.SketchBounds WellNestedWordProblem.Quotient.Sketch WellNestedWordProblem.Quotient.Routing
open WellNestedWordProblem.ThreeTree.Grammar (listsUpTo listsUpTo_full)

inductive Token where
  | empty (rank : Nat)
  | port (layout : Shape)
  | branch (layout : Shape)
  | close
deriving DecidableEq

mutual
def emit : Plan→List Token
  | .blank n => [.empty n]
  | .tip s => [.port s]
  | .fork s cs => .branch s::emitAll cs++[.close]
def emitAll : List Plan→List Token
  | [] => []
  | c::cs => emit c++emitAll cs
end

def readOne : Token→List (List Plan)→List (List Plan)
  | .empty n,l::rest => (.blank n::l)::rest
  | .port s,l::rest => (.tip s::l)::rest
  | .branch s,kids::l::rest => (.fork s kids::l)::rest
  | .close,rest => []::rest
  | _,_ => []

theorem recover (z : Plan) (l : List Plan) (rest : List (List Plan)) :
    (emit z).foldr readOne (l::rest)=(z::l)::rest := by
  induction z using Plan.rec (motive_2:=fun cs => ∀ l : List Plan,∀rest,
      (emitAll cs).foldr readOne (l::rest)=(cs++l)::rest) generalizing l rest with
  | blank _ => rfl
  | tip _ => rfl
  | fork s cs ih => simp [emit,List.foldr_append,readOne,ih]
  | nil => rfl
  | cons c cs ih ihs => simp [emitAll,List.foldr_append,ih,ihs]

theorem injective : Function.Injective emit := by
  intro a b eq
  have same := congrArg (fun xs => xs.foldr readOne [[]]) eq
  simpa only [recover,List.cons.injEq,and_true] using same

def alphabet (k B : Nat) : List Token :=
  let vs := (List.range B).flatMap (fun i => (List.range k).map (fun j => (i,j)))
  let routes := listsUpTo (listsUpTo vs (B*k)) k
  .close::(List.range (k+1)).map .empty ++ routes.map .port ++ routes.map .branch

theorem label_cells {s : Shape} (bound : Bound k B s) :
    s∈listsUpTo (listsUpTo ((List.range B).flatMap (fun i => (List.range k).map (fun j => (i,j)))) (B*k)) k := by
  apply listsUpTo_full _ _ _ bound.out
  intro vs mem
  have sub := List.sublist_flatten_of_mem mem
  apply listsUpTo_full _ _ _ (sub.length_le.trans bound.size)
  intro v hv
  have coord := bound.coords v (sub.subset hv)
  exact List.mem_flatMap.mpr ⟨v.1,List.mem_range.mpr coord.1,List.mem_map.mpr ⟨v.2,List.mem_range.mpr coord.2,rfl⟩⟩

theorem finite_tokens {z : Plan} (valid : Checked k B z) : ∀t∈emit z,t∈alphabet k B := by
  induction valid with
  | blank n bound => intro t ht; obtain rfl := List.mem_singleton.mp ht; simp [alphabet,show n<k+1 by omega]
  | tip s bound => intro t ht; obtain rfl := List.mem_singleton.mp ht; simp [alphabet,label_cells bound]
  | fork s cs bound _ _ _ ih =>
    have children (ps : List Plan) (ok : ∀c∈ps,∀t∈emit c,t∈alphabet k B) : ∀t∈emitAll ps,t∈alphabet k B := by
      induction ps with
      | nil => simp [emitAll]
      | cons p ps ih =>
        intro t mem
        rcases List.mem_append.mp mem with a|a
        · exact ok p (by simp) t a
        · exact ih (fun q h => ok q (by simp [h])) t a
    intro t mem
    rcases List.mem_cons.mp mem with rfl|rest
    · simp [alphabet,label_cells bound]
    · rcases List.mem_append.mp rest with inside|last
      · exact children cs ih t inside
      · obtain rfl := List.mem_singleton.mp last; simp [alphabet]

theorem size {z : Plan} (valid : Checked k B z) :
    (emit z).length+(if live z then B+3 else 0)≤(B+3)*span z+1 := by
  induction valid with
  | blank => simp [emit,live,span]
  | tip => simp [emit,live,span]; omega
  | fork s cs v cap branching lower ih =>
    have combined (ps : List Plan) (ok : ∀z∈ps,
        (emit z).length+(if live z then B+3 else 0)≤(B+3)*span z+1) :
        (emitAll ps).length+(B+3)*(ps.filter live).length≤(B+3)*spans ps+ps.length := by
      induction ps with
      | nil => simp [emitAll,spans]
      | cons p ps ih =>
        have h := ok p (by simp)
        have t := ih (fun q h => ok q (by simp [h]))
        cases liveP : live p <;>
          simp only [emitAll,spans,List.length_append,List.filter_cons,liveP,
            Bool.false_eq_true,List.length_cons,Nat.mul_succ,Nat.mul_add,↓reduceIte] at h ⊢ <;> omega
    have all := combined cs ih
    have t := Nat.mul_le_mul_left (B+3) branching
    simp only [emit,live,span,List.length_cons,List.length_append,List.length_nil,ite_true]
    omega

#print axioms injective
#print axioms finite_tokens
#print axioms size
end WellNestedWordProblem.Quotient.SketchCode
