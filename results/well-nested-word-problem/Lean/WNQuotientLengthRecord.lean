import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Encode all literal-slot lengths together. Each quotient by the
average-length scale is recorded in unary and its remainder in one
symbol. This bounds the record count exponentially in the number of
rows, with a polynomial base in the row length. -/
namespace WellNestedWordProblem.Quotient.LengthRecord

def digits (w : Nat) (pos : 0<w) : List Nat→List (Option (Fin w))
  | [] => []
  | x::xs => List.replicate (x/w) none ++ some ⟨x%w,Nat.mod_lt _ pos⟩::digits w pos xs

def decode (w : Nat) (q : Nat) : List (Option (Fin w))→List Nat
  | [] => []
  | none::ds => decode w (q+1) ds
  | some r::ds => (w*q+r.val)::decode w 0 ds

theorem unary (w n q : Nat) (ds : List (Option (Fin w))) :
    decode w q (List.replicate n none++ds)=decode w (q+n) ds := by
  induction n generalizing q with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.cons_append,decode,ih]; congr 1; omega

theorem decoded (w : Nat) (pos : 0<w) (xs : List Nat) : decode w 0 (digits w pos xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [digits,unary,decode,Nat.div_add_mod,ih]

private theorem budget (w : Nat) (pos : 0<w) (xs : List Nat) :
    (digits w pos xs).length=xs.length+(xs.map (fun x => x/w)).sum ∧
    w*(xs.map (fun x => x/w)).sum≤xs.sum := by
  induction xs with
  | nil => simp [digits]
  | cons x xs ih =>
    have piece := Nat.div_mul_le_self x w
    simp only [digits,List.length_append,List.length_replicate,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,ih.1]
    rw [Nat.mul_comm w (x/w)]
    exact ⟨by omega,by omega⟩

def Code (n c w : Nat) := Fin ((c+1)*n)→Option (Option (Fin w))
instance instFintypeCode (n c w : Nat) : Fintype (Code n c w) := by unfold Code; infer_instance

def encode (n c w : Nat) (wpos : 0<w) (xs : List Nat) : Code n c w :=
  fun i => (digits w wpos xs)[i.val]?

theorem inject {n c w : Nat} (pos : 0<w) {xs ys : List Nat} (xc : xs.length≤c*n) (yc : ys.length≤c*n)
    (xw : xs.sum≤w*n) (yw : ys.sum≤w*n) (eq : encode n c w pos xs=encode n c w pos ys) : xs=ys := by
  have bound (s : List Nat) (small : s.length≤c*n) (total : s.sum≤w*n) : (digits w pos s).length≤(c+1)*n := by
    have h := budget w pos s
    have totalQuot := Nat.le_of_mul_le_mul_left (h.2.trans total) pos
    rw [h.1,Nat.add_mul,Nat.one_mul]; omega
  have dx := bound xs xc xw
  have dy := bound ys yc yw
  have same : digits w pos xs=digits w pos ys := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i<(c+1)*n
    · exact congrFun eq ⟨i,hi⟩
    · have xnone : (digits w pos xs).length ≤ i := by omega
      have ynone : (digits w pos ys).length ≤ i := by omega
      rw [List.getElem?_eq_none xnone,List.getElem?_eq_none ynone]
  simpa [decoded] using congrArg (decode w 0) same

theorem cardinal (n c w : Nat) : Fintype.card (Code n c w)=((w+2)^(c+1))^n := by
  simp [Code,pow_mul,Nat.add_assoc]

#print axioms inject
#print axioms cardinal
end WellNestedWordProblem.Quotient.LengthRecord
