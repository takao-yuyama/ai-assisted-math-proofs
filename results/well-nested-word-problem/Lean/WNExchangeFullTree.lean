import WNExchangeTreeWord
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-! The concrete full expansion tree has distinct address labels and can
supply arbitrarily many complete rows for the grammar grid. -/
namespace WellNestedWordProblem.Exchange.FullTree
open WellNestedWordProblem.Exchange.Minority
variable {d : Nat} {I J : Type}

def map (f : I→J) : Tree d I → Tree d J
  | .leaf i => .leaf (f i)
  | .node k => .node (fun j => map f (k j))

theorem map_within (f : I→J) {p q : Tree d I} (v : Within p q) : Within (map f p) (map f q) := by
  induction v with
  | root => exact .root _
  | child j _ ih => exact .child j ih

def full (d : Nat) : (q : Nat) → Tree d (Fin q → Fin d)
  | 0 => .leaf Fin.elim0
  | n+1 => .node (fun j => map (Fin.cons j) (full d n))

theorem full_contains (d q : Nat) (a : Fin q→Fin d) : Within (.leaf a) (full d q) := by
  induction q with
  | zero => have e : a=Fin.elim0 := Subsingleton.elim _ _; rw [e]; exact .root _
  | succ n ih =>
    have next := map_within (d:=d) (I:=Fin n → Fin d) (J:=Fin (n+1)→Fin d) (fun z => Fin.cons (a 0) z) (ih (Fin.tail a))
    have eq : Fin.cons (a 0) (Fin.tail a)=a := by ext j; induction j using Fin.cases <;> rfl
    have result : Within (.leaf (Fin.cons (a 0) (Fin.tail a))) (full d (n+1)) := by
      apply Within.child (a 0)
      exact next
    simpa only [eq] using result

def leaves : Tree d I → List I
  | .leaf i => [i]
  | .node kids => (List.finRange d).flatMap (fun r => leaves (kids r))

theorem map_leaves (f : I→J) (t : Tree d I) : leaves (map f t) = (leaves t).map f := by
  induction t with
  | leaf => rfl
  | node t ih => simp [map,leaves,ih,List.map_flatMap]

theorem full_unique (d q : Nat) : (leaves (full d q)).Nodup := by
  induction q with
  | zero => simp [full,leaves]
  | succ n ih =>
    simp only [full,leaves,map_leaves]
    apply List.nodup_flatMap.mpr
    constructor
    · intro a _; exact ih.map (fun x y e => funext (fun i => by simpa using congrFun e i.succ))
    · apply (List.nodup_finRange _).imp
      intro a b ne z ha hb
      obtain ⟨u,_,eq⟩ := List.mem_map.mp ha
      obtain ⟨v,_,eq'⟩ := List.mem_map.mp hb
      exact ne (by simpa using congrFun (eq.trans eq'.symm) 0)

theorem full_grid (d M : Nat) (hd : 2≤d) : ∃ (s : Nat) (t : Tree d (Fin (s+1))),
    M<s+1 ∧ (∀ r, Within (.leaf r) t) ∧ (leaves t).Nodup := by
  classical
  let q := M+1
  have big : M < d^q := by
    apply lt_of_lt_of_le (Nat.lt_succ_self _)
    exact Nat.le_of_lt (Nat.lt_pow_self (n:=q) hd)
  obtain ⟨s,sz⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt big))
  let e : (Fin q → Fin d) ≃ Fin (s+1) := Fintype.equivFinOfCardEq (by simpa using sz)
  refine ⟨s,map e (full d q),by omega,?_,?_⟩
  · intro r; simpa [map] using map_within e (full_contains d q (e.symm r))
  · rw [map_leaves]; exact (full_unique d q).map e.injective

#print axioms full_grid
end WellNestedWordProblem.Exchange.FullTree
