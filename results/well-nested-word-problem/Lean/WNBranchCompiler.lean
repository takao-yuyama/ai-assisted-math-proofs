import WNSubstitutionMonoid
import WNOrderedBranch

/-! Evaluation of the normalized rows used on a branch. A natural-numbered
hole is retained at its actual position whenever it lies below the fan-out
bound. Padding a missing hole by the identity gives the group semantics. -/
namespace WellNestedWordProblem.PathCoefficients
open WellNestedWordProblem.OrderedBranch
variable {T G I : Type} [Group G]

def Raw.value (x : I→G) : Raw G I→G
  | .last c => c
  | .cons c i r => c*x i*(r.value x)

theorem Raw.value_scale (x : I→G) (c : G) (r : Raw G I) : (r.leftScale c).value x=c*r.value x := by
  cases r <;> simp [Raw.leftScale,Raw.value,mul_assoc]

theorem Raw.value_append (x : I→G) (r s : Raw G I) : (r.append s).value x=r.value x*s.value x := by
  induction r with
  | last c => exact Raw.value_scale x c s
  | cons c i r ih => simp [Raw.append,Raw.value,ih,mul_assoc]

theorem Raw.value_substitute (x : I→G) (s : I→Raw G I) (r : Raw G I) :
    (r.substitute s).value x=r.value (fun i => (s i).value x) := by
  induction r with
  | last => rfl
  | cons c i r ih => simp [Raw.value,Raw.substitute,Raw.value_scale,Raw.value_append,ih,mul_assoc]

def Raw.compile (ev : T→G) (k : ℕ) : List (T⊕ℕ)→Raw G (Fin k)
  | [] => .last 1
  | .inl t :: w => (compile ev k w).leftScale (ev t)
  | .inr i :: w => if h : i<k then .cons 1 ⟨i,h⟩ (compile ev k w) else compile ev k w

def padded (k : ℕ) (x : Fin k→G) (i : ℕ) : G := if h : i<k then x ⟨i,h⟩ else 1

theorem Raw.compile_value (ev : T→G) (k : ℕ) (x : Fin k→G) (w : List (T⊕ℕ)) :
    (compile ev k w).value x=(w.map (Sum.elim ev (padded k x))).prod := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | inl t => simpa [compile,value_scale] using congrArg (ev t*·) ih
    | inr i => by_cases hi : i<k <;> simp [compile,hi,value,padded,ih]

theorem Raw.compile_slots (ev : T→G) (k : ℕ) (w : List (T⊕ℕ)) :
    ((compile ev k w).slots.map Fin.val).Sublist (w.filterMap Sum.getRight?) := by
  induction w with
  | nil => exact .slnil
  | cons s w ih =>
    cases s with
    | inl t =>
      change ((compile ev k w).leftScale (ev t)).slots.map Fin.val |>.Sublist (w.filterMap Sum.getRight?)
      rw [slots_prefix]
      exact ih
    | inr i =>
      by_cases h : i<k
      · simpa [compile,slots,h] using List.Sublist.cons_cons i ih
      · simpa [compile,h] using List.Sublist.cons i ih

#print axioms Raw.compile_value
#print axioms Raw.value_substitute
end WellNestedWordProblem.PathCoefficients
