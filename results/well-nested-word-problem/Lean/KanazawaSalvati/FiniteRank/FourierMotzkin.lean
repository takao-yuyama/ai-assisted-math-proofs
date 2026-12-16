import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Cast.Order

/-! Exact feasibility of finite rational weak linear inequalities. Eliminating
a variable keeps all zero-coefficient rows and compares every lower bound
against every upper bound. -/
namespace WellNestedWordProblem.MCFG.FiniteRank.FourierMotzkin

open BigOperators

/-- A weak inequality with rational coefficients, `∑ aᵢ xᵢ ≤ b`. -/
structure Row (n : ℕ) where
  coeff : Fin n → ℚ
  bound : ℚ
  deriving DecidableEq

variable {n : ℕ}

def Row.Holds (r : Row n) (x : Fin n → ℚ) : Prop := ∑ i, r.coeff i*x i ≤ r.bound

/-- Interpret a rational row in an ordered field. The elimination itself always
performs rational arithmetic. -/
def Row.HoldsIn {K : Type*} [Field K] [LinearOrder K] (r : Row n) (x : Fin n → K) : Prop :=
  ∑ i, (r.coeff i : K)*x i ≤ (r.bound : K)

@[simp] theorem Row.holdsIn_rat (r : Row n) (x : Fin n → ℚ) : r.HoldsIn x ↔ r.Holds x := by
  simp [HoldsIn,Holds]

private def drop (r : Row (n+1)) : Row n := ⟨fun i => r.coeff i.succ,r.bound⟩

/-- The comparison obtained from a negative row and a positive row. -/
private def compareRows (l u : Row (n+1)) : Row n :=
  ⟨fun i => u.coeff i.succ/u.coeff 0 - l.coeff i.succ/l.coeff 0,
    u.bound/u.coeff 0 - l.bound/l.coeff 0⟩

private def eliminate (rows : List (Row (n+1))) : List (Row n) :=
  ((rows.filter fun r => r.coeff 0 = 0).map drop) ++
    (rows.filter fun l => l.coeff 0 < 0).flatMap fun l =>
      (rows.filter fun u => 0 < u.coeff 0).map (compareRows l)

/-- Eliminate the first variable recursively. With no variables, test `0 ≤ b`
for each remaining row. -/
def feasible : {n : ℕ} → List (Row n) → Bool
  | 0, rows => rows.all (fun r => decide (0 ≤ r.bound))
  | _+1, rows => feasible (eliminate rows).eraseDups

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def level (r : Row (n+1)) (x : Fin n → K) :=
  (r.bound - ∑ i, r.coeff i.succ*x i)/r.coeff 0

private theorem compare_iff (l u : Row (n+1)) (x : Fin n → K) :
    (compareRows l u).HoldsIn x ↔ level l x ≤ level u x := by
  simp only [Row.HoldsIn,compareRows,level,Rat.cast_sub,Rat.cast_div,sub_mul,div_mul_eq_mul_div,
    Finset.sum_sub_distrib,← Finset.sum_div,sub_div]
  constructor <;> intro h <;> linarith

private theorem holds_cons (r : Row (n+1)) (x : Fin n → K) (t : K) :
    r.HoldsIn (Fin.cons t x) ↔ r.coeff 0*t ≤ r.bound - ∑ i, r.coeff i.succ*x i := by
  simp only [Row.HoldsIn,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  constructor <;> intro h <;> linarith

private theorem lower_iff (r : Row (n+1)) (x : Fin n → K) (t : K) (h : r.coeff 0 < 0) :
    r.HoldsIn (Fin.cons t x) ↔ level r x ≤ t := (holds_cons r x t).trans (div_le_iff_of_neg' (Rat.cast_lt_zero.mpr h : (r.coeff 0:K) < 0)).symm

private theorem upper_iff (r : Row (n+1)) (x : Fin n → K) (t : K) (h : 0 < r.coeff 0) :
    r.HoldsIn (Fin.cons t x) ↔ t ≤ level r x := by
  rw [holds_cons,level,le_div_iff₀ (Rat.cast_pos.mpr h : 0 < (r.coeff 0:K)),mul_comm]

private theorem zero_iff (r : Row (n+1)) (x : Fin n → K) (t : K) (h : r.coeff 0 = 0) :
    r.HoldsIn (Fin.cons t x) ↔ (drop r).HoldsIn x := by
  rw [holds_cons]
  simp [h,drop,Row.HoldsIn]

omit [IsStrictOrderedRing K] in
private theorem between_lists (l u : List K) (h : ∀ a ∈ l, ∀ b ∈ u, a ≤ b) :
    ∃ t : K, (∀ a ∈ l, a ≤ t) ∧ ∀ b ∈ u, t ≤ b := by
  induction l with
  | nil =>
    suffices ∃ t : K, ∀ b ∈ u, t ≤ b by simpa using this
    induction u with
    | nil => exact ⟨0,by simp⟩
    | cons b u ih =>
      obtain ⟨t,ht⟩ := ih (by simp)
      exact ⟨min t b,fun a ha => (List.mem_cons.mp ha).elim
        (fun e => e ▸ min_le_right ..) (fun ha => (min_le_left ..).trans (ht a ha))⟩
  | cons a l ih =>
    obtain ⟨t,lo,hi⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    exact ⟨max a t,fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ le_max_left ..)
      (fun hk => (lo k hk).trans (le_max_right ..)),fun b hb =>
        max_le (h a List.mem_cons_self b hb) (hi b hb)⟩

private theorem project (rows : List (Row (n+1))) (x : Fin n → K) :
    (∀ r ∈ eliminate rows, r.HoldsIn x) ↔ ∃ t : K, ∀ r ∈ rows, r.HoldsIn (Fin.cons t x) := by
  simp only [eliminate,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    List.forall_mem_filter,decide_eq_true_eq,compare_iff]
  constructor
  · rintro ⟨hz,cross⟩
    let lows := (rows.filter fun r => r.coeff 0 < 0).map (fun r => level r x)
    let ups := (rows.filter fun r => 0 < r.coeff 0).map (fun r => level r x)
    obtain ⟨t,lo,hi⟩ := between_lists lows ups (by
      simpa only [lows,ups,List.forall_mem_map,List.forall_mem_filter,decide_eq_true_eq] using cross)
    refine ⟨t,fun r hr => ?_⟩
    rcases lt_trichotomy (r.coeff 0) 0 with hn | he | hp
    · exact (lower_iff r x t hn).mpr (lo _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simpa⟩,rfl⟩))
    · exact (zero_iff r x t he).mpr (hz r hr he)
    · exact (upper_iff r x t hp).mpr (hi _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simpa⟩,rfl⟩))
  · rintro ⟨t,h⟩
    exact ⟨fun r hr he => (zero_iff r x t he).mp (h _ hr),fun l hl hn u hu hp =>
      ((lower_iff l x t hn).mp (h _ hl)).trans ((upper_iff u x t hp).mp (h _ hu))⟩

/-- The same rational elimination tests feasibility in any linear ordered field. -/
theorem feasible_iff_in (rows : List (Row n)) :
    feasible rows = true ↔ ∃ x : Fin n → K, ∀ r ∈ rows, r.HoldsIn x := by
  induction n with
  | zero =>
    simp only [feasible,List.all_eq_true,decide_eq_true_eq,Row.HoldsIn,Finset.univ_eq_empty,
      Finset.sum_empty,Rat.cast_nonneg]
    exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ n ih =>
    rw [feasible,ih]
    simp only [List.mem_eraseDups]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨t,ht⟩ := (project rows x).mp h
      exact ⟨Fin.cons t x,ht⟩
    · rintro ⟨y,hy⟩
      exact ⟨Fin.tail y,(project rows _).mpr ⟨y 0,by simpa using hy⟩⟩

/-- In particular, acceptance is equivalent to rational feasibility. -/
theorem feasible_iff (rows : List (Row n)) :
    feasible rows = true ↔ ∃ x : Fin n → ℚ, ∀ r ∈ rows, r.Holds x := by
  simpa only [Row.holdsIn_rat] using (feasible_iff_in (K := ℚ) rows)

end WellNestedWordProblem.MCFG.FiniteRank.FourierMotzkin
