import WellNestedWordProblem.MalnormalSpecialQuotients.ClippedLegs

/-! Adjacent geodesic legs can be parametrized on one integer
interval. Zero-length legs create no ambiguity at the joints. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped BigOperators
noncomputable section

variable {V : Type} {D : Distance V}
variable (a : ℕ→Arc D)

def legBreakpoint (i : ℕ) : ℕ := ∑ k∈Finset.range i,(a k).n

@[simp] theorem leg_breakpoint_zero : legBreakpoint a 0=0 := by simp [legBreakpoint]

theorem leg_breakpoint_succ (i : ℕ) :
    legBreakpoint a (i+1)=legBreakpoint a i+(a i).n := by
  simp only [legBreakpoint,Finset.sum_range_succ]

theorem leg_breakpoint_monotone : Monotone (legBreakpoint a) :=
  monotone_nat_of_le_succ fun i=>by rw [leg_breakpoint_succ]; exact Nat.le_add_right ..

variable (join : ∀ i,(a i).last=(a (i+1)).first)

include join in
private theorem start_eq_of_same_breakpoint (i j : ℕ) (ord : i≤j)
    (equal : legBreakpoint a i=legBreakpoint a j) :
    (a i).first=(a j).first := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    rfl
  | succ j ih =>
    by_cases close : i≤j
    · have le₁ := leg_breakpoint_monotone a close
      have same := leg_breakpoint_succ a j
      have len : (a j).n=0 := by omega
      have link : (a j).first=(a j).last := by
        change (a j).v 0=(a j).v (a j).n
        rw [len]
      exact (ih close (by omega)).trans (link.trans (join j))
    · obtain rfl : i=j+1 := by omega
      rfl

include join in
theorem consecutive_legs_read_same_joint {i j x : ℕ}
    (first : legBreakpoint a i≤x) (endFirst : x≤legBreakpoint a (i+1))
    (second : legBreakpoint a j≤x) (endSecond : x≤legBreakpoint a (j+1)) :
    (a i).v (x-legBreakpoint a i)=(a j).v (x-legBreakpoint a j) := by
  have forward {k l : ℕ} (ord : k≤l) (left : legBreakpoint a k≤x) (endL : x≤legBreakpoint a (k+1))
      (right : legBreakpoint a l≤x) :
      (a k).v (x-legBreakpoint a k)=(a l).v (x-legBreakpoint a l) := by
    by_cases same : k=l
    · subst l
      rfl
    have mid := leg_breakpoint_monotone a (show k+1≤l by omega)
    have leg := leg_breakpoint_succ a k
    have lhs : x-legBreakpoint a k=(a k).n := by omega
    have rhs : x-legBreakpoint a l=0 := by omega
    rw [lhs,rhs]
    exact (join k).trans (start_eq_of_same_breakpoint a join (k+1) l (by omega) (by omega))
  rcases Nat.le_total i j with h|h
  · exact forward h first endFirst second
  · exact (forward h second endSecond first).symm

def readAlongLegs (n x : ℕ) : V :=
  if h : x≤legBreakpoint a (n+1) then
    let i := (index_between_breakpoints (legBreakpoint a) x n (by simp) h).choose
    (a i).v (x-legBreakpoint a i)
  else (a (n+1)).first

include join in
theorem read_along_leg (n : ℕ) {i x : ℕ} (valid : i≤n)
    (start : legBreakpoint a i≤x) (stop : x≤legBreakpoint a (i+1)) :
    readAlongLegs a n x=(a i).v (x-legBreakpoint a i) := by
  unfold readAlongLegs
  have within := stop.trans (leg_breakpoint_monotone a (show i+1≤n+1 by omega))
  rw [dite_eq_left within]
  exact consecutive_legs_read_same_joint a join
    ((index_between_breakpoints (legBreakpoint a) x n (by simp) within).choose_spec.2.1)
    ((index_between_breakpoints (legBreakpoint a) x n (by simp) within).choose_spec.2.2)
    start stop

include join in
theorem read_along_leg_is_geodesic (n : ℕ) {i x y : ℕ} (valid : i≤n)
    (start : legBreakpoint a i≤x) (ord : x≤y) (stop : y≤legBreakpoint a (i+1)) :
    D.d (readAlongLegs a n x) (readAlongLegs a n y)=y-x := by
  rw [read_along_leg a join n valid start (ord.trans stop),
    read_along_leg a join n valid (start.trans ord) stop]
  rw [(a i).iso _ _ (by omega) (by
    have read := leg_breakpoint_succ a i
    omega)]
  omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.read_along_leg_is_geodesic
