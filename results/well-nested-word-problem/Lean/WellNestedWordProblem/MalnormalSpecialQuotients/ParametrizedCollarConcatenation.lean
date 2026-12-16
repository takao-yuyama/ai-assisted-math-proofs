import WellNestedWordProblem.MalnormalSpecialQuotients.GeodesicLegConcatenation
import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingCollarTracking

/-! An alternating chain of actual geodesic legs produces the
parametrized route used by tracking and no backtracking. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

noncomputable section

variable {V : Type} {D : Distance V}

def AlternatingCollarRoute.ofArcs
    (δ K M n : ℕ) (A : ℕ→Arc D) (join : ∀ i,(A i).last=(A (i+1)).first)
    (C : ℕ→Set V) (convex : ∀ i<n,Convex D (C i))
    (inside : ∀ i<n,∀ j≤(A (2*i+1)).n,(A (2*i+1)).v j∈C i)
    (overlap : ∀ i,i+1<n → OverlapBound D (C i) (C (i+1)) (4*δ) M)
    (excess : ∀ i<2*n, (A i).n+(A (i+1)).n≤D.d (A i).first (A (i+1)).last+K)
    (long : ∀ i<n,collarTurnThreshold δ K M≤(A (2*i+1)).n) :
    AlternatingCollarRoute D δ K M n where
  v := readAlongLegs A (2*n)
  point := legBreakpoint A
  start := leg_breakpoint_zero A
  ordered := leg_breakpoint_monotone A
  leg i valid _ _ low ord high := read_along_leg_is_geodesic A join (2*n) valid low ord high
  region := C
  convex := convex
  inside i hi j low high := by
    have eq : 2*i+1+1=2*i+2 := by omega
    have cap : j≤legBreakpoint A (2*i+1+1) := eq.symm ▸ high
    rw [read_along_leg A join _ (by omega) low cap]
    apply inside i hi
    rw [leg_breakpoint_succ] at cap
    omega
  overlap := overlap
  corner i hi := by
    have le₀ : i≤2*n := by omega
    have le₁ : i+1≤2*n := by omega
    have lower (j : ℕ) : legBreakpoint A j≤legBreakpoint A (j+1) :=
      leg_breakpoint_monotone A (by omega)
    have first (j : ℕ) (hj : j≤2*n) :
        readAlongLegs A (2*n) (legBreakpoint A j)=(A j).first := by
      rw [read_along_leg A join (2*n) hj le_rfl (lower j),Nat.sub_self]
      rfl
    have last :
        readAlongLegs A (2*n) (legBreakpoint A (i+2))=(A (i+1)).last := by
      change readAlongLegs A (2*n) (legBreakpoint A (i+1+1))=_
      rw [read_along_leg A join (2*n) le₁ (lower (i+1)) le_rfl,leg_breakpoint_succ,Nat.add_sub_cancel_left]
      rfl
    rw [first i le₀,first (i+1) le₁,last,←join i,(A i).endpoints,join i,(A (i+1)).endpoints]
    exact excess i hi
  long i hi := by
    change collarTurnThreshold δ K M≤legBreakpoint A (2*i+1+1)-legBreakpoint A (2*i+1)
    rw [leg_breakpoint_succ,Nat.add_sub_cancel_left]
    exact long i hi

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.AlternatingCollarRoute.ofArcs
