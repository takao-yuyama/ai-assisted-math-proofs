import WellNestedWordProblem.RelativeSurfaceMaps.ReducedCircuitMarks

/-! A peripheral turn has two nonbacktracking continuations through
arbitrarily many laps, based at the actual visit of the turn. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open Function WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)

@[simp] theorem visitWord_length (s : G.Visit) (n : ℕ) : (G.visitWord s n).length = n := by
  simp [visitWord]

theorem visitWord_succ (s : G.Visit) (n : ℕ) :
    G.visitWord s (n+1) = G.dart s :: G.visitWord (G.next s) n := by
  simp only [visitWord,List.ofFn_succ,Fin.val_zero,Fin.val_succ,iterate_zero_apply,iterate_succ_apply]

theorem visitWord_append (s : G.Visit) (m n : ℕ) :
    G.visitWord s (m+n) = G.visitWord s m ++ G.visitWord (G.next^[m] s) n := by
  induction m generalizing s with
  | zero => simp [visitWord]
  | succ m ih =>
    rw [Nat.succ_add, G.visitWord_succ, G.visitWord_succ, ih]
    rfl

theorem visitWord_reduced (noBack : G.NoBacktracking) (s : G.Visit) (n : ℕ) :
    FreeGroup.IsReduced (G.visitWord s n) := by
  rw [FreeGroup.IsReduced,List.isChain_iff_getElem]
  intro k inside
  let d := G.dart (G.next^[k] s)
  let e := G.dart (G.next^[k+1] s)
  have good := noBack (G.next (G.next^[k] s))
  change flip (G.dart (G.next.symm (G.next (G.next^[k] s)))) ≠
    G.dart (G.next (G.next^[k] s)) at good
  rw [G.next.symm_apply_apply] at good
  have no : flip d ≠ e := by simpa only [d,e,iterate_succ_apply'] using good
  have signs : d.1 = e.1 → d.2 = e.2 := by
    intro name
    by_contra different
    have bit : (!d.2) = e.2 := by cases hd : d.2 <;> cases he : e.2 <;> simp_all
    exact no (Prod.ext name bit)
  simpa only [visitWord,List.getElem_ofFn,d,e] using signs

theorem visitWord_forward_head (s : G.Visit) {n : ℕ} (pos : 0 < n) :
    (G.visitWord s n).head? = some (G.flagDart (s,true)) := by
  cases n with
  | zero => omega
  | succ n => rw [G.visitWord_succ]; rfl

theorem visitWord_reverse_head (s : G.Visit) {n : ℕ} (pos : 0 < n)
    (closed : G.next^[n] s = s) :
    (inverted (G.visitWord s n)).head? = some (G.flagDart (s,false)) := by
  cases n with
  | zero => omega
  | succ n =>
    have behind : G.next^[n] s = G.next.symm s := by
      apply G.next.injective
      exact ((iterate_succ_apply' (f := (G.next : G.Visit → G.Visit)) n s).symm.trans closed).trans
        (G.next.apply_symm_apply s).symm
    have last : (G.visitWord s (n+1)).getLast? = some (G.dart (G.next^[n] s)) := by
      have ne : G.visitWord s (n+1) ≠ [] := by
        intro dead
        have len := congrArg List.length dead
        simp at len
      exact (List.getLast?_eq_getLast_of_ne_nil ne).trans
        (congrArg some (List.getLast_ofFn ne))
    rw [inverted,List.head?_map,List.head?_reverse,last,behind]
    rfl

/-- A lap of a marked periodic visit can be repeated without changing
its initial visit, and the word value is the same power. -/
theorem visitWord_period_power (s : G.Visit) {m : ℕ}
    (closed : G.next^[m] s = s) (n : ℕ) :
    FreeGroup.mk (G.visitWord s (n*m)) = FreeGroup.mk (G.visitWord s m)^n := by
  induction n with
  | zero => rw [Nat.zero_mul,pow_zero]; rfl
  | succ n ih =>
    have back : G.next^[n*m] s = s := (show IsPeriodicPt G.next m s from closed).const_mul n
    rw [Nat.succ_mul, G.visitWord_append, back, ← FreeGroup.mul_mk, ih, pow_succ]

namespace CircuitMarking

variable {G} {J : Type} (mark : CircuitMarking G J)

/-- The peripheral word starting at any visit is a conjugate of its
circuit word by the part of the circuit preceding that visit. -/
theorem visit_period_conjugate (s : G.Visit) :
    ∃ (j : J) (q : Word G.E'), 0 < mark.length j ∧
      G.next^[mark.length j] s = s ∧
      FreeGroup.mk (G.visitWord s (mark.length j)) =
        (FreeGroup.mk q)⁻¹ * FreeGroup.mk (mark.word j) * FreeGroup.mk q := by
  obtain ⟨⟨j,k⟩,seen⟩ := mark.slots.surjective s
  have at_ : G.next^[k.val] (mark.start j) = s := (mark.slot_eq j k).symm.trans seen
  have closed : G.next^[mark.length j] s = s := by
    rw [← at_, ← iterate_add_apply, Nat.add_comm (mark.length j), iterate_add_apply, mark.closed j]
  let q := G.visitWord (mark.start j) k.val
  refine ⟨j,q,by have := k.isLt; omega,closed,?_⟩
  have reads : q ++ G.visitWord s (mark.length j) = mark.word j ++ q := by
    rw [← at_, ← G.visitWord_append, Nat.add_comm k.val, G.visitWord_append, mark.closed j]
  have eq : FreeGroup.mk q * FreeGroup.mk (G.visitWord s (mark.length j)) =
      FreeGroup.mk (mark.word j) * FreeGroup.mk q := by
    simpa only [← FreeGroup.mul_mk] using congrArg FreeGroup.mk reads
  calc
    _ = (FreeGroup.mk q)⁻¹ * (FreeGroup.mk q * FreeGroup.mk (G.visitWord s (mark.length j))) := by group
    _ = _ := by rw [eq, mul_assoc]

end CircuitMarking

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.visitWord_period_power
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.visit_period_conjugate
