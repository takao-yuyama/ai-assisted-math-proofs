import WNExchangeTorsion

/-! Period-relative records of literal components; they do not encode the
order of the sampled torsion element. -/
namespace WellNestedWordProblem.Exchange.Period
open WellNestedWordProblem.ThreeTree (nsum nsum_cons nsum_nil)
open WellNestedWordProblem.ThreeTree.Grammar WellNestedWordProblem.MarkedDerivation WellNestedWordProblem.WellNestedInsertion
variable {T N : Type}

def segment (f : Nat → T) : Nat → Nat → List T
  | _,0 => []
  | a,n+1 => f a :: segment f (a+1) n

@[simp] theorem length_segment (f : Nat → T) (a n : Nat) : (segment f a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [segment,ih]

theorem segment_add (f : Nat → T) (a n m : Nat) :
    segment f a (n+m) = segment f a n ++ segment f (a+n) m := by
  induction n generalizing a with
  | zero => simp [segment]
  | succ n ih =>
    simp only [Nat.succ_add,segment,List.cons_append,List.cons.injEq,true_and]
    rw [ih]; congr 2; omega

theorem same_segment (f : Nat → T) (a b n : Nat) (same : ∀ i, f (a+i) = f (b+i)) :
    segment f a n = segment f b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [segment]
    congr 1
    · simpa using same 0
    · exact ih _ _ (fun i => by simpa [Nat.add_assoc] using same (1+i))

theorem part (f : Nat → T) (n : Nat) (p x s : List T) (eq : segment f 0 n = p++x++s) :
    x = segment f p.length x.length := by
  have len : n = (p.length + x.length) + s.length := by simpa [Nat.add_assoc] using congrArg List.length eq
  rw [len,segment_add,segment_add] at eq
  have cut := congrArg (fun a : List T => (a.drop p.length).take x.length) eq
  simpa using cut.symm

theorem period_weight (f : Nat → T) (g : T → Nat) (R : Nat) (rep : ∀ a, f (a+R) = f a)
    (a : Nat) : nsum (segment f a R) g = nsum (segment f 0 R) g := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have step := congrArg (fun w => nsum w g) (segment_add f a R 1)
    simp [segment,nsum_append,rep] at step
    omega

def periodic {R : Nat} (h : 0<R) (f : Fin R → T) (i : Nat) := f ⟨i%R,Nat.mod_lt _ h⟩

theorem phase {R : Nat} (pos : 0<R) (r : Fin R → T) (a n : Nat) :
    segment (periodic pos r) a n = segment (periodic pos r) (a%R) n := by
  apply same_segment
  intro i
  simp [periodic]

/-- A portion of a periodic word with fewer marks than one period has
strictly less than one period of literal letters. -/
theorem short_part {R : Nat} (pos : 0<R) (r : Fin R → T) (g : T → Nat)
    (a n : Nat) (light : nsum (segment (periodic pos r) a n) g < nsum (segment (periodic pos r) 0 R) g) :
    n<R := by
  by_contra! long
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le long
  rw [segment_add,nsum_append,period_weight (periodic pos r) g R (fun i => by simp [periodic])] at light
  omega

/-- For each live component of an actual short occurrence, both its start
phase and its length lie in Fin R. This gives bounded data for reconstituting
the same canonical-context word for any assignment to the letters of a row. -/
theorem encoded {R : Nat} (pos : 0<R) (r : Fin R → T) (n : Nat) (g : T → Nat)
    (rs : List (Rule N T)) (s : N) (o : Occurrence rs s (segment (periodic pos r) 0 n))
    (light : markWeight g o.outside o.tuple < nsum (segment (periodic pos r) 0 R) g) :
    ∀ j∈holes o.outside, ∃ a l : Fin R, o.tuple j = segment (periodic pos r) a.val l.val := by
  intro j hj
  obtain ⟨p,t,split⟩ := split_hole o.outside o.tuple j hj
  have frag := part (periodic pos r) n p (o.tuple j) t (o.reconstruct.symm.trans split)
  have bound := nsum_member (holes o.outside) (fun k => nsum (o.tuple k) g) hj
  have small : nsum (segment (periodic pos r) p.length (o.tuple j).length) g <
      nsum (segment (periodic pos r) 0 R) g := by rw [←frag]; exact bound.trans_lt light
  exact ⟨⟨p.length%R,Nat.mod_lt _ pos⟩,⟨(o.tuple j).length,short_part pos r g _ _ small⟩,
    frag.trans (phase pos r _ _)⟩

#print axioms encoded
end WellNestedWordProblem.Exchange.Period
