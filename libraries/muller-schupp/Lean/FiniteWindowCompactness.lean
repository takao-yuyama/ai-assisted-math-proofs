import Std

namespace MullerSchupp.FiniteWindowCompactness
variable {X : Type}
def Often (P : Nat → Prop) := ∀ threshold, ∃ n ≥ threshold, P n

private theorem recurrent_value (values : List X) (f : Nat → X) (P : Nat → Prop)
    (many : Often P) (cover : ∀ n, P n → f n ∈ values) :
    ∃ x ∈ values, Often fun n => P n ∧ f n=x := by
  classical
  induction values generalizing P with
  | nil =>
    obtain ⟨n,_,hn⟩ := many 0
    exact False.elim (List.not_mem_nil (cover n hn))
  | cons x xs ih =>
    by_cases yes : Often fun n => P n ∧ f n=x
    · exact ⟨x,by simp,yes⟩
    have eventually : ∃ N, ∀ n ≥ N, P n → f n≠x := by simpa [Often] using yes
    obtain ⟨N,stop⟩ := eventually
    have next : Often fun n => P n ∧ f n≠x := by
      intro t; obtain ⟨n,hn,h⟩ := many (max N t)
      exact ⟨n,Nat.le_trans (Nat.le_max_right _ _) hn,h,stop _ (Nat.le_trans (Nat.le_max_left _ _) hn) h⟩
    obtain ⟨y,hy,inf⟩ := ih _ next fun n h => (List.mem_cons.mp (cover n h.1)).resolve_left h.2
    exact ⟨y,List.mem_cons_of_mem _ hy,fun t => by
      obtain ⟨n,hn,⟨hp,_⟩,eq⟩ := inf t; exact ⟨n,hn,hp,eq⟩⟩

/-- A sequence of arrays with finitely many possible values in each
coordinate has a limit recurring on every finite prefix, at unbounded indices. -/
theorem diagonal (values : Nat → List X) (v : Nat → Nat → X)
    (cover : ∀ n j, v n j ∈ values j) :
    ∃ limit : Nat → X, ∀ k N, ∃ n ≥ N, ∀ j < k, v n j=limit j := by
  classical
  let Hist := {P : Nat → Prop // Often P}
  let init : Hist := ⟨fun _ => True, fun t => ⟨t,Nat.le_refl _,trivial⟩⟩
  let witness (i : Nat) (p : Hist) := recurrent_value (values i) (fun n => v n i) p.val p.property
    (fun n _ => cover n i)
  let pick (i : Nat) (p : Hist) := (witness i p).choose
  let next (i : Nat) (p : Hist) : Hist := ⟨fun n => p.val n ∧ v n i=pick i p,(witness i p).choose_spec.2⟩
  let history (i : Nat) : Hist := Nat.rec (motive := fun _ => Hist) init next i
  let limit (i : Nat) := pick i (history i)
  have fix (k : Nat) {n} (keep : (history k).val n) : ∀ j < k, v n j=limit j := by
    induction k with
    | zero => omega
    | succ k ih =>
      change (history k).val n ∧ v n k=limit k at keep
      intro j hj
      rcases Nat.lt_or_eq_of_le (show j≤k by omega) with old | now
      · exact ih keep.1 j old
      · exact now ▸ keep.2
  exact ⟨limit,fun k N => by
    obtain ⟨n,hn,good⟩ := (history k).property N
    exact ⟨n,hn,fix k good⟩⟩

/-- Constancy along all consecutive integer indices of a finite window. -/
theorem along {F : Int → X} {a b : Int} (le : a≤b) (same : ∀ i, a≤i → i<b → F i=F (i+1)) :
    F a=F b := by
  have walk (n : Nat) (cap : a+(n:Int)≤b) : F a=F (a+(n:Int)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih (by omega)
      have step := same (a+(n:Int)) (by omega) (by omega)
      exact prev.trans (by simpa only [Int.natCast_succ,Int.add_assoc] using step)
  have eq : a+((b-a).toNat:Int)=b := by omega
  exact eq ▸ walk (b-a).toNat (by omega)

end MullerSchupp.FiniteWindowCompactness
