import WNGraphPairChangeOfMarking
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E:Type} [DecidableEq E]

def adjustedSide (b:E→Bool) (v:Bool) (x:FreeGroup E):Bool:=x.toWord.head?.elim v (fun d=>b d.1)

theorem adjusted_of_ne (b:E→Bool) (v:Bool) {x:FreeGroup E} (live:x≠1) : adjustedSide b v x=firstSide b x := by
  have ne:=mt FreeGroup.toWord_eq_nil_iff.mp live
  cases h:x.toWord with
  | nil => exact (ne h).elim
  | cons a l => simp [adjustedSide,firstSide,h]

theorem factor_step (b:E→Bool) (d:Direction E) (x:FreeGroup E) :
    adjustedSide b (b d.1) (x*letter d)=adjustedSide b (b d.1) x := by
  obtain ⟨e,s⟩ := d
  simp only [adjustedSide,←mk_letter,FreeGroup.toWord_mul_mk_eq]
  cases h:x.toWord with
  | nil => simp
  | cons a l =>
    cases l with
    | nil =>
      by_cases eq:a=(e,!s)
      · simp [eq]
      · simp [eq]
    | cons c l => split <;> simp [List.concat_eq_append]

def sideSubgroup (b:E→Bool) (v:Bool):Subgroup (FreeGroup E):=
  Subgroup.closure {x | ∃e:E,b e=v ∧ x=FreeGroup.of e}

theorem coset_side (b:E→Bool) (v:Bool) (z:FreeGroup E) (hz:z∈sideSubgroup b v) :
    ∀x,adjustedSide b v (x*z)=adjustedSide b v x := by
  induction hz using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨e,rfl,rfl⟩:=hg
    exact fun x=>factor_step b (e,true) x
  | one => simp
  | mul g h _ _ ih jh => intro x; rw [←mul_assoc,jh,ih]
  | inv g _ ih => intro x; simpa using (ih (x*g⁻¹)).symm

theorem power_length {y:FreeGroup E} (nontrivial:y≠1) (n:ℕ) : n≤FreeGroup.norm (y^n) := by
  have positive:0<(FreeGroup.reduceCyclically y.toWord).length := by
    by_contra! small
    have empty:=List.length_eq_zero_iff.mp (Nat.le_zero.mp small)
    have words:=FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically y.toWord
    rw [empty] at words
    have h:=congrArg FreeGroup.mk words
    simp only [List.append_nil,←FreeGroup.mul_mk,←FreeGroup.inv_mk,mul_inv_cancel,FreeGroup.mk_toWord] at h
    exact nontrivial h.symm
  cases n with
  | zero => omega
  | succ n =>
    rw [FreeGroup.norm,FreeGroup.toWord_pow,FreeGroup.reduceCyclically.reduce_flatten_replicate_succ FreeGroup.isReduced_toWord]
    simp only [List.length_append,List.length_flatten,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
    have h:n+1≤(n+1)*(FreeGroup.reduceCyclically y.toWord).length := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n+1) positive
    exact h.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

/-- Multiplying far out on either half of a translated axis by a
fixed suffix preserves its first-factor colour. Both ends of any
translate of a peripheral axis have the same colour when its cyclic
subgroup is contained in a single basis factor. -/
theorem peripheral_ends (b:E→Bool) (v:Bool) {y:FreeGroup E} (hy:y≠1) (carried:y∈sideSubgroup b v)
    (x u z:FreeGroup E) : ∃N:ℕ,∀n,N≤n →
      firstSide b (x*y^n*u)=firstSide b (x*y⁻¹^n*z) := by
  let N:=FreeGroup.norm x+max (FreeGroup.norm u) (FreeGroup.norm z)+1
  have far (t:FreeGroup E) (nt:t≠1) (n:ℕ) (hn:N≤n):
      max (FreeGroup.norm u) (FreeGroup.norm z)<FreeGroup.norm (x*t^n) := by
    have one:=power_length nt n
    have two:FreeGroup.norm (t^n)≤FreeGroup.norm x+FreeGroup.norm (x*t^n):=by simpa using FreeGroup.norm_mul_le x⁻¹ (x*t^n)
    dsimp [N] at hn; omega
  have compare (t e:FreeGroup E) (nt:t≠1) (present:t∈sideSubgroup b v)
      (size:FreeGroup.norm e≤max (FreeGroup.norm u) (FreeGroup.norm z)) (n:ℕ) (hn:N≤n):
      firstSide b (x*t^n*e)=adjustedSide b v x := by
    have gap:=far t nt n hn
    have live:x*t^n≠1 := by intro eq; simp [eq] at gap
    have unchanged:firstSide b (x*t^n*e)=firstSide b (x*t^n) := by
      simp only [firstSide,head_after _ _ (lt_of_le_of_lt size gap)]
    exact unchanged.trans ((adjusted_of_ne b v live).symm.trans (coset_side b v _ ((sideSubgroup b v).pow_mem present n) x))
  exact ⟨N,fun n hn=>(compare y u hy carried (le_max_left ..) n hn).trans
    (compare y⁻¹ z (inv_ne_one.mpr hy) ((sideSubgroup b v).inv_mem carried) (le_max_right ..) n hn).symm⟩

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.peripheral_ends
