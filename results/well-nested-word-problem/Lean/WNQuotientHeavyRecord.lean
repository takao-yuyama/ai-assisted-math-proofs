import WNQuotientProjection
import WNExchangeHeavyField
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Field

/-! Condition on successful rows before taking independent copies.
A common record and fixed outside coordinates leave a row with a
polynomial fraction of the original, unnormalised weight. -/
namespace WellNestedWordProblem.Quotient.HeavyRecord
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.IndependentField
open WellNestedWordProblem.Quotient.Projection

theorem heavy_record {I Q:Type} [Fintype I] [Fintype Q] (w:I→ℝ) (nonneg:∀x,0≤w x)
    (positive:0<∑x,w x) (n A:Nat) (code:(Fin n→I)→Q) (bound:Fintype.card Q≤A^n) (one:0<A) :
    ∃base:Fin n→I,∀(S:Finset (Fin n)) (c:Nat),S.Nonempty→n≤c*S.card→
      ∃(outside:{j // j∉S}→I) (i:S) (E:Finset I),E.Nonempty ∧
        (∑x,w x)≤(A:ℝ)^c*∑x∈E,w x ∧
        ∀x∈E,∃z:Fin n→I,code z=code base ∧ z i=x ∧ ∀j:{j // j∉S},z j=outside j := by
  classical
  let t := ∑i,w i
  have tp : 0<t := positive
  have inhabited : Nonempty I := by
    rw [←not_isEmpty_iff]
    intro dead
    simp only [Finset.sum_of_isEmpty] at positive
    exact (lt_irrefl _ positive)
  let _ : Nonempty I := inhabited
  let _ : Nonempty Q := ⟨code (fun _=>Classical.choice inhabited)⟩
  let p : Law I := ⟨fun x=>w x/t,fun x=>div_nonneg (nonneg _) tp.le,by rw [←Finset.sum_div]; exact div_self tp.ne'⟩
  let P := pi (fun _:Fin n=>p)
  have ap : 0<(A:ℝ) := by exact_mod_cast one
  let a := (A:ℝ)⁻¹
  have apositive : 0<a := inv_pos.mpr ap
  have aunit:a≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast one)
  have cap : (Fintype.card Q:ℝ)*a^n≤1 := by
    calc
      _ ≤ (A:ℝ)^n*a^n := mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (pow_nonneg apositive.le _)
      _ = 1 := by rw [←mul_pow]; simp [a,ap.ne']
  obtain ⟨q,heavy⟩ : ∃q:Q,a^n≤∑z:Fin n→I with code z=q,P.atom z := by
    apply Fintype.exists_le_sum_fiber_of_nsmul_le_sum code
    simpa only [nsmul_eq_mul,P.total] using cap
  have event : a^n≤chance P (fun z=>code z=q) := by
    simpa [chance,Law.avg,mean,Finset.sum_filter] using heavy
  obtain ⟨base,home⟩ : ∃z,code z=q := by
    by_contra! empty
    simp [empty] at heavy
    exact (not_lt_of_ge heavy) (pow_pos apositive _)
  refine ⟨base,?_⟩
  intro S c has density
  obtain ⟨out,i,test,weight,extend⟩ := project (fun _:Fin n=>p) S has (fun z=>code z=q) a n c
    apositive.le aunit density event
  let E := Finset.univ.filter test
  have swap : chance p test=(∑x∈E,w x)/t := by
    rw [Finset.sum_div]
    change (∑x,(w x/t)*(if test x then 1 else 0))=_
    simp [E,Finset.sum_filter]
  rw [swap] at weight
  have weighted : t≤(A:ℝ)^c*(∑x∈E,w x) := by
    have z := (le_div_iff₀ tp).mp weight
    have zz := mul_le_mul_of_nonneg_left z (pow_nonneg ap.le c)
    simpa [a,←mul_assoc,←mul_pow,ap.ne'] using zz
  have someE : E.Nonempty := by
    by_contra! dead
    simp [dead] at weighted
    linarith
  exact ⟨out,i,E,someE,weighted,fun x hx=>by
    obtain ⟨z,h,hit,rest⟩ := extend x (Finset.mem_filter.mp hx).2
    exact ⟨z,h.trans home.symm,hit,rest⟩⟩

#print axioms heavy_record
end WellNestedWordProblem.Quotient.HeavyRecord
