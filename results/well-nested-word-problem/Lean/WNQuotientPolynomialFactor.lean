import WNExchangeCommuting

/-! Dominate the row-dependent polynomial furnished by chart coding by
the numerical factor used in the signed-grid estimates. -/
namespace WellNestedWordProblem.Quotient.HeavyRecord
open WellNestedWordProblem.Exchange.Commuting (factor)

theorem factor_dominates (k D l:Nat) : D*(l+1)^k≤factor k D l := by
  let b := (k+1)*((l+1)*(l+1))+1
  have h : l+1≤b := by dsimp [b]; nlinarith [Nat.le_mul_of_pos_right (l+1) (Nat.zero_lt_succ l),
    Nat.le_mul_of_pos_left ((l+1)*(l+1)) (Nat.zero_lt_succ k)]
  have bnd : (l+1)^k≤(k+1)*(b^k) :=
    (Nat.pow_le_pow_left h k).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ k))
  exact Nat.mul_le_mul_left D (bnd.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ l)))

theorem polynomial_factor (C exponent c:Nat) :
    ∃k D:Nat,∀l:Nat,(C*((2*l+1)+2)^exponent)^c≤factor k D l := by
  refine ⟨exponent*c,(C*3^exponent)^c,fun l=>?_⟩
  have b : (2*l+1)+2≤3*(l+1) := by omega
  calc
    _ ≤ (C*(3*(l+1))^exponent)^c :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left C (Nat.pow_le_pow_left b _)) _
    _ = (C*3^exponent)^c*(l+1)^(exponent*c) := by simp [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc]
    _ ≤ _ := factor_dominates .. 

#print axioms polynomial_factor
end WellNestedWordProblem.Quotient.HeavyRecord
