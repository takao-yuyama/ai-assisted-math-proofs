import Std

namespace TreeAdjoiningLanguages.ComparisonPolynomial

/-- Table width in columns used at ambient radius L. -/
def columns (C L : Nat) := 4*(128+8*C+8*(L+1).log2)
def coefficient (C : Nat) := 2^(4096+256*C)

theorem columns_pos (C L : Nat) : 0 < columns C L := by unfold columns; omega

private theorem columns_bound (C L : Nat) : columns C L ≤ 2^(10+C+(L+1).log2) := by
  let t := (L+1).log2
  let A := 2^C
  let B := 2^t
  have c : C < A := Nat.lt_two_pow_self
  have b : t < B := Nat.lt_two_pow_self
  have oneA : 1 ≤ A := Nat.one_le_two_pow
  have oneB : 1 ≤ B := Nat.one_le_two_pow
  have ca : A ≤ A*B := by simpa using Nat.mul_le_mul_left A oneB
  have cb : B ≤ A*B := by simpa using Nat.mul_le_mul_right B oneA
  have power : 2^(10+C+t) = 1024*(A*B) := by simp [Nat.pow_add,A,B,Nat.mul_assoc]
  change 4*(128+8*C+8*t) ≤ 2^(10+C+t)
  rw [power]; omega

private theorem word_bound (C L : Nat) : 5*columns C L*(4*L)+1 ≤ 2^(16+C+2*(L+1).log2) := by
  let m := columns C L
  let t := (L+1).log2
  have positive : 0 < m := columns_pos _ _
  have b : m ≤ 2^(10+C+t) := columns_bound C L
  have l : L+1 ≤ 2^(t+1) := Nat.le_of_lt Nat.lt_log2_self
  have raw : 5*m*(4*L)+1 ≤ (32*m)*(L+1) := by
    have lhs : 5*m*(4*L) = 20*(m*L) := by
      rw [show 20 = 5*4 from rfl]; ac_rfl
    rw [lhs,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega
  have next := Nat.mul_le_mul (Nat.mul_le_mul_left 32 b) l
  have pow : (32*2^(10+C+t))*2^(t+1) = 2^(16+C+2*t) := by
    rw [show 32 = 2^5 from rfl,← Nat.pow_add,← Nat.pow_add]
    congr 1; omega
  exact Nat.le_trans raw (pow ▸ next)

theorem breaks_record_bound (C L : Nat) :
    C * (5*columns C L*(4*L)+1)^4 < 2^((columns C L+3)/4) := by
  let t := (L+1).log2
  have lp := Nat.pow_le_pow_left (word_bound C L) 4
  have bound := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n := C))) lp
  apply Nat.lt_of_le_of_lt bound
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
  unfold columns; omega

set_option exponentiation.threshold 512 in
theorem cost_bound (C L : Nat) :
    (L+1)*2^(8*columns C L-1) ≤ coefficient C*(L+1)^257 := by
  let t := (L+1).log2
  have expo : 8*columns C L-1 ≤ (4096+256*C)+t*256 := by unfold columns; dsimp [t]; omega
  have b := Nat.pow_le_pow_right (n := 2) (by decide) expo
  rw [Nat.pow_add,Nat.pow_mul] at b
  have l : 2^t ≤ L+1 := Nat.log2_self_le (by omega)
  have limit := Nat.mul_le_mul_left (coefficient C) (Nat.pow_le_pow_left l 256)
  have all := Nat.mul_le_mul_left (L+1) (Nat.le_trans b limit)
  calc
    _ ≤ (L+1)*(coefficient C*(L+1)^256) := all
    _ = coefficient C*((L+1)*(L+1)^256) := Nat.mul_left_comm _ _ _
    _ = coefficient C*(L+1)^257 := congrArg (coefficient C * ·) Nat.pow_succ'.symm

theorem choose_columns (C : Nat) : ∃ D d, ∀ L, ∃ m, 0 < m ∧
    C*(5*m*(4*L)+1)^4 < 2^((m+3)/4) ∧ (L+1)*2^(8*m-1) ≤ D*(L+1)^d :=
  ⟨coefficient C,257,fun L => ⟨columns C L,columns_pos _ _,breaks_record_bound _ _,cost_bound _ _⟩⟩

end TreeAdjoiningLanguages.ComparisonPolynomial
