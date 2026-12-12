import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace NilpotentRegister

open scoped commutatorElement

/-- Coordinates of a unitriangular matrix with second superdiagonal entry x² at (0,2). -/
@[ext] structure Register where
  x : ℤ
  p : ℤ
  q : ℤ
  r : ℤ
  deriving DecidableEq

namespace Register

instance : One Register := ⟨⟨0, 0, 0, 0⟩⟩
instance : Mul Register := ⟨fun g h =>
  ⟨g.x + h.x, g.p + h.p, g.q + h.q + 2 * g.x * h.p,
    g.r + h.r + g.x * h.q + g.x ^ 2 * h.p⟩⟩
instance : Inv Register := ⟨fun g =>
  ⟨-g.x, -g.p, -g.q + 2 * g.x * g.p, -g.r + g.x * g.q - g.x ^ 2 * g.p⟩⟩

@[simp] theorem x_one : (1 : Register).x = 0 := rfl
@[simp] theorem p_one : (1 : Register).p = 0 := rfl
@[simp] theorem q_one : (1 : Register).q = 0 := rfl
@[simp] theorem r_one : (1 : Register).r = 0 := rfl
@[simp] theorem x_mul (g h : Register) : (g * h).x = g.x + h.x := rfl
@[simp] theorem p_mul (g h : Register) : (g * h).p = g.p + h.p := rfl
@[simp] theorem q_mul (g h : Register) :
    (g * h).q = g.q + h.q + 2 * g.x * h.p := rfl
@[simp] theorem r_mul (g h : Register) :
    (g * h).r = g.r + h.r + g.x * h.q + g.x ^ 2 * h.p := rfl
@[simp] theorem x_inv (g : Register) : g⁻¹.x = -g.x := rfl
@[simp] theorem p_inv (g : Register) : g⁻¹.p = -g.p := rfl
@[simp] theorem q_inv (g : Register) : g⁻¹.q = -g.q + 2 * g.x * g.p := rfl
@[simp] theorem r_inv (g : Register) : g⁻¹.r = -g.r + g.x * g.q - g.x ^ 2 * g.p := rfl

instance : Group Register where
  mul_assoc g h k := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> first | solve | simp | (simp; ring)

/-- The coordinate group in its given matrix representation. -/
def toMatrix : Register →* Matrix (Fin 4) (Fin 4) ℤ where
  toFun g := !![1, g.x, g.x ^ 2, g.r; 0, 1, 2 * g.x, g.q; 0, 0, 1, g.p; 0, 0, 0, 1]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  map_mul' g h := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem toMatrix_injective : Function.Injective toMatrix := by
  intro g h eq
  ext
  · exact congrFun (congrFun eq 0) 1
  · exact congrFun (congrFun eq 2) 3
  · exact congrFun (congrFun eq 1) 3
  · exact congrFun (congrFun eq 0) 3

/-- Matrix multiplication realizes the coordinate group faithfully. -/
def toUnits : Register →* (Matrix (Fin 4) (Fin 4) ℤ)ˣ where
  toFun g :=
    ⟨toMatrix g, toMatrix g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩
  map_one' := Units.ext (map_one toMatrix)
  map_mul' g h := Units.ext (map_mul toMatrix g h)

theorem toUnits_injective : Function.Injective toUnits :=
  fun _ _ h => toMatrix_injective (congrArg Units.val h)

def shift (a : ℤ) : Register := ⟨a, 0, 0, 0⟩
def mark (b : ℤ) : Register := ⟨0, b, 0, 0⟩

def T : Register := shift 1
def U : Register := mark 1

theorem toMatrix_T :
    toMatrix T = !![1, 1, 1, 0; 0, 1, 2, 0; 0, 0, 1, 0; 0, 0, 0, 1] := rfl

theorem toMatrix_U :
    toMatrix U = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1] := rfl

theorem zpow_eq_shift (a : ℤ) : T ^ a = shift a := by
  let f : Multiplicative ℤ →* Register :=
    { toFun := fun i => shift i.toAdd
      map_one' := rfl
      map_mul' := fun i j => by ext <;> simp [shift] }
  change f (Multiplicative.ofAdd 1) ^ a = f (Multiplicative.ofAdd a)
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]

theorem zpow_eq_mark (b : ℤ) : U ^ b = mark b := by
  let f : Multiplicative ℤ →* Register :=
    { toFun := fun i => mark i.toAdd
      map_one' := rfl
      map_mul' := fun i j => by ext <;> simp [mark] }
  change f (Multiplicative.ofAdd 1) ^ b = f (Multiplicative.ofAdd b)
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]

private def noBalance : Subgroup Register where
  carrier := {g | g.x = 0 ∧ g.p = 0}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change g.x = 0 ∧ g.p = 0 at hg
    change h.x = 0 ∧ h.p = 0 at hh
    simp [hg, hh]
  inv_mem' {g} hg := by
    change g.x = 0 ∧ g.p = 0 at hg
    simp [hg]

private def onlyLastEntry : Subgroup Register where
  carrier := {g | g.x = 0 ∧ g.p = 0 ∧ g.q = 0}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change g.x = 0 ∧ g.p = 0 ∧ g.q = 0 at hg
    change h.x = 0 ∧ h.p = 0 ∧ h.q = 0 at hh
    simp [hg, hh]
  inv_mem' {g} hg := by
    change g.x = 0 ∧ g.p = 0 ∧ g.q = 0 at hg
    simp [hg]

private theorem commutator_le_noBalance : ⁅(⊤ : Subgroup Register), ⊤⁆ ≤ noBalance := by
  rw [Subgroup.commutator_le]
  intro g _ h _
  change (⁅g, h⁆ : Register).x = 0 ∧ (⁅g, h⁆ : Register).p = 0
  simp [commutatorElement_def]

private theorem commutator_le_onlyLastEntry : ⁅noBalance, ⊤⁆ ≤ onlyLastEntry := by
  rw [Subgroup.commutator_le]
  intro g hg h _
  change g.x = 0 ∧ g.p = 0 at hg
  change (⁅g, h⁆ : Register).x = 0 ∧ (⁅g, h⁆ : Register).p = 0 ∧
    (⁅g, h⁆ : Register).q = 0
  simp [commutatorElement_def, hg]

private theorem commutator_onlyLastEntry_le_bot :
    ⁅onlyLastEntry, ⊤⁆ ≤ (⊥ : Subgroup Register) := by
  rw [Subgroup.commutator_le]
  intro g hg h _
  change g.x = 0 ∧ g.p = 0 ∧ g.q = 0 at hg
  rw [Subgroup.mem_bot]
  ext <;> (simp [commutatorElement_def, hg] <;> ring)

theorem lowerCentralSeries_three_eq_bot :
    (⊤ : Subgroup Register).lowerCentralSeries 3 = ⊥ := by
  apply le_antisymm _ bot_le
  change ⁅⁅⁅(⊤ : Subgroup Register), ⊤⁆, ⊤⁆, ⊤⁆ ≤ ⊥
  exact (Subgroup.commutator_mono
    ((Subgroup.commutator_mono commutator_le_noBalance le_rfl).trans
      commutator_le_onlyLastEntry) le_rfl).trans commutator_onlyLastEntry_le_bot

instance : Group.IsNilpotent Register :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨3, lowerCentralSeries_three_eq_bot⟩

end Register

/-- The subgroup generated by the two specified matrices, in faithful coordinates. -/
def E : Subgroup Register := Subgroup.closure {Register.T, Register.U}

namespace E

theorem T_mem : Register.T ∈ E :=
  Subgroup.subset_closure (by simp)

theorem U_mem : Register.U ∈ E :=
  Subgroup.subset_closure (by simp)

def T : E := ⟨Register.T, T_mem⟩
def U : E := ⟨Register.U, U_mem⟩

@[simp] theorem coe_U : (U : Register) = Register.U := rfl

def shift (a : ℤ) : E := T ^ a
def mark (b : ℤ) : E := U ^ b

@[simp] theorem coe_shift (a : ℤ) : (shift a : Register) = Register.shift a :=
  Register.zpow_eq_shift a

@[simp] theorem coe_mark (b : ℤ) : (mark b : Register) = Register.mark b :=
  Register.zpow_eq_mark b

theorem map_toUnits :
    E.map Register.toUnits =
      Subgroup.closure {Register.toUnits Register.T, Register.toUnits Register.U} := by
  rw [E, MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]

/-- The published generators in the integer matrix group give exactly E. -/
noncomputable def equivMatrixGroup :
    E ≃* ↥(Subgroup.closure {Register.toUnits Register.T, Register.toUnits Register.U}) :=
  (E.equivMapOfInjective Register.toUnits Register.toUnits_injective).trans
    (MulEquiv.subgroupCongr map_toUnits)

instance : Group.IsNilpotent E := inferInstanceAs (Group.IsNilpotent (↥(E : Subgroup Register)))

theorem nilpotencyClass_eq_three : Group.nilpotencyClass E = 3 := by
  apply le_antisymm
  · exact (Subgroup.nilpotencyClass_le E).trans
      (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
        Register.lowerCentralSeries_three_eq_bot)
  · by_contra! h
    have hbot := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le (G := E) (n := 2) |>.mpr
      (show Group.nilpotencyClass E ≤ 2 by omega)
    have hTU : ⁅T, U⁆ ∈ (⊤ : Subgroup E).lowerCentralSeries 1 :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hTUT : ⁅⁅T, U⁆, T⁆ ∈ (⊤ : Subgroup E).lowerCentralSeries 2 :=
      Subgroup.commutator_mem_commutator hTU (Subgroup.mem_top _)
    rw [hbot, Subgroup.mem_bot] at hTUT
    have hr := congrArg (fun e : E => (e : Register).r) hTUT
    change (-2 : ℤ) = 0 at hr
    omega

end E

end NilpotentRegister
