import NilpotentRegister.IntegerMatrices

/-! The class-three, three-generator subgroup of the five-dimensional unitriangular group. -/

namespace NilpotentRegister
namespace PairedRegister

open scoped commutatorElement

private abbrev Pair := E × E

def generators : Fin 3 → Pair := ![(E.T, 1), (1, E.T), (E.U, E.U)]

def pairedGroup : Subgroup Pair := Subgroup.closure (Set.range generators)

def pairedGenerators (i : Fin 3) : pairedGroup :=
  ⟨generators i, Subgroup.subset_closure ⟨i, rfl⟩⟩

def shiftFst : pairedGroup := ⟨generators 0, Subgroup.subset_closure ⟨0, rfl⟩⟩

def shiftSnd : pairedGroup := ⟨generators 1, Subgroup.subset_closure ⟨1, rfl⟩⟩

def mark : pairedGroup := ⟨generators 2, Subgroup.subset_closure ⟨2, rfl⟩⟩

private def countDifference : Pair →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd ((g.1 : Register).p - (g.2 : Register).p)
  map_one' := rfl
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change ((g.1 : Register) * ↑h.1).p - ((g.2 : Register) * ↑h.2).p = _
    simp only [Register.p_mul]
    change _ = ((g.1 : Register).p - (g.2 : Register).p) + ((h.1 : Register).p - (h.2 : Register).p)
    ring

theorem count_eq (g : pairedGroup) : (g.val.1 : Register).p = (g.val.2 : Register).p := by
  have hg : g.val ∈ countDifference.ker := by
    refine (Subgroup.closure_le _).mpr ?_ g.property
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> rfl
  exact sub_eq_zero.mp (congrArg Multiplicative.toAdd (show countDifference g.val = 1 from hg))

def shift (a b : ℤ) : pairedGroup := shiftFst ^ a * shiftSnd ^ b

@[simp] theorem coe_shift (a b : ℤ) :
    (shift a b).val = (E.shift a, E.shift b) := by
  simp [shift, shiftFst, shiftSnd, generators, E.shift]

def firstMark : Pair := (E.U, 1)

def shiftBetweenTests (a b : ℤ) : pairedGroup := mark * shiftFst ^ a * mark⁻¹ * shiftSnd ^ b

theorem coe_shiftBetweenTests (a b : ℤ) :
    (shiftBetweenTests a b).val = firstMark * (shift a b).val * firstMark⁻¹ := by
  simp [shiftBetweenTests, mark, shiftFst, shiftSnd, generators, firstMark, E.shift, mul_assoc]

/-- The two counters have separate balance and linear coordinates and share a test count
and a sum of squares. -/
def toMatrix : pairedGroup →* Matrix (Fin 5) (Fin 5) ℤ where
  toFun g :=
    let a := (g.val.1 : Register)
    let b := (g.val.2 : Register)
    !![1, a.x, b.x, a.x ^ 2 + b.x ^ 2, a.r + b.r;
       0,   1,   0,           2 * a.x,       a.q;
       0,   0,   1,           2 * b.x,       b.q;
       0,   0,   0,                 1,       a.p;
       0,   0,   0,                 0,         1]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> decide
  map_mul' g h := by
    ext i j
    have hh := count_eq h
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, ← hh] <;> ring

def toUnits : pairedGroup →* (Matrix (Fin 5) (Fin 5) ℤ)ˣ where
  toFun g := ⟨toMatrix g, toMatrix g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩
  map_one' := Units.ext (map_one toMatrix)
  map_mul' a b := Units.ext (map_mul toMatrix a b)

def toUnitriangular : pairedGroup →* unitriangular 5 :=
  toUnits.codRestrict (unitriangular 5) fun g => by
    change (toMatrix g).IsUpperTriangular ∧ ∀ i, toMatrix g i i = 1
    constructor
    · intro i j h
      change j < i at h
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
    · intro i
      fin_cases i <;> rfl

def matrixGroup : Subgroup (unitriangular 5) := toUnitriangular.range

def toMatrixGroup : pairedGroup →* matrixGroup := toUnitriangular.rangeRestrict

theorem matrixGroup_eq_closure :
    matrixGroup = Subgroup.closure (Set.range (toUnitriangular ∘ pairedGenerators)) := by
  have hg : Subgroup.closure (Set.range pairedGenerators) = ⊤ := by
    apply Subgroup.map_injective (f := pairedGroup.subtype) Subtype.val_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, Subgroup.range_subtype]
    rfl
  rw [Set.range_comp, ← MonoidHom.map_closure, hg, Subgroup.map_top]
  rfl

instance : Group.IsNilpotent pairedGroup := inferInstanceAs (Group.IsNilpotent (↥pairedGroup))

instance : Group.IsNilpotent matrixGroup :=
  Group.nilpotent_of_surjective toMatrixGroup toUnitriangular.rangeRestrict_surjective

theorem nilpotencyClass_matrixGroup : Group.nilpotencyClass matrixGroup = 3 := by
  have hle : Group.nilpotencyClass matrixGroup ≤ 3 :=
    (Group.nilpotencyClass_le_of_surjective toMatrixGroup toUnitriangular.rangeRestrict_surjective).trans
      ((Subgroup.nilpotencyClass_le pairedGroup).trans (by
        rw [Group.nilpotencyClass_prod, E.nilpotencyClass_eq_three, max_self]))
  apply le_antisymm hle
  by_contra! h
  have hbot := (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le
    (G := matrixGroup) (n := 2)).mpr (show Group.nilpotencyClass matrixGroup ≤ 2 by omega)
  let a := toMatrixGroup shiftFst
  let b := toMatrixGroup mark
  have hc : ⁅a, b⁆ ∈ (⊤ : Subgroup matrixGroup).lowerCentralSeries 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hc' : ⁅⁅a, b⁆, a⁆ ∈ (⊤ : Subgroup matrixGroup).lowerCentralSeries 2 :=
    Subgroup.commutator_mem_commutator hc (Subgroup.mem_top _)
  rw [hbot, Subgroup.mem_bot] at hc'
  have he := congrArg (fun g : matrixGroup => (g.val.val.val : Matrix (Fin 5) (Fin 5) ℤ) 0 4) hc'
  change (-2 : ℤ) = 0 at he
  omega

theorem coordinates_eq_zero_of_toMatrixGroup_eq_one (g : pairedGroup) (h : toMatrixGroup g = 1) :
    (g.val.1 : Register).x = 0 ∧ (g.val.2 : Register).x = 0 ∧ (g.val.1 : Register).p = 0 ∧
    (g.val.1 : Register).q = 0 ∧ (g.val.2 : Register).q = 0 ∧
    (g.val.1 : Register).r + (g.val.2 : Register).r = 0 := by
  have hm : toMatrix g = 1 := congrArg (fun v : matrixGroup => v.val.val.val) h
  have hentry (i j : Fin 5) (hne : i ≠ j) : toMatrix g i j = 0 := by
    simpa [Matrix.one_apply, hne] using congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ => M i j) hm
  exact ⟨hentry 0 1 (by decide), hentry 0 2 (by decide), hentry 3 4 (by decide),
    hentry 1 4 (by decide), hentry 2 4 (by decide), hentry 0 4 (by decide)⟩

end PairedRegister
end NilpotentRegister
