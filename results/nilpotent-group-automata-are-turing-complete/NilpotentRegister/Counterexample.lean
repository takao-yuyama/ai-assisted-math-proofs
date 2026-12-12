import NilpotentRegister.EffectiveWordProblem

/-! A counterexample to Question 2 of Yuyama on group word problems. -/

namespace NilpotentRegister

open scoped commutatorElement

/-- The word problem of the free group on two generators, over signed generators. -/
def freeGroupWordProblem : Language (Bool × Bool) :=
  {w | FreeGroup.mk w = (1 : FreeGroup Bool)}

private def dilation : ℚˣ →* Equiv.Perm ℚ where
  toFun a :=
    { toFun := fun x => (a : ℚ) * x
      invFun := fun x => (↑a⁻¹ : ℚ) * x
      left_inv := fun x => by
        change (↑a⁻¹ : ℚ) * ((a : ℚ) * x) = x
        rw [← mul_assoc, a.inv_mul, one_mul]
      right_inv := fun x => by
        change (a : ℚ) * ((↑a⁻¹ : ℚ) * x) = x
        rw [← mul_assoc, a.mul_inv, one_mul] }
  map_one' := by ext x; exact one_mul x
  map_mul' _ _ := by ext x; exact mul_assoc _ _ _

private def translation : Multiplicative ℚ →* Equiv.Perm ℚ where
  toFun a :=
    { toFun := fun x => a.toAdd + x
      invFun := fun x => -a.toAdd + x
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  map_one' := by ext x; exact zero_add x
  map_mul' _ _ := by ext x; exact add_assoc _ _ _

private theorem commutator_dilation_translation (r : ℚˣ) (s : Multiplicative ℚ) :
    ⁅dilation r, translation s⁆ = translation (Multiplicative.ofAdd (((r : ℚ) - 1) * s.toAdd)) := by
  rw [commutatorElement_def, ← map_inv, ← map_inv]
  ext x
  change (r : ℚ) * (s.toAdd + (↑r⁻¹ : ℚ) * (-s.toAdd + x)) = ((r : ℚ) - 1) * s.toAdd + x
  rw [mul_add, ← mul_assoc, r.mul_inv, one_mul]
  ring

private def affineRepresentation : FreeGroup Bool →* Equiv.Perm ℚ :=
  FreeGroup.lift fun b => bif b then translation (Multiplicative.ofAdd 1)
    else dilation (Units.mk0 (2 : ℚ) (by norm_num))

private theorem commutator_powers_ne_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    let a := FreeGroup.of false ^ m
    let b := FreeGroup.of true ^ n
    ⁅a, ⁅a, ⁅a, b⁆⁆⁆ ≠ 1 := by
  intro a b h
  have he := congrArg affineRepresentation h
  dsimp [a, b] at he
  simp only [map_commutatorElement, map_pow, map_one, affineRepresentation,
    FreeGroup.lift_apply_of, Bool.cond_true, Bool.cond_false] at he
  simp only [← map_pow dilation, ← map_pow translation, commutator_dilation_translation] at he
  have hp : (1 : ℚ) < (2 : ℚ) ^ m := one_lt_pow₀ (by norm_num) (ne_of_gt hm)
  have hv := congrArg (fun f : Equiv.Perm ℚ => f 0) he
  simp only [Equiv.Perm.one_apply, translation, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.coe_fn_mk, toAdd_ofAdd, Units.val_pow_eq_pow_val, Units.val_mk0,
    toAdd_pow, nsmul_eq_mul, mul_one, add_zero] at hv
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hpos : 0 < ((2 : ℚ) ^ m - 1) := sub_pos.mpr hp
  exact (ne_of_gt (mul_pos hpos (mul_pos hpos (mul_pos hpos hn')))) hv

/-- The free group word problem is accepted by E × E, and no finite-index
subgroup of the free group is a quotient of a subgroup of E × E. -/
theorem wordProblem_counterexample :
    (∃ m : BlindGroupAutomaton (Bool × Bool) (E × E), m.accepts = freeGroupWordProblem) ∧
    ∀ (G₀ : Subgroup (E × E)) (H₀ : Subgroup (FreeGroup Bool)) [H₀.FiniteIndex]
      (f : G₀ →* H₀), ¬Function.Surjective f := by
  constructor
  · exact (E.exists_blindGroupAutomaton_iff_rePred _).mpr rePred_freeGroup_mk_eq_one
  · intro G₀ H₀ _ f hf
    have : Group.IsNilpotent H₀ := Group.nilpotent_of_surjective f hf
    have hc : Group.nilpotencyClass H₀ ≤ 3 :=
      (Group.nilpotencyClass_le_of_surjective f hf).trans <|
        (Subgroup.nilpotencyClass_le G₀).trans (by
          rw [Group.nilpotencyClass_prod, E.nilpotencyClass_eq_three, max_self])
    obtain ⟨m, hm, _, ha⟩ :=
      H₀.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero (FreeGroup.of false)
    obtain ⟨n, hn, _, hb⟩ :=
      H₀.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero (FreeGroup.of true)
    let a : H₀ := ⟨_, ha⟩
    let b : H₀ := ⟨_, hb⟩
    let C := (⊤ : Subgroup H₀)
    have step (i : ℕ) {x : H₀} (hx : x ∈ C.lowerCentralSeries i) :
        ⁅a, x⁆ ∈ C.lowerCentralSeries (i + 1) := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) hx
    have h := step 2 (step 1 (step 0 (Subgroup.mem_top b)))
    have hb3 := (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le (G := H₀)).mpr hc
    change ⁅a, ⁅a, ⁅a, b⁆⁆⁆ ∈ (⊤ : Subgroup H₀).lowerCentralSeries 3 at h
    rw [hb3, Subgroup.mem_bot] at h
    apply commutator_powers_ne_one hm hn
    simpa only [map_commutatorElement, map_one, Subgroup.subtype_apply, a, b] using congrArg H₀.subtype h

end NilpotentRegister
