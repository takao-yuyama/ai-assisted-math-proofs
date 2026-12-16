import WNGeometrySchreierPowerMaps

/-! Each fibre of a positive-power cyclic cover over an infinite-order
generator has exactly as many sheets as the exponent. -/

namespace WellNestedWordProblem.Geometry.Schreier

open Set
attribute [local instance] WNPlane.projectInstance

variable {G : Type} [Group G]

private theorem standard_zpow (a : G) (j : ℤ) :
    (letI := Electric.Combing.toGroup G; a^j) = a^j :=
  congrArg (fun S : Group G => letI := S; a^j)
    (show Electric.Combing.toGroup G = (inferInstance : Group G) from Group.ext rfl)

theorem powerDeck_fin_injective {a : G} {n : ℕ}
    (infinite : Function.Injective (fun j : ℤ => a^j)) (x : Vertex (a^n)) :
    Function.Injective (fun i : Fin n => (powerDeck a (a^n) n rfl ^ i.val) x) := by
  intro i j equal
  obtain ⟨g,rfl⟩ := Quotient.exists_rep x
  change (powerDeck a (a^n) n rfl ^ i.val) (vertex (a^n) g) =
    (powerDeck a (a^n) n rfl ^ j.val) (vertex (a^n) g) at equal
  rw [powerDeck_pow_vertex,powerDeck_pow_vertex] at equal
  obtain ⟨k,move⟩ := (same_coset (a^n) _ _).mp equal
  rw [standard_zpow] at move
  have group : a^j.val = (a^n)^k * a^i.val := by
    apply mul_right_cancel (b := g)
    simpa only [mul_assoc] using move
  have exponents : ((j.val : ℕ) : ℤ) = (n : ℤ)*k + (i.val : ℤ) := infinite (by
    change a^(j.val : ℤ) = a^((n : ℤ)*k + (i.val : ℤ))
    rw [zpow_add,zpow_mul]
    simpa only [zpow_natCast] using group)
  have bounds : -(n : ℤ) < (n : ℤ)*k ∧ (n : ℤ)*k < (n : ℤ) := by
    have hi : (i.val : ℤ) < (n : ℤ) := by exact_mod_cast i.isLt
    have hj : (j.val : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
    omega
  have zero : k = 0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with neg | pos
    · have le := mul_le_mul_of_nonneg_left (show k ≤ (-1 : ℤ) by omega) (Int.natCast_nonneg n)
      simp only [mul_neg,mul_one] at le
      exact bounds.1.not_ge le
    · have le := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ k by omega) (Int.natCast_nonneg n)
      rw [mul_one] at le
      exact bounds.2.not_ge le
  apply Fin.ext
  rw [zero,mul_zero,zero_add] at exponents
  exact_mod_cast exponents.symm

private theorem powerDeck_pow_preserves_projection (a : G) (n k : ℕ) (x : Vertex (a^n)) :
    quotientOfPower a (a^n) n rfl ((powerDeck a (a^n) n rfl ^ k) x) =
      quotientOfPower a (a^n) n rfl x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,powerDeck_quotientOfPower,ih]

/-- A fibre is enumerated without repetitions by the deck powers. -/
noncomputable def powerFiberEquiv {a : G} {n : ℕ} (positive : 0 < n)
    (infinite : Function.Injective (fun j : ℤ => a^j)) (y : Vertex a) :
    Fin n ≃ {x : Vertex (a^n) // quotientOfPower a (a^n) n rfl x = y} := by
  let h := quotientOfPower_surjective (a := a) (b := a^n) (n := n) rfl y
  let x := h.choose
  have proj : quotientOfPower a (a^n) n rfl x = y := h.choose_spec
  let orbit (i : Fin n) : {z : Vertex (a^n) // quotientOfPower a (a^n) n rfl z = y} :=
    ⟨(powerDeck a (a^n) n rfl ^ i.val) x,(powerDeck_pow_preserves_projection a n i.val x).trans proj⟩
  refine Equiv.ofBijective orbit ⟨?_,?_⟩
  · exact fun _ _ eq => powerDeck_fin_injective infinite x (congrArg Subtype.val eq)
  · intro z
    obtain ⟨k,hk,eq⟩ := quotientOfPower_fiber_orbit (a := a) rfl positive (proj.trans z.property.symm)
    exact ⟨⟨k,hk⟩,Subtype.ext eq⟩

theorem natCard_powerFiber {a : G} {n : ℕ} (positive : 0 < n)
    (infinite : Function.Injective (fun j : ℤ => a^j)) (y : Vertex a) :
    Nat.card {x : Vertex (a^n) // quotientOfPower a (a^n) n rfl x = y} = n :=
  (Nat.card_congr (powerFiberEquiv positive infinite y)).symm.trans (by simp)

end WellNestedWordProblem.Geometry.Schreier

#print axioms WellNestedWordProblem.Geometry.Schreier.natCard_powerFiber
