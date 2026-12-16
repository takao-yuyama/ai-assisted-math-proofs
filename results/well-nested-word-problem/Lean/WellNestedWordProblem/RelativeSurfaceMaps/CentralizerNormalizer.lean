import WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections

namespace WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
open scoped Pointwise

variable {G : Type} [Group G] [IsMulTorsionFree G]
variable (cyclic : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))

private theorem power_ne_one {x : G} (hx : x ≠ 1) {n : ℤ} (hn : n ≠ 0) :
    x^n ≠ 1 := fun h => hx ((zpow_left_injective hn) (h.trans (one_zpow n).symm))

include cyclic in
theorem powers_same_centralizer {x : G} (hx : x ≠ 1) {n : ℤ} (hn : n ≠ 0) :
    Subgroup.centralizer ({x^n} : Set G) = Subgroup.centralizer ({x} : Set G) :=
  same_centralizer cyclic (power_ne_one hx hn) hx ((Commute.refl _).zpow_left _)

include cyclic in
theorem normalizing_centralizer {z : G} (nontrivial : z ≠ 1)
    (generates : Subgroup.centralizer ({z} : Set G) = Subgroup.zpowers z)
    (g : G) (normal : Subgroup.centralizer ({(MulAut.conj g) z} : Set G) =
      Subgroup.centralizer ({z} : Set G)) : Commute g z := by
  let C := Subgroup.centralizer ({z} : Set G)
  have map_same : C.map (MulAut.conj g).toMonoidHom = C :=
    (centralizer_conj g z).trans normal
  have pos : (MulAut.conj g) z ∈ C := by
    change _ ∈ Subgroup.centralizer ({z} : Set G)
    rw [←normal]
    exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have mz : z ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  obtain ⟨x,xC,back⟩ := (show z ∈ C.map (MulAut.conj g).toMonoidHom from map_same.symm ▸ mz)
  have inPowers : C = Subgroup.zpowers z := generates
  obtain ⟨n,eq⟩ := Subgroup.mem_zpowers_iff.mp (inPowers ▸ pos)
  obtain ⟨m,eq_x⟩ := Subgroup.mem_zpowers_iff.mp (inPowers ▸ xC)
  have same : z^(n*m) = z^(1:ℤ) := by
    rw [zpow_mul,eq,zpow_one,←map_zpow,eq_x]
    exact back
  have prod : n*m = 1 :=
    (injective_zpow_iff_not_isOfFinOrder.mpr
      (fun h => nontrivial ((isOfFinOrder_iff_eq_one z).mp h))) same
  have abs : n.natAbs = 1 := by
    have ans := congrArg Int.natAbs prod
    rw [Int.natAbs_mul] at ans
    exact Nat.dvd_one.mp ⟨m.natAbs,ans.symm⟩
  have signed : n = 1 ∨ n = -1 := by omega
  rcases signed with positive | negative
  · rw [positive,zpow_one] at eq
    change g * z = z * g
    exact (mul_inv_eq_iff_eq_mul.mp eq.symm)
  · rw [negative,zpow_neg_one] at eq
    have square : (MulAut.conj (g^2)) z = z := by
      rw [pow_two]
      calc
        (MulAut.conj (g*g)) z = (MulAut.conj g) ((MulAut.conj g) z) := by simp
        _ = z := by rw [←eq,map_inv,←eq,inv_inv]
    by_cases one : g = 1
    · simp [one]
    · have comm : Commute (g^2) z := by
        change g^2 * z = z * g^2
        exact mul_inv_eq_iff_eq_mul.mp square
      have centers : Subgroup.centralizer ({g^2} : Set G) = Subgroup.centralizer ({g} : Set G) := by
        rw [show g^2 = g^(2:ℤ) from (zpow_natCast g 2).symm]
        exact powers_same_centralizer cyclic one (n := 2) (by decide)
      have mem : z ∈ Subgroup.centralizer ({g^2} : Set G) :=
        Subgroup.mem_centralizer_singleton_iff.mpr comm.symm
      exact (Subgroup.mem_centralizer_singleton_iff.mp (centers ▸ mem)).symm

include cyclic in
/-- Distinct conjugacy classes of maximal cyclic subgroups have
disjoint nontrivial conjugate powers. In the equal class, the element
conjugating two powers of the chosen generator belongs to its subgroup. -/
theorem separated_generators {I : Type} (s : I → G) (live : ∀ i, s i ≠ 1)
    (span : ∀ i, Subgroup.centralizer ({s i} : Set G) = Subgroup.zpowers (s i))
    (distinct : Function.Injective (fun i => direction (s i))) :
    ∀ i j (g : G) (n m : ℤ), n ≠ 0 → m ≠ 0 →
      g * (s i)^n * g⁻¹ = (s j)^m → i = j ∧ g ∈ Subgroup.zpowers (s j) := by
  intro i j g n m nz mz eq
  have xNon : (MulAut.conj g) (s i) ≠ 1 := fun h => live i
    ((MulAut.conj g).injective (h.trans (map_one _).symm))
  have powers : ((MulAut.conj g) (s i))^n = (s j)^m := by
    rw [←map_zpow]
    exact eq
  have centers : Subgroup.centralizer ({(MulAut.conj g) (s i)} : Set G) =
      Subgroup.centralizer ({s j} : Set G) := by
    rw [←powers_same_centralizer cyclic xNon nz,←powers_same_centralizer cyclic (live j) mz,powers]
  have dir : direction ((MulAut.conj g) (s i)) = direction (s j) := congrArg Quotient.mk'' centers
  obtain rfl : i = j := distinct ((conjugate_direction g (s i)).symm.trans dir)
  refine ⟨rfl,?_⟩
  rw [←span i]
  exact Subgroup.mem_centralizer_singleton_iff.mpr (normalizing_centralizer cyclic (live i) (span i) g centers)

#print axioms separated_generators
end WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
