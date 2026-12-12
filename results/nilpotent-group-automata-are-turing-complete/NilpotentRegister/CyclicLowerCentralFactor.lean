import NilpotentRegister.NilpotentFiniteness

/-! A class-three quotient with an infinite cyclic third lower central term. -/

namespace NilpotentRegister

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] [Group.FG G]

private abbrev lowerFactor (G : Type) [Group G] (i : ℕ) :=
  (lower G i).map (QuotientGroup.mk' (lower G (i + 1)))

private theorem lowerFactor_le_center (G : Type) [Group G] (i : ℕ) :
    lowerFactor G i ≤ center _ := by
  apply Subgroup.commutator_top_right_eq_bot_iff_le_center.mp
  let f := QuotientGroup.mk' (lower G (i + 1))
  change ⁅(lower G i).map f, ⊤⁆ = ⊥
  rw [← Subgroup.map_top_of_surjective f (QuotientGroup.mk'_surjective _), ← Subgroup.map_commutator]
  change (lower G (i + 1)).map f = ⊥
  exact (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' _).ge

private abbrev lowerFactorCommGroup (G : Type) [Group G] (i : ℕ) :
    CommGroup (lowerFactor G i) :=
  { (inferInstance : Group (lowerFactor G i)) with
    mul_comm := fun a b => Subtype.ext
      ((Subgroup.mem_center_iff.mp (lowerFactor_le_center G i a.property)) b).symm }

private theorem lowerFactor_fg (G : Type) [Group G] [Group.FG G] (i : ℕ) :
    Group.FG (lowerFactor G i) :=
  (Group.fg_iff_subgroup_fg _).mpr (fg_of_isFinitelyNormallyGenerated_of_le_center
    ((lower_isFinitelyNormallyGenerated G i).map (QuotientGroup.mk'_surjective _))
    (lowerFactor_le_center G i))

omit [Group.FG G] in
private theorem pow_mem_lower_succ_of_finite (i : ℕ) [Finite (lowerFactor G i)]
    {x : G} (hx : x ∈ lower G i) : ∃ m : ℕ, 0 < m ∧ x ^ m ∈ lower G (i + 1) := by
  let f := QuotientGroup.mk' (lower G (i + 1))
  let a : lowerFactor G i := ⟨f x, Subgroup.mem_map_of_mem f hx⟩
  obtain ⟨m, hm, he⟩ := (isOfFinOrder_of_finite a).exists_pow_eq_one
  refine ⟨m, hm, (QuotientGroup.eq_one_iff _).mp ?_⟩
  change f (x ^ m) = 1
  rw [map_pow]
  exact congrArg Subtype.val he

private theorem finite_lowerFactor_succ (i : ℕ) [Finite (lowerFactor G i)] :
    Finite (lowerFactor G (i + 1)) := by
  let C := lowerFactor G (i + 1)
  let : CommGroup C := lowerFactorCommGroup G (i + 1)
  have : Group.FG C := lowerFactor_fg G (i + 1)
  let f := QuotientGroup.mk' (lower G (i + 2))
  let j := f.subgroupMap (lower G (i + 1))
  let K := (CommGroup.torsion C).comap j
  have ht : lower G (i + 1) ≤ K.map (lower G (i + 1)).subtype := by
    change ⁅lower G i, (⊤ : Subgroup G)⁆ ≤ _
    rw [Subgroup.commutator_le]
    intro u hu v hv
    have he : ⁅u,v⁆ ∈ lower G (i + 1) := Subgroup.commutator_mem_commutator hu hv
    refine ⟨⟨⁅u,v⁆, he⟩, ?_, rfl⟩
    change IsOfFinOrder (j ⟨⁅u,v⁆, he⟩)
    obtain ⟨m, hm, hmem⟩ := pow_mem_lower_succ_of_finite i hu
    have huc : f (u ^ m) ∈ center _ :=
      lowerFactor_le_center G (i + 1) (Subgroup.mem_map_of_mem f hmem)
    have hcom : ⁅f u, f v⁆ ∈ center _ :=
      lowerFactor_le_center G (i + 1)
        (show ⁅f u, f v⁆ ∈ C from by
          rw [← map_commutatorElement]
          exact Subgroup.mem_map_of_mem f
            (Subgroup.commutator_mem_commutator hu (Subgroup.mem_top v)))
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Subtype.ext ?_⟩
    change (f ⁅u, v⁆) ^ m = 1
    have hc : Commute (f u) ⁅f u, f v⁆ := Subgroup.mem_center_iff.mp hcom (f u)
    rw [map_commutatorElement, hc.commutatorElement_pow_left, ← map_pow]
    exact commutatorElement_eq_one_iff_commute.mpr
      (show Commute (f v) (f (u ^ m)) from Subgroup.mem_center_iff.mp huc (f v)).symm
  apply CommGroup.finite_of_fg_isMulTorsion C
  rintro ⟨x, hx⟩
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
  obtain ⟨b, hb, hb'⟩ := (Subgroup.mem_map.mp (ht ha))
  have he : b = (⟨a, ha⟩ : lower G (i + 1)) := Subtype.ext hb'
  exact (he ▸ hb : j ⟨a, ha⟩ ∈ CommGroup.torsion C)

private theorem not_finite_lowerFactor_two [Group.IsNilpotent G]
    (ht : ∀ g : G, IsOfFinOrder g → g = 1) (hc : 3 ≤ Group.nilpotencyClass G) :
    ¬Finite (lowerFactor G 2) := by
  intro hfin
  have hf (i : ℕ) (hi : 2 ≤ i) : Finite (lowerFactor G i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hi' : 2 ≤ i
      · have := ih hi'
        exact finite_lowerFactor_succ i
      · have : i + 1 = 2 := by omega
        rwa [this]
  have hp (d : ℕ) :
      ∀ i, 2 ≤ i → lower G (i + d) = ⊥ → ∀ x ∈ lower G i, IsOfFinOrder x := by
    induction d with
    | zero =>
      intro i _ he x hx
      rw [Nat.add_zero] at he
      rw [he, Subgroup.mem_bot] at hx
      simp [hx]
    | succ d ih =>
      intro i hi he x hx
      have := hf i hi
      obtain ⟨m, hm, hx'⟩ := pow_mem_lower_succ_of_finite i hx
      have he' : lower G ((i + 1) + d) = ⊥ := by
        rw [show (i + 1) + d = i + (d + 1) by omega]
        exact he
      exact (isOfFinOrder_pow.mp (ih (i + 1) (by omega) he' (x ^ m) hx')).resolve_right (ne_of_gt hm)
  have hz : lower G 2 = ⊥ := by
    apply bot_unique
    intro x hx
    rw [Subgroup.mem_bot]
    apply ht
    apply hp (Group.nilpotencyClass G - 2) 2 le_rfl ?_ x hx
    rw [Nat.add_sub_of_le (by omega : 2 ≤ Group.nilpotencyClass G)]
    exact Subgroup.lowerCentralSeries_nilpotencyClass
  have := (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le (G := G) (n := 2)).mp hz
  omega

private theorem exists_surjective_toIntegers {C : Type} [CommGroup C] [Group.FG C]
    (h : ¬Finite C) : ∃ f : C →* Multiplicative ℤ, Function.Surjective f := by
  classical
  obtain ⟨ι, j, _, _, p, hp, e, ⟨iso⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod C
  have hj : Nonempty j := by
    by_contra! he
    let (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : Finite (j → Multiplicative ℤ) := Finite.of_subsingleton
    exact h (Finite.of_injective iso iso.injective)
  let i := Classical.choice hj
  let f := ((Pi.evalMonoidHom (fun _ : j => Multiplicative ℤ) i).comp
    (MonoidHom.fst _ _)).comp iso.toMonoidHom
  refine ⟨f, fun z => ⟨iso.symm (fun _ => z, 1), ?_⟩⟩
  simp [f]

/-- The third lower central layer can be made infinite cyclic in a class-three quotient. -/
theorem exists_classThree_quotient_with_infinite_cyclic_lower [Group.IsNilpotent G]
    (ht : ∀ g : G, IsOfFinOrder g → g = 1) (hc : 3 ≤ Group.nilpotencyClass G) :
    ∃ (Q : Type) (_ : Group Q) (π : G →* Q), Function.Surjective π ∧ lower Q 3 = ⊥ ∧
      ∃ z : Q, lower Q 2 = Subgroup.zpowers z ∧ ¬IsOfFinOrder z := by
  let D := lower G 3
  let f := QuotientGroup.mk' D
  let C := lowerFactor G 2
  let : CommGroup C := lowerFactorCommGroup G 2
  have : Group.FG C := lowerFactor_fg G 2
  obtain ⟨φ, hφ⟩ := exists_surjective_toIntegers (C := C) (not_finite_lowerFactor_two ht hc)
  let J := φ.ker.map C.subtype
  have hJ : J ≤ center _ := by
    rintro _ ⟨a, _, rfl⟩
    exact lowerFactor_le_center G 2 a.property
  have : J.Normal := Subgroup.normal_of_le_center hJ
  let q := QuotientGroup.mk' J
  let π := q.comp f
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective D
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective J
  have hπ := hq.comp hf
  refine ⟨_, inferInstance, π, hπ, ?_, ?_⟩
  · rw [← map_lower_of_surjective π hπ, Subgroup.map_eq_bot_iff]
    intro g hg
    have he : f g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    change q (f g) = 1
    rw [he, map_one]
  obtain ⟨u, hu⟩ := hφ (Multiplicative.ofAdd 1)
  let z := q u.val
  refine ⟨z, ?_, ?_⟩
  · have hmap : lower ((G ⧸ D) ⧸ J) 2 = C.map q := by
      change lower _ 2 = ((lower G 2).map f).map q
      rw [Subgroup.map_map, map_lower_of_surjective π hπ]
    rw [hmap]
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩
      let x : C := ⟨a, ha⟩
      let n : ℤ := (φ x).toAdd
      refine ⟨n, ?_⟩
      have hφn : φ (u ^ n) = φ x := by
        rw [map_zpow, hu]
        apply Multiplicative.toAdd.injective
        simp [n, toAdd_zpow]
      have hmem : a * (u.val ^ n)⁻¹ ∈ J := by
        refine ⟨x * (u ^ n)⁻¹, ?_, rfl⟩
        change φ (x * (u ^ n)⁻¹) = 1
        calc
          φ (x * (u ^ n)⁻¹) = φ x * φ ((u ^ n)⁻¹) := map_mul φ _ _
          _ = φ x * (φ (u ^ n))⁻¹ := congrArg (φ x * ·) (map_inv φ _)
          _ = 1 := by rw [hφn, mul_inv_cancel]
      have he := (QuotientGroup.eq_one_iff _ (N := J)).mpr hmem
      change q (a * (u.val ^ n)⁻¹) = 1 at he
      rw [map_mul, map_inv, map_zpow, mul_inv_eq_one] at he
      exact he.symm
    · apply Subgroup.zpowers_le.mpr
      exact Subgroup.mem_map_of_mem q u.property
  · intro hz
    obtain ⟨n, hn, he⟩ := hz.exists_pow_eq_one
    change q u.val ^ n = 1 at he
    rw [← map_pow] at he
    obtain ⟨a, ha, ha'⟩ := Subgroup.mem_map.mp ((QuotientGroup.eq_one_iff _).mp he)
    have h : u ^ n ∈ φ.ker := (Subtype.ext ha' : a = u ^ n) ▸ ha
    have h' : φ (u ^ n) = 1 := h
    rw [map_pow, hu] at h'
    have he' := congrArg Multiplicative.toAdd h'
    simp [toAdd_pow] at he'
    omega

end NilpotentRegister
