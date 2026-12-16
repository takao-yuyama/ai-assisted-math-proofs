import WellNestedWordProblem.MalnormalSpecialQuotients.SubsetSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks

/-! A finite extension of the enlarged core can preserve all
transports among its selected boundary representatives. Each
transporter is a coset of a boundary stabilizer, and the enlarged
core already contains a finite-index subgroup of that stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

noncomputable section

variable {G I V F : Type} [Group G] [MulAction G V] [Finite I] [Finite F]
variable (A : I → V) (R : I → Subgroup G)

private abbrev collarStabilizer (i : I) := MulAction.stabilizer G (A i)
private abbrev collarTrace (i : I) := (R i).comap (collarStabilizer A i).subtype
local notation "P" => collarStabilizer A
local notation "T" => collarTrace A R

theorem finite_saturation_keeps_exact_core_collar_transports
    [∀ i, (T i).FiniteIndex]
    (J : Subgroup G) (closed : SubsetSeparable (J : Set G))
    (included : ∀ i, R i ≤ J)
    (exactTransport : ∀ i j (g : G), g ∈ J → g • A i = A j → i = j ∧ g ∈ R j)
    (given : FiniteIndexNormalSubgroup G) (root : F → G) (outside : ∀ k, root k ∉ J) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup ≤ given.toSubgroup ∧
      (∀ k, root k ∉ saturation J N) ∧
      ∀ i j (g : G), g ∈ saturation J N → g • A i = A j → i = j ∧ g ∈ R j := by
  classical
  let E (i j : I) := PLift (∃ t : G, t • A i = A j)
  let t (i j : I) (h : E i j) : G := h.down.choose
  let test (k : Σ i : I, Σ j : I, E i j × ((P i) ⧸ T i)) : G :=
    t k.1 k.2.1 k.2.2.1 * k.2.2.2.out.val
  let B := {k : (Σ i : I, Σ j : I, E i j × ((P i) ⧸ T i)) // test k ∉ J}
  let target : F ⊕ B → G := Sum.elim root (fun k => test k.val)
  have miss (k : F ⊕ B) : target k ∉ J := by
    cases k with
    | inl k => exact outside k
    | inr k => exact k.property
  obtain ⟨N, below, separates⟩ := separate_finite_family given (fun _ : F ⊕ B => (J : Set G))
    target (fun k => closed _ (miss k))
  have no (k : F ⊕ B) : target k ∉ saturation J N := by
    intro hit
    obtain ⟨y, hy, read⟩ := saturation_same_class hit
    exact (separates k).avoid_matching_product hy read
  refine ⟨N, below, fun k => no (.inl k), ?_⟩
  intro i j g inSat sends
  let h : E i j := ⟨⟨g, sends⟩⟩
  let a := t i j h
  have aSends : a • A i = A j := h.down.choose_spec
  have stab : (a⁻¹ * g) • A i = A i := by rw [mul_smul, sends, ←aSends, inv_smul_smul]
  let p : P i := ⟨a⁻¹ * g, stab⟩
  let q : (P i) ⧸ T i := QuotientGroup.mk p
  let k : Σ i : I, Σ j : I, E i j × ((P i) ⧸ T i) := ⟨i, j, h, q⟩
  have strip : q.out⁻¹ * p ∈ T i := QuotientGroup.eq.mp (Quotient.out_eq q)
  have inR : q.out.val⁻¹ * p.val ∈ R i := strip
  have reconstruct : test k * (q.out.val⁻¹ * p.val) = g := by
    change (a * q.out.val) * (q.out.val⁻¹ * (a⁻¹ * g)) = g
    group
  have inJSat : q.out.val⁻¹ * p.val ∈ saturation J N := subgroup_le_saturation _ _ (included i inR)
  have witnessInSat : test k ∈ saturation J N := by
    have product := (saturation J N).mul_mem inSat ((saturation J N).inv_mem inJSat)
    rwa [←reconstruct, mul_inv_cancel_right] at product
  have witnessInJ : test k ∈ J := by
    by_contra noTest
    exact no (.inr ⟨k, noTest⟩) witnessInSat
  have gInJ : g ∈ J := reconstruct ▸ J.mul_mem witnessInJ (included i inR)
  exact exactTransport i j g gInJ sends

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_saturation_keeps_exact_core_collar_transports
