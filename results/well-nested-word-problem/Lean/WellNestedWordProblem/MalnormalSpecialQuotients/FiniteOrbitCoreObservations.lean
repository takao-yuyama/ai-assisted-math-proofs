import WellNestedWordProblem.MalnormalSpecialQuotients.CosetWallFamilies
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteCosetObservations

/-! A finite approximation of a stabilizer action, represented by
one finite coset space for each orbit of its selected subgroup core. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
noncomputable section
variable {A I Z : Type} [Group A] [MulAction A Z]

variable (z : I → Z) (L : I → Subgroup A)
variable (covers : ∀ x : Z, ∃ (i : I) (a : A), a • z i = x)
variable (separate : ∀ i j (a : A), a • z i = z j → i = j)
variable (contains : ∀ i, MulAction.stabilizer A (z i) ≤ L i)

private def chosenOrbit (x : Z) : I := (covers x).choose

private def chosenShift (x : Z) : A := ((covers x).choose_spec).choose

private theorem chosen_shift_reads (x : Z) : chosenShift z covers x • z (chosenOrbit z covers x) = x :=
  ((covers x).choose_spec).choose_spec

def cosetCoreObservation (x : Z) : CosetWall L :=
  ⟨chosenOrbit z covers x, QuotientGroup.mk (chosenShift z covers x)⟩

include separate contains in
theorem coset_core_observation_at_representative (i : I) (a : A) :
    cosetCoreObservation z L covers (a • z i) = ⟨i, QuotientGroup.mk a⟩ := by
  let x := a • z i
  let j := chosenOrbit z covers x
  let b := chosenShift z covers x
  have read : b • z j = a • z i := chosen_shift_reads z covers x
  have same : j = i := separate j i (a⁻¹*b) (by rw [mul_smul,read,inv_smul_smul])
  change (⟨j, QuotientGroup.mk b⟩ : CosetWall L) = ⟨i,QuotientGroup.mk a⟩
  have pair (j i : I) (b a : A) (same : j = i) (read : b • z j = a • z i) :
      (⟨j,QuotientGroup.mk b⟩ : CosetWall L) = ⟨i,QuotientGroup.mk a⟩ := by
    subst i
    apply congrArg (Sigma.mk j)
    apply QuotientGroup.eq.mpr
    apply contains j
    change (b⁻¹*a) • z j = z j
    rw [mul_smul,←read,inv_smul_smul]
  exact pair j i b a same read

include separate contains in
theorem coset_core_observation_equivariant (a : A) (x : Z) :
    letI := cosetWallAction L
    cosetCoreObservation z L covers (a • x) = a • cosetCoreObservation z L covers x := by
  let _ := cosetWallAction L
  obtain ⟨i,b,rfl⟩ := covers x
  rw [←mul_smul,
    coset_core_observation_at_representative z L covers separate contains,
    coset_core_observation_at_representative z L covers separate contains]
  rfl

theorem coset_core_approximation_finite [Finite I] [∀ i, (L i).FiniteIndex] : Finite (CosetWall L) :=
  inferInstance

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.coset_core_observation_equivariant
