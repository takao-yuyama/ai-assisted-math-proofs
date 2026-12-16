import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionPreimageOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalRetraction

/-! The ambient local development has finitely many orbits
under the subgroup on which canonical retraction is defined. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L U V : Type} [Finite U] [Finite V] {E : L→L→Prop}
variable (X : Local E U) (Y : Local E V) (o : U) (p : V)

local instance instMulActionSubtypeArtinMemSubgroupPulledStabilizer_wNMSQTCompletionAmbientOrbitBank : MulAction (pulledStabilizer X o) (Artin E) where
  smul h g := h.val*g
  one_smul g := one_mul g
  mul_smul h k g := mul_assoc h.val k.val g

abbrev ambientCompletionDeck := (loops Y p).subgroupOf (pulledStabilizer X o)

omit [Finite U] in
theorem native_local_development_has_orbit_bank :
    HasOrbitBank (loops Y p) (sites Y p) := by
  let I := Set.range (proj Y p)
  have reached (i : I) : ∃ x : sites Y p, proj Y p x=i.val := i.property
  choose z reads using reached
  refine ⟨I,inferInstance,fun i => (z i).val,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,g,rfl⟩
    obtain ⟨w,road⟩ := (z i).property
    exact ⟨w,g.property.append road⟩
  · intro g hg
    let x : sites Y p := ⟨g,hg⟩
    let i : I := ⟨proj Y p x,x,rfl⟩
    obtain ⟨h,eq⟩ := (Development.deck_fibers Y p x (z i)).mp (reads i).symm
    exact ⟨i,h,congrArg Subtype.val eq⟩

omit [Finite V] in
theorem ambient_completion_deck_finite_index_in_native :
    ((pulledStabilizer X o).comap (loops Y p).subtype).FiniteIndex := by
  let S := pulledStabilizer X o
  let _ : S.FiniteIndex := inferInstanceAs
    ((MulAction.stabilizer (Equiv.Perm U) o).comap (actionHom X)).FiniteIndex
  exact inferInstanceAs (S.comap (loops Y p).subtype).FiniteIndex

theorem ambient_completion_deck_has_orbit_bank :
    HasOrbitBank (ambientCompletionDeck X Y o p) (sites Y p) := by
  let S := pulledStabilizer X o
  let _ : S.FiniteIndex := inferInstanceAs
    ((MulAction.stabilizer (Equiv.Perm U) o).comap (actionHom X)).FiniteIndex
  obtain ⟨I,finite,u,read⟩ := restrict_orbit_bank_group (loops Y p) S (sites Y p)
    (native_local_development_has_orbit_bank Y p)
  refine ⟨I,finite,u,?_⟩
  rw [←read]
  ext x
  constructor
  · rintro ⟨i,k,rfl⟩
    exact ⟨i,⟨k.val.val,k.property,k.val.property⟩,rfl⟩
  · rintro ⟨i,k,rfl⟩
    exact ⟨i,⟨⟨k.val,k.property.2⟩,k.property.1⟩,rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.ambient_completion_deck_has_orbit_bank
