import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantOrbitFiber
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Finitely many base orbits and finite fibres give finitely many
orbits in the total space of an equivariant map. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

noncomputable section

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]

theorem equivariant_preimage_of_orbit_bank_with_finite_fibers
    {H : Subgroup G} {S : Set Y} (bank : HasOrbitBank H S) (p : X→Y)
    (natural : ∀ (g : G) (x : X),p (g • x)=g • p x)
    (fibres : ∀ y : Y,Finite {x : X // p x=y}) :
    HasOrbitBank H (p ⁻¹' S) := by
  obtain ⟨I,finite,u,read⟩ := bank
  let _ : Finite I := finite
  let _ (i : I) : Finite {x : X // p x=u i} := fibres (u i)
  refine ⟨(i : I) × {x : X // p x=u i},inferInstance,fun t=>t.2.val,?_⟩
  ext x
  constructor
  · rintro ⟨⟨i,y⟩,g,rfl⟩
    change p (g.val • y.val)∈S
    rw [natural,y.property,←read]
    exact ⟨i,g,rfl⟩
  · intro inside
    change p x∈S at inside
    obtain ⟨i,g,hit⟩ := read.symm ▸ inside
    have hx : p (g.val⁻¹ • x)=u i := by rw [natural,←hit,inv_smul_smul]
    exact ⟨⟨i,⟨g.val⁻¹ • x,hx⟩⟩,g,smul_inv_smul g.val x⟩

theorem equivariant_finite_fibers_orbit_bank
    (bank : HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set Y)) (p : X→Y)
    (natural : ∀ (g : G) (x : X),p (g • x)=g • p x)
    (fibres : ∀ y : Y,Finite {x : X // p x=y}) :
    HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set X) := by
  simpa only [Set.preimage_univ] using
    equivariant_preimage_of_orbit_bank_with_finite_fibers bank p natural fibres

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.equivariant_finite_fibers_orbit_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.equivariant_preimage_of_orbit_bank_with_finite_fibers
