import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks

/-! An equivariant inverse image has finitely many orbits when
the source and target sets do and the target action is free. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section

variable {G H U V : Type} [Group G] [Group H] [MulAction G U] [MulAction H V]

theorem equivariant_preimage_orbit_bank (ρ : G→*H) (f : U→V)
    (equivariant : ∀ g x, f (g • x)=ρ g • f x)
    (free : ∀ v : V, ∀ h k : H, h • v=k • v → h=k)
    (P : Subgroup G) (Q : Subgroup H) (S : Set U) (D : Set V)
    (source : HasOrbitBank P S) (target : HasOrbitBank Q D) :
    HasOrbitBank (P⊓Q.comap ρ) (S∩f ⁻¹' D) := by
  obtain ⟨I,finI,u,readU⟩ := source
  obtain ⟨J,finJ,v,readV⟩ := target
  let _ : Finite I := finI
  let _ : Finite J := finJ
  let K := P⊓Q.comap ρ
  let Z := S∩f ⁻¹' D
  let T := {i : I×J // ∃ x : U, ∃ g : P, ∃ h : Q, g.val • u i.1=x ∧ h.val • v i.2=f x}
  have occupied (i : T) : ∃ x : U, ∃ g : P, ∃ h : Q, g.val • u i.val.1=x ∧ h.val • v i.val.2=f x :=
    i.property
  choose z before after coordinates labels using occupied
  refine ⟨T,inferInstance,z,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,k,rfl⟩
    refine ⟨?_,?_⟩
    · rw [←readU]
      exact ⟨i.val.1,⟨k.val*(before i).val,P.mul_mem k.property.1 (before i).property⟩,
        by rw [mul_smul,coordinates]⟩
    · change f (k.val • z i)∈D
      rw [equivariant,←labels,←readV]
      exact ⟨i.val.2,⟨ρ k.val*(after i).val,Q.mul_mem k.property.2 (after i).property⟩,
        mul_smul ..⟩
  · rintro x ⟨xS,xD⟩
    obtain ⟨i,g,atX⟩ := readU.symm ▸ xS
    obtain ⟨j,h,atF⟩ := readV.symm ▸ xD
    let t : T := ⟨(i,j),x,g,h,atX,atF⟩
    let k := g.val*(before t).val⁻¹
    have eq : k • z t=x := by rw [←coordinates t,mul_smul,inv_smul_smul]; exact atX
    have action : ρ k • f (z t) = (h.val*(after t).val⁻¹) • f (z t) := by
      rw [←equivariant,eq,←labels t,mul_smul,inv_smul_smul,atF]
    have inQ : ρ k∈Q := by
      rw [free _ _ _ action]
      exact Q.mul_mem h.property (Q.inv_mem (after t).property)
    exact ⟨t,⟨k,P.mul_mem g.property (P.inv_mem (before t).property),inQ⟩,eq⟩

/-- A subregion that is preserved by every deck transformation
mapping some point of the region to another has a finite orbit
bank for its own stabilizer. -/
theorem orbit_bank_of_connected_region {P : Subgroup G} {S C : Set U}
    (source : HasOrbitBank P S) (subset : C⊆S)
    (same_region : ∀ g∈P, ∀ x∈C, g • x∈C → g • C=C) :
    HasOrbitBank (P⊓MulAction.stabilizer G C) C := by
  obtain ⟨I,finite,u,read⟩ := source
  let _ : Finite I := finite
  let J := {i : I // ∃ g : P, g.val • u i∈C}
  have chosen (i : J) : ∃ g : P, g.val • u i.val∈C := i.property
  choose representative stays using chosen
  let z (i : J) := (representative i).val • u i.val
  refine ⟨J,inferInstance,z,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,g,rfl⟩
    have fixed : g.val • C=C := g.property.2
    have here : g.val • z i∈g.val • C := Set.smul_mem_smul_set (stays i)
    rwa [fixed] at here
  · intro x inC
    obtain ⟨i,g,eq⟩ := read.symm ▸ subset inC
    let j : J := ⟨i,g,eq.symm ▸ inC⟩
    let k := g.val*(representative j).val⁻¹
    have kg : k∈P := P.mul_mem g.property (P.inv_mem (representative j).property)
    have onto : k • z j=x := by rw [show z j=(representative j).val • u i from rfl,mul_smul,inv_smul_smul]; exact eq
    exact ⟨j,⟨k,kg,same_region k kg _ (stays j) (onto.symm ▸ inC)⟩,onto⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.equivariant_preimage_orbit_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.orbit_bank_of_connected_region
