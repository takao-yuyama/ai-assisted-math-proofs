import WNGraphPairPeripheralAmalgam

namespace WellNestedWordProblem.GraphPair.PeripheralAmalgam
open Monoid
variable {A B I : Type} [Group A] [Group B]

/-- Every listed conjugacy class is carried by a vertex, including a
possible mixed class whose first syllable is in the edge group. -/
theorem relative_regroup (u:A) (v:B) (w:I→Coprod A B)
    (rows:∀i,∃g:Coprod A B, g⁻¹*w i*g∈Coprod.inl.range ∨
      g⁻¹*w i*g∈Coprod.inr.range ∨ g⁻¹*w i*g=Coprod.inl u*Coprod.inr v) :
    let C:=Subgroup.zpowers u
    ∀i,∃g:Amalgam C B, ∃b:Bool,g⁻¹*regroup C B (w i)*g∈(PushoutI.of (φ:=attach C B) b).range := by
  let C:=Subgroup.zpowers u
  change ∀i,∃g:Amalgam C B, ∃b:Bool,g⁻¹*regroup C B (w i)*g∈(PushoutI.of (φ:=attach C B) b).range
  intro i
  obtain ⟨g,inside⟩:=rows i
  refine ⟨regroup C B g,?_⟩
  rw [←map_inv,←map_mul,←map_mul]
  rcases inside with ⟨a,ha⟩|⟨b,hb⟩|mixed
  · refine ⟨true,a,?_⟩
    rw [←ha]; change _=fromFree C B (Coprod.inl a)
    simp [fromFree]
  · refine ⟨false,Coprod.inr b,?_⟩
    rw [←hb]; change _=fromFree C B (Coprod.inr b)
    simp [fromFree]
  · let c:C:=⟨u,Subgroup.mem_zpowers u⟩
    refine ⟨false,Coprod.inl c*Coprod.inr v,?_⟩
    rw [mixed,map_mul,map_mul]
    change _=fromFree C B (Coprod.inl u)*fromFree C B (Coprod.inr v)
    simp only [fromFree,Coprod.lift_apply_inl,Coprod.lift_apply_inr,MonoidHom.comp_apply]
    exact congrArg (fun z=>z*_) (on_peripheral C B c).symm

end WellNestedWordProblem.GraphPair.PeripheralAmalgam
#print axioms WellNestedWordProblem.GraphPair.PeripheralAmalgam.relative_regroup
