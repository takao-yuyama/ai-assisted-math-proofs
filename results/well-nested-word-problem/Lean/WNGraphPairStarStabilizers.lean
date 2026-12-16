import WNGraphPairCrossingForest
namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open Function
variable {H G U I:Type} [Group H] [Group G] [MulAction H U]
variable (ρ:H→*G) (label:U→G)
variable (fix:∀u,(MulAction.stabilizer H u).map ρ=Subgroup.zpowers (label u))

include fix in
theorem read_stabilizers (o:U) (a:H) (generates:MulAction.stabilizer H o=Subgroup.zpowers a)
    (infinite:∀u,¬IsOfFinOrder (label u)) (x:H):
    label (x•o)=ρ x*ρ a*(ρ x)⁻¹ ∨ (label (x•o))⁻¹=ρ x*ρ a*(ρ x)⁻¹:=by
  apply (Subgroup.zpowers_eq_zpowers_iff (infinite _)).mp
  rw [←fix,MulAction.stabilizer_smul_eq_stabilizer_map_conj,generates,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
  simp

include fix in
theorem lift_generator (inj:Injective ρ) (o:U):
    ∃a:H,ρ a=label o ∧ MulAction.stabilizer H o=Subgroup.zpowers a:=by
  have h:label o∈(MulAction.stabilizer H o).map ρ:=(fix o).symm ▸ Subgroup.mem_zpowers _
  obtain ⟨a,_,eq⟩:=h
  refine ⟨a,eq,?_⟩
  apply Subgroup.map_injective inj
  rw [fix,MonoidHom.map_zpowers,eq]

#print axioms read_stabilizers
#print axioms lift_generator
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
