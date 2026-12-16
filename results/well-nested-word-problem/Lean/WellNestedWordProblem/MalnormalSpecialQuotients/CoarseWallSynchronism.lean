import WellNestedWordProblem.MalnormalSpecialQuotients.SimultaneousBasedCovers

/-! All wall contacts with a protected boundary and its
neighbourhood can be synchronized in one based refinement. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section

variable {G W I J : Type} [Group G] [MulAction G W]

theorem simultaneous_wall_contact_refinement [Finite I] [Finite J]
    (F : J→Type) [∀ j, Finite (F j)]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (N₀ : Subgroup G) [N₀.FiniteIndex] (A U : Set W) (walls : J→Set W)
    (include_base : A⊆U) (u : I→W) (v : ∀ j, F j→W) :
    let P := MulAction.stabilizer G A⊓N₀
    let Q := fun j => MulAction.stabilizer G (walls j)⊓N₀
    orbitBank P u=U → (∀ j, orbitBank (Q j) (v j)=walls j) →
    (∀ j, SubsetSeparable ((P : Set G)*(Q j : Set G))) →
    ∃ N : Subgroup G, N.FiniteIndex ∧ P≤N ∧ N≤N₀ ∧ ∀ j,
      (∀ g∈N, (U∩g • walls j).Nonempty →
        g∈(MulAction.stabilizer G A⊓N : Set G)*(MulAction.stabilizer G (walls j)⊓N : Set G)) ∧
      (∀ g∈N, (walls j∩g • A).Nonempty →
        g∈(MulAction.stabilizer G (walls j)⊓N : Set G)*(MulAction.stabilizer G A⊓N : Set G)) := by
  let P := MulAction.stabilizer G A⊓N₀
  let Q := fun j => MulAction.stabilizer G (walls j)⊓N₀
  dsimp only
  intro readA readWalls sep
  obtain ⟨N,idx,keep,below,factor⟩ := simultaneous_based_transport_factorizations
    (fun _ : J => I) F free (fun _ => P) Q (fun _ => u) v sep P N₀ inf_le_right (fun _ => le_rfl)
  refine ⟨N,idx,keep,below,?_⟩
  intro j
  have first (g : G) (hg : g∈N) (meeting : (U∩g • walls j).Nonempty) :
      g∈(MulAction.stabilizer G A⊓N : Set G)*(MulAction.stabilizer G (walls j)⊓N : Set G) := by
    have where_ := factor j g hg (by rwa [readA,readWalls j])
    obtain ⟨p,hp,q,hq,eq⟩ := Set.mem_mul.mp where_
    have pN : p∈N := keep hp
    have eqQ : p⁻¹*g=q := by rw [←eq,inv_mul_cancel_left]
    have qN : q∈N := eqQ ▸ N.mul_mem (N.inv_mem pN) hg
    exact Set.mem_mul.mpr ⟨p,⟨hp.1,pN⟩,q,⟨hq.1,qN⟩,eq⟩
  refine ⟨first,?_⟩
  intro g hg hit
  obtain ⟨p,hp,a,ha,rp⟩ := hit
  have hits : (U∩g⁻¹ • walls j).Nonempty := by
    refine ⟨a,include_base ha,p,hp,?_⟩
    change g⁻¹ • p=a
    change g • a=p at rp
    rw [←rp,inv_smul_smul]
  obtain ⟨a,ha,b,hb,read⟩ := Set.mem_mul.mp (first g⁻¹ (N.inv_mem hg) hits)
  exact Set.mem_mul.mpr ⟨b⁻¹,(MulAction.stabilizer G (walls j)⊓N).inv_mem hb,
    a⁻¹,(MulAction.stabilizer G A⊓N).inv_mem ha,by rw [←mul_inv_rev,read,inv_inv]⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.simultaneous_wall_contact_refinement
