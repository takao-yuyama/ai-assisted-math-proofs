import WellNestedWordProblem.MalnormalSpecialQuotients.WallBankCarrierModel
import WellNestedWordProblem.MalnormalSpecialQuotients.BasedWallAuxiliaryModel
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks

/-! In the native deck group, two points of an occupied
wall bank above one vertex differ by a wall stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open scoped Pointwise
noncomputable section

variable {L V : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTWallBankDeckOrbits : MulAction (loops X o) (sites X o) := Development.deck X o
attribute [local instance] deckWallAction

omit [Finite V] in
theorem deck_fixes_wall_bank_of_fixes_wall {a : L} (d : DevelopedEdge X o a) (g : loops X o)
    (fixed : g • d.physicalWall=d.physicalWall) : g • d.wallBank=d.wallBank := by
  let c : Index E a := QuotientGroup.mk d.initial.val
  have forward (x : sites X o) (hx : x∈d.wallBank) : g • x∈d.wallBank :=
    (single_origin_controls_wall_bank X o a c g x hx).mpr fixed
  have inv : g⁻¹ • d.physicalWall=d.physicalWall :=
    (MulAction.stabilizer (loops X o) d.physicalWall).inv_mem
      (show g∈MulAction.stabilizer (loops X o) d.physicalWall from fixed)
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact forward x hx
  · intro x hx
    exact ⟨g⁻¹ • x,(single_origin_controls_wall_bank X o a c g⁻¹ x hx).mpr inv,smul_inv_smul _ _⟩

theorem wall_bank_has_native_orbit_bank {a : L} (d : DevelopedEdge X o a) :
    HasOrbitBank (MulAction.stabilizer (loops X o) d.wallBank) d.wallBank := by
  classical
  let P := MulAction.stabilizer (loops X o) d.wallBank
  let I := {v : V // ∃ x∈d.wallBank, proj X o x=v}
  have origin_ (i : I) : ∃ x∈d.wallBank, proj X o x=i.val := i.property
  choose x hBank read using origin_
  refine ⟨I,inferInstance,x,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,g,rfl⟩
    have fixed : g.val • d.wallBank=d.wallBank := g.property
    apply (congrArg (fun P : Set (sites X o) => g.val • x i∈P) fixed).mp
    exact Set.smul_mem_smul_set (hBank i)
  · intro z hz
    let i : I := ⟨proj X o z,z,hz,rfl⟩
    obtain ⟨g,move⟩ := (Development.deck_fibers X o z (x i)).mp (read i).symm
    have point : g • x i∈d.wallBank := move.symm ▸ hz
    have fixed := (single_origin_controls_wall_bank X o a (QuotientGroup.mk d.initial.val) g (x i)
      (hBank i)).mp point
    exact ⟨i,⟨g,deck_fixes_wall_bank_of_fixes_wall X o d g fixed⟩,move⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.wall_bank_has_native_orbit_bank
