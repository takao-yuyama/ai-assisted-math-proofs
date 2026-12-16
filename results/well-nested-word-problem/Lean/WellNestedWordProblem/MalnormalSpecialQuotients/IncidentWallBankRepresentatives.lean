import WellNestedWordProblem.MalnormalSpecialQuotients.BasedWallAuxiliaryModel

/-! A compact boundary has finitely many orbits of incident
positive edges under its chosen restricted deck stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open scoped Pointwise
noncomputable section

variable {L V I : Type} [Finite L] [Finite V] [Finite I] {E : L→L→Prop}
variable (X : Local E V) (o : V)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTIncidentWallBankRepresentatives : MulAction (loops X o) (sites X o) := Development.deck X o
attribute [local instance] deckWallAction

theorem finite_wall_edge_orbits_of_carrier_bank
    (A : Set (sites X o)) (P : Subgroup (loops X o)) (u : I→sites X o)
    (read : orbitBank P u=A) :
    ∃ (J : Type) (_ : Finite J) (colour : J→L) (d : ∀ j, DevelopedEdge X o (colour j)),
      (∀ j, (d j).initial∈A ∧ (d j).terminal∈A) ∧
      ∀ (a : L) (v : DevelopedEdge X o a), v.initial∈A → v.terminal∈A →
        ∃ (j : J) (g : P), g.val • (d j).physicalWall=v.physicalWall := by
  classical
  let J := {q : L×I // ∃ d : DevelopedEdge X o q.1, d.initial=u q.2 ∧ d.terminal∈A}
  have choice (j : J) : ∃ d : DevelopedEdge X o j.val.1, d.initial=u j.val.2 ∧ d.terminal∈A :=
    j.property
  choose d picked using choice
  have banks (i : I) : u i∈A := read ▸ ⟨i,1,one_smul _ _⟩
  refine ⟨J,inferInstance,fun j => j.val.1,d,fun j => ⟨(picked j).1.symm ▸ banks _,(picked j).2⟩,?_⟩
  intro a v h₀ h₁
  obtain ⟨i,g,origin_⟩ := read.symm ▸ h₀
  let w := v.deckTranslate g.val⁻¹
  have fixedOrigin : w.initial=u i := by
    change g.val⁻¹ • v.initial=u i
    rw [←origin_,inv_smul_smul]
  have endInside : w.terminal∈A :=
    read ▸ orbit_bank_stable P u g⁻¹ (read.symm ▸ h₁)
  let j : J := ⟨(a,i),w,fixedOrigin,endInside⟩
  have one : (d j).initial=w.initial := (picked j).1.trans fixedOrigin.symm
  refine ⟨j,g,?_⟩
  have same : (d j).physicalWall=w.physicalWall :=
    congrArg (fun x : sites X o => (⟨a,QuotientGroup.mk x.val⟩ : PhysicalWall E)) one
  change g.val • (d j).physicalWall=v.physicalWall
  rw [same,show w.physicalWall=g.val⁻¹ • v.physicalWall from rfl]
  exact smul_inv_smul g.val v.physicalWall

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_wall_edge_orbits_of_carrier_bank
