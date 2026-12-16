import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexModels
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCosetWallFibers

/-! The subgroup of deck transformations in a based Artin
coset cover can be prescribed exactly. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L V : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)

theorem based_artin_coset_cover_realizes_deck_group
    (K : Subgroup (loops X o)) [K.FiniteIndex]
    (N : FiniteIndexNormalSubgroup (Artin E))
    (below : K.map (loops X o).subtype≤N.toSubgroup) :
    ∃ J : Subgroup (Artin E), J.FiniteIndex ∧ J≤N.toSubgroup ∧ J.comap (loops X o).subtype=K := by
  obtain ⟨J,idx,belowJ,loops'⟩ := based_artin_coset_cover X o K N below
  have stab : MulAction.stabilizer (Artin E) (cosetSheetBase J)=J := by
    ext g
    rw [MulAction.mem_stabilizer_iff]
    change ((g*1 : Artin E) : Artin E⧸J)=QuotientGroup.mk 1 ↔ g∈J
    rw [mul_one,QuotientGroup.eq]
    simp
  have eq : loops X o⊓J=K.map (loops X o).subtype := by
    have compare := action_cover_loops X o (cosetSheetBase J)
    rw [stab] at compare
    exact compare.symm.trans loops'
  refine ⟨J,idx,belowJ,?_⟩
  ext g
  change g.val∈J ↔ g∈K
  constructor
  · intro h
    have member : g.val∈loops X o⊓J := ⟨g.property,h⟩
    rw [eq] at member
    obtain ⟨k,hk,equal⟩ := member
    exact (Subtype.ext equal : k=g) ▸ hk
  · intro h
    have member : g.val∈K.map (loops X o).subtype := ⟨g,h,rfl⟩
    rw [←eq] at member
    exact member.2

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.based_artin_coset_cover_realizes_deck_group
