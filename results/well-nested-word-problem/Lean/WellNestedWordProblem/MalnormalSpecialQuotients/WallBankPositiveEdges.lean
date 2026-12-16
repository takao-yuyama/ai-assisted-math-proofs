import WellNestedWordProblem.MalnormalSpecialQuotients.WallBankCarrierModel
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteWallContactLifting

/-! Every site in an occupied positive wall bank is the initial
vertex of a developed positive edge dual to that wall. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section
variable {L V : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)

theorem developed_edge_at_positive_wall_origin {a : L}
    (d : DevelopedEdge X o a) (x : sites X o)
    (inBank : x∈positiveWallBank X o a (QuotientGroup.mk d.initial.val)) :
    ∃ u : DevelopedEdge X o a, u.initial=x ∧ u.physicalWall=d.physicalWall := by
  let g := d.initial.val⁻¹*x.val
  let S := DoubleDot.link E a
  have same : (QuotientGroup.mk d.initial.val : Index E a)=QuotientGroup.mk x.val :=
    inBank.symm
  have member : g∈Artin.inducedSubgroup E S := QuotientGroup.eq.mp same
  obtain ⟨h,read⟩ := (show g∈(LabelRestriction.inclusion E S).range from
    (LabelRestriction.range_eq S).symm ▸ member)
  have ordinary : Path X (proj X o d.initial) (LabelRestriction.inclusion E S h) (proj X o x) := by
    rw [read]
    exact (reaches X o d.initial).reverse.append (reaches X o x)
  have linkPath := LabelRestriction.restrict_path S X ordinary
  obtain ⟨v,e,_,_⟩ := DoubleDot.carry X a d.projects linkPath
  have path := (reaches X o x).plus a e
  let y : sites X o := ⟨x.val*gen E a,v,path⟩
  have projects : proj X o y=v :=
    (actionHom X y.val).injective ((path_action X (reaches X o y)).trans (path_action X path).symm)
  let u : DevelopedEdge X o a := ⟨x,y,rfl,projects.symm ▸ e⟩
  exact ⟨u,rfl,congrArg (Sigma.mk a) inBank⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.developed_edge_at_positive_wall_origin
