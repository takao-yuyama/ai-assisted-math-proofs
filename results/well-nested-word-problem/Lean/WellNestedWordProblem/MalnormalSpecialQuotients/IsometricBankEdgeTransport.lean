import WellNestedWordProblem.MalnormalSpecialQuotients.IsometricArtinBankTransport

/-! The action on an occupied bank can be read from any
positive edge displaying its two translated endpoints. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open scoped Pointwise
noncomputable section

variable {G L V : Type} [Group G] {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] [Fintype L] [MulAction G (sites X o)]
variable (ir : ∀ a,¬E a a)
variable (iso : ∀ (g : G) (x y : sites X o),(metric X o).d (g • x) (g • y)=(metric X o).d x y)

theorem translated_bank_from_ordered_edge (g : G)
    {a b : L} (d : DevelopedEdge X o a) (u : DevelopedEdge X o b)
    (s t : Bool)
    (first : u.bankEndpoint t=g • d.bankEndpoint s)
    (last : u.bankEndpoint (!t)=g • d.bankEndpoint (!s)) :
    (⟨b,u.nativeBank t⟩ : OccupiedArtinBank X o)=
      (occupiedArtinBankAction ir iso).smul g ⟨a,d.nativeBank s⟩ := by
  let _ := occupiedArtinBankAction ir iso
  apply occupied_artin_bank_halfspace_injective ir
  change artinBankHalfspace (u.nativeBank t)=
    artinBankHalfspace (g • (⟨a,d.nativeBank s⟩ : OccupiedArtinBank X o)).2
  rw [occupied_bank_halfspace_natural ir iso]
  ext x
  obtain ⟨z,rfl⟩ := (MulAction.toPerm g).surjective x
  change g • z∈artinBankHalfspace (u.nativeBank t) ↔
    g • z∈g • artinBankHalfspace (d.nativeBank s)
  rw [Set.smul_mem_smul_set_iff]
  change (g • z)∈artinBankHalfspace (u.nativeBank t) ↔ z∈artinBankHalfspace (d.nativeBank s)
  rw [u.bank_halfspace_eq_closer ir,d.bank_halfspace_eq_closer ir,first,last,iso,iso]

theorem developed_edge_of_artin_advance {a : L} (x y : sites X o)
    (h : y.val=x.val*gen E a) :
    ∃ d : DevelopedEdge X o a,d.initial=x ∧ d.terminal=y := by
  have p := (reaches X o x).reverse.append (reaches X o y)
  rw [h,inv_mul_cancel_left] at p
  exact ⟨⟨x,y,h,positive_edge_of_path X a p⟩,rfl,rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.translated_bank_from_ordered_edge
