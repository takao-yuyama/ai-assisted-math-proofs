import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedOrbitHullModel

/-! A homomorphism to the loop group gives an isometric action
on the development. If the homomorphism is injective, its
action is free. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
noncomputable section

variable {G L V : Type} [Group G] {E : L→L→Prop}
variable (X : Local E V) (o : V) (f : G→*loops X o)

@[instance_reducible] def deckActionByHom : MulAction G (sites X o) :=
  letI := Development.deck X o
  MulAction.compHom (sites X o) f

theorem deck_action_by_hom_isometric (g : G) (x y : sites X o) :
    letI := deckActionByHom X o f
    (metric X o).d (g • x) (g • y)=(metric X o).d x y := by
  change size E (((f g).val*x.val)⁻¹*((f g).val*y.val))=size E (x.val⁻¹*y.val)
  simp [mul_assoc]

theorem deck_action_by_hom_free (inj : Function.Injective f)
    (x : sites X o) (g h : G) :
    letI := deckActionByHom X o f
    g • x=h • x → g=h := by
  let _ := deckActionByHom X o f
  intro eq
  have values := congrArg Subtype.val eq
  change (f g).val*x.val=(f h).val*x.val at values
  exact inj (Subtype.ext (mul_right_cancel values))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise

variable {G W : Type} [Group G] [MulAction G W]

def EmbeddedCarrierInCover (D : Distance W) (N : Subgroup G) (A : Set W) (R : ℕ) : Prop :=
  ∀ g∈N, ∀ x∈A, ∀ y∈A, D.d x (g • y)≤R → g • A=A

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.deck_action_by_hom_free
