import WNPathParameters

/-! Add one loop variable to arbitrarily many independent child bundles.
The old coordinates and both coordinates of the new group element are
polynomial on this product. -/
namespace WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.PathCoefficients.Families.Bundle
variable {A I G : Type} [Group G] [Finite A] [Finite I]
    (b : A→Bundle G) (D : Subgroup (I→G×G)) (N : Subgroup D) [Group.FG N]

def augmented : A⊕Unit→Bundle G := Sum.elim b (fun _ => single (blockOfLoop D N))

abbrev ParameterSpace := (merge (augmented b D N)).Points

def child (h : ParameterSpace b D N) (i : A) : (b i).Points := part _ h (.inl i)
def extra (h : ParameterSpace b D N) : N := part (augmented b D N) h (.inr ()) ()

def assign (old : ∀i,(b i).Points) (newVar : N) : ParameterSpace b D N :=
  put (augmented b D N) (fun | .inl i => old i | .inr _ => fun _ => newVar)

@[simp] theorem child_assign (old : ∀i,(b i).Points) (z : N) (i) :
    child b D N (assign b D N old z) i=old i := rfl

@[simp] theorem extra_assign (old : ∀i,(b i).Points) (z : N) : extra b D N (assign b D N old z)=z := rfl

theorem child_member (i : A) {v : (b i).Points→G} (hv : v∈algebra (b i).coord) :
    (fun h => v (child b D N h i))∈algebra (merge (augmented b D N)).coord :=
  part_poly (augmented b D N) (.inl i) hv

theorem extra_member : (fun h => (extra b D N h).val.val)∈labelAlgebra (merge (augmented b D N)).coord I := by
  intro i
  exact ⟨variable_mem (merge (augmented b D N)).coord ⟨⟨.inr (),()⟩,i,true⟩,
    variable_mem (merge (augmented b D N)).coord ⟨⟨.inr (),()⟩,i,false⟩⟩

theorem used_blocks :
    Set.range (merge (augmented b D N)).block ⊆ (⋃i,Set.range (b i).block) ∪ {blockOfLoop D N} := by
  rintro _ ⟨⟨i,j⟩,rfl⟩
  cases i with
  | inl i => exact Or.inl (Set.mem_iUnion.mpr ⟨i,⟨j,rfl⟩⟩)
  | inr i => exact Or.inr rfl

#print axioms child_member
#print axioms extra_member
end WellNestedWordProblem.PathCoefficients.Families
