import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalDisplacements

/-! Canonical completion of a directed partial bijection commutes
with an isomorphism of its directed graph, including the signed
length of the return path. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open Relation
variable {V U : Type} {R : V → V → Prop} {S : U → U → Prop}
variable (f : V ≃ U) (edges : ∀ x y, R x y ↔ S (f x) (f y))

include edges

private theorem inverse_edges (x y : U) : S x y ↔ R (f.symm x) (f.symm y) := by
  simpa only [Equiv.apply_symm_apply] using (edges (f.symm x) (f.symm y)).symm

private theorem path_map_equiv {x y : V} (p : ReflTransGen R x y) :
    ReflTransGen S (f x) (f y) := by
  induction p with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ((edges _ _).mp step)

theorem completed_map_equiv {x y : V} (p : Completed R x y) : Completed S (f x) (f y) := by
  rcases p with step|⟨noOut,noIn,route⟩
  · exact .inl ((edges _ _).mp step)
  · refine .inr ⟨?_,?_,path_map_equiv f edges route⟩
    · intro u step
      obtain ⟨v,rfl⟩ := f.surjective u
      exact noOut v ((edges _ _).mpr step)
    · intro u step
      obtain ⟨v,rfl⟩ := f.surjective u
      exact noIn v ((edges _ _).mpr step)

theorem rotation_map_equiv [Finite V] [Finite U] (hR : PartialBijection R) (hS : PartialBijection S) (x : V) :
    f (rotation hR x)=rotation hS (f x) :=
  (rotation_eq hS (completed_map_equiv f edges (rotated hR x))).symm

private theorem steps_map_equiv {x y : V} {n : ℕ} (p : Steps R x n y) : Steps S (f x) n (f y) := by
  induction p with
  | nil => exact .nil
  | snoc _ step ih => exact ih.snoc ((edges _ _).mp step)

theorem length_map_equiv (x y : V) : length S (f x) (f y)=length R x y := by
  apply congrArg sInf
  ext n
  constructor
  · intro p
    change Steps R x n y
    simpa only [Equiv.symm_apply_apply] using
      steps_map_equiv f.symm (inverse_edges f edges) p
  · exact steps_map_equiv f edges

theorem displacement_map_equiv [Finite V] [Finite U] (hR : PartialBijection R) (hS : PartialBijection S) (x : V) :
    displacement hS (f x)=displacement hR x := by
  classical
  have existsEdge : (∃ y, S (f x) y) ↔ ∃ y, R x y := by
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := f.surjective y
      exact ⟨z,(edges _ _).mpr hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨f y,(edges _ _).mp hy⟩
  have mapRot := rotation_map_equiv f edges hR hS x
  simp only [displacement,existsEdge,←mapRot,length_map_equiv f edges]

end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.rotation_map_equiv
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.displacement_map_equiv
