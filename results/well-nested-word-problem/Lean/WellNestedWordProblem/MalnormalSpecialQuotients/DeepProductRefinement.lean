import WNGeometryBoundedCancellation
import WellNestedWordProblem.MalnormalSpecialQuotients.SubsetSeparation

/-! Refine two quasiconvex subgroups along their intersection,
discarding uniformly short elements outside the intersection and
restricting to one prescribed finite quotient. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G T : Type} [GroupLaw G] {ev : T → G}

/-- The same finite-index ambient subgroup makes both factors
deep modulo their intersection. They can also be forced into a
prescribed saturation. -/
theorem deep_refinements_containing_intersection (m : Marking ev) (A B : Subgroup G)
    (sep : Separates (A⊓B)) (R : ℕ) (N : FiniteIndexNormalSubgroup G) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ A⊓B≤K ∧ K≤saturation (A⊓B) N ∧
      ∀ x ∈ K, (wordDistance m).d 1 x ≤ R → x∈A⊓B := by
  classical
  let ball := (MullerSchupp.Treewidth.finiteBall m 1 R).toFinset
  let bad := ball.filter (fun x => x∉A⊓B)
  obtain ⟨U,idx,inc,miss⟩ := separates_finite (A⊓B) sep bad (fun x hx => (Finset.mem_filter.mp hx).2)
  let _ : U.FiniteIndex := idx
  refine ⟨U⊓saturation (A⊓B) N,inferInstance,le_inf inc (subgroup_le_saturation _ _),inf_le_right,?_⟩
  intro x hx short
  by_contra outside
  have small : x∈ball := List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 x R short)
  exact miss x (Finset.mem_filter.mpr ⟨small,outside⟩) hx.1

theorem intersection_refinement_finiteIndex (A K : Subgroup G) [K.FiniteIndex] :
    ((A⊓K).subgroupOf A).FiniteIndex := by
  have equal : (A⊓K).subgroupOf A = K.comap A.subtype := by
    ext x; exact ⟨fun h => h.2,fun h => ⟨x.property,h⟩⟩
  rw [equal]
  infer_instance

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.deep_refinements_containing_intersection
