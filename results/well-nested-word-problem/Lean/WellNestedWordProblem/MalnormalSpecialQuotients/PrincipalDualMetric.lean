import WellNestedWordProblem.MalnormalSpecialQuotients.ActualDualCarrierFamilies
import WellNestedWordProblem.CubicalGeometry.HeightOneCells

/-! A proper cocompact principal dual has finite vertex
stabilizers and inherits hyperbolicity from the marking. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section

theorem finite_principal_vertex_stabilizers_of_good_cells
    {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds)
    (small : ∀ c : Finset (Orientation seeds), Good c→Finite (stabilizer c)) :
    letI := vertexAction disc
    ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x) := by
  classical
  let _ := vertexAction disc
  intro x
  let c : Finset (Orientation seeds) := {x.val}
  let _ : Finite (stabilizer c) := small c (singleton_good x.property)
  let f (g : MulAction.stabilizer G x) : stabilizer c := ⟨g.val, by
    have fixed : translateChoice g.val x.val=x.val := congrArg Subtype.val g.property
    apply preserves_iff.mpr
    simp only [c,Finset.image_singleton,fixed]⟩
  exact Finite.of_injective f (fun _ _ eq=>Subtype.ext (congrArg (fun k : stabilizer c => k.val) eq))

theorem principal_metric_four_point_of_cocompactness
    {G T : Type} [GroupLaw G] {ev : T→G} (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    {seeds : List (Set G)} (disc : Discrete seeds) (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds,Finite (MulAction.stabilizer G x)) :
    ∃ B, Rips.FourPoint (regionDistance (principal seeds 1)) B := by
  let P : Empty→Subgroup G := fun i=>i.elim
  let Q : Empty→ℕ := fun i=>i.elim
  obtain ⟨B,_,_,h,_⟩ := proper_principal_dual_has_translated_collars disc m C hyp family stabs P Q
    (fun i=>i.elim) (fun i=>i.elim)
  exact ⟨B,h⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.principal_metric_four_point_of_cocompactness
