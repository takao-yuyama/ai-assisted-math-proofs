import WellNestedWordProblem.MalnormalSpecialQuotients.WallOrbitMultiplicity
import WellNestedWordProblem.CubicalGeometry.StabilizerQuasiconvex
import WellNestedWordProblem.MalnormalSpecialQuotients.CoarseEdgeOrbitTransfer

/-! A wall support controlled by a cocompact subgroup detects the
full wall stabilizer as a finite extension of that subgroup. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V T : Type} [GroupLaw G] [MulAction G V] {ev : T → G}

theorem orbit_bank_of_stable_subset {K : Subgroup G} {S A : Set V}
    (bank : HasOrbitBank K S) (inc : A⊆S) (moves : ∀ g : K,∀ v∈A,g.val • v∈A) :
    HasOrbitBank K A := by
  obtain ⟨I,fin,r,read⟩ := bank
  let _ : Finite I := fin
  let J := {i : I // r i∈A}
  let q (i : J) := r i.val
  refine ⟨J,inferInstance,q,?_⟩
  ext x
  constructor
  · rintro ⟨i,h,rfl⟩
    exact moves h (q i) i.property
  · intro hx
    obtain ⟨i,h,eq⟩ := read.symm ▸ inc hx
    have near := moves h⁻¹ x hx
    have move : h.val⁻¹ • x=r i := by rw [←eq,inv_smul_smul]
    exact ⟨⟨i,move ▸ near⟩,h,eq⟩

theorem quasiconvex_stabilizer_of_cut_near_convex_carrier
    (m : Marking ev) (C B : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    {D : Distance V} (isometric : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ x r,{y : V | D.d y x≤r}.Finite)
    (stabs : ∀ x : V,Finite (MulAction.stabilizer G x))
    {P Q : Subgroup G} (sub : P≤Q) (qc : IsQuasiconvex m P B)
    {carrier cut : Set V} (R : ℕ) (bank : HasOrbitBank P carrier)
    (whereCut : cut⊆Superconvex.neighborhood D carrier R)
    (moves : ∀ (g : Q) {x : V},x∈cut → g.val • x∈cut) (someCut : cut.Nonempty) :
    ∃ K,IsQuasiconvex m Q K := by
  let thick := orbit_bank_for_metric_neighborhood isometric proper bank R
  have cutBank : HasOrbitBank P cut :=
    orbit_bank_of_stable_subset thick whereCut (fun g _ hx=>moves ⟨g.val,sub g.property⟩ hx)
  let _ := finite_index_in_preserving_group_of_nonempty_bank sub cutBank moves someCut stabs
  exact WellNestedWordProblem.Geometry.Walls.CubicalCenter.finite_extension_convex m C hyp P Q sub qc

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.quasiconvex_stabilizer_of_cut_near_convex_carrier
