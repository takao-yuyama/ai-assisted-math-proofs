import WellNestedWordProblem.CubicalGeometry.GrammarFiniteQuotient
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteSpecialModels

/-! The exact finite-model filling theorem needed by the height
induction. Finite torsion covers, invariance under isomorphism, and
initialization at the virtually free stabilizers are theorems. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup

def specialClass : GroupProperty:=fun A s=>@VirtualFiniteSpecialModel A s

def SpecialModelFilling : Prop :=
  ∀{A T J:Type} [GroupLaw A] [Fintype J] {ev:T→A} (m:Marking ev) (C:Nat),
    Rips.FourPoint (wordDistance m) C → ∀(H:Subgroup A), (∃Q,IsQuasiconvex m H Q) →
    VirtualFiniteSpecialModel H →
    ∀(D:J→Subgroup H), (∀j,∃Q,IsQuasiconvex m ((D j).map H.subtype) Q) →
    (∀j k (h:H),Infinite (D j⊓(D k).map (MulAut.conj h).toMonoidHom : Subgroup H) → j=k ∧ h∈D j) →
    ∃U:(j:J)→FiniteIndexNormalSubgroup (D j),∀N:(j:J)→Subgroup (D j),
      (∀j,(N j).Normal) → (∀j,(N j).FiniteIndex) → (∀j,N j≤(U j).toSubgroup) →
      VirtualFiniteSpecialModel (H⧸Subgroup.normalClosure (⋃j,((N j).map (D j).subtype : Set H)))

theorem special_filling_class (fill:SpecialModelFilling):LocalFillingClass specialClass:=
  ⟨fun h=>model_covers h,fun e h=>model_transport e h,fill⟩

end WellNestedWordProblem.MalnormalSpecialQuotients

namespace WellNestedWordProblem.Classification
open WellNestedWordProblem.Geometry.Walls.CubicalCenter WellNestedWordProblem.MalnormalSpecialQuotients
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem grammar_special_filling (fill:SpecialModelFilling) (m:MullerSchupp.CenterGeometry.Marking ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w|read ev w=1}):
    ∃(seeds:List (Set G)) (disc:Discrete seeds),Nonempty (LocalFamily seeds) ∧
      ∀s:Finset G,FiniteCubicalQuotient disc s:=
  grammar_finite_cell_images (special_filling_class fill) (fun _ _ _ vf=>virtually_free_model vf) m wp

#print axioms grammar_special_filling
end WellNestedWordProblem.Classification
