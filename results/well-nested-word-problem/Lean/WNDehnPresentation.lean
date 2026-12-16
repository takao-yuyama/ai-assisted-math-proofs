import WNGeometryOrdinaryIntegral
import WNPlaneInverse
import Mathlib.GroupTheory.Presentation

namespace WellNestedWordProblem.Classification
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Electric.Combing WNPlane
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

/-- The relators witnessing the linear Dehn bound normally generate the
actual kernel of the homomorphism from the free group on the marking. -/
theorem finite_presentation_of_dehn (m:MullerSchupp.CenterGeometry.Marking ev) (rels:List (FreeGroup T)) (L:Nat)
    (valid:∀r∈rels,FreeGroup.lift ev r=1)
    (dehn:∀w:List (T×Bool), FreeGroup.lift ev (ordinaryWord w)=1 ↔
      ∃vs:List (FreeGroup T),vs.length ≤ L*w.length ∧ (∀v∈vs,SignedConjugate rels v) ∧ ordinaryWord w=vs.prod) :
    Group.IsFinitelyPresented G := by
  classical
  let _ : Finite T := finite_of_list m.letters m.all
  let p := FreeGroup.lift ev
  have eval (w:List T) : p ((w.map FreeGroup.of).prod)=read ev w := by
    induction w with
    | nil => exact map_one p
    | cons t w ih => simp only [List.map_cons,List.prod_cons,map_mul,ih]; exact congrArg (· * read ev w) (FreeGroup.lift_apply_of ..)
  have sur : Function.Surjective p := by
    intro g
    obtain ⟨w,hw⟩ := m.generates g
    exact ⟨_,(eval w).trans hw⟩
  let R : Set (FreeGroup T) := {r | r∈rels}
  let N := Subgroup.normalClosure R
  have ker : p.ker = N := by
    apply le_antisymm
    · intro x hx
      obtain ⟨w,rfl⟩ := OrdinaryIntegral.spelling_exists x
      obtain ⟨vs,_,inside,eq⟩ := (dehn w).mp hx
      rw [eq]
      apply N.list_prod_mem
      intro v hv
      obtain ⟨r,hr,g,h|h⟩ := inside v hv
      · rw [h]; exact Subgroup.Normal.conj_mem (inferInstance:N.Normal) r (Subgroup.subset_normalClosure hr) g
      · rw [h]; exact Subgroup.Normal.conj_mem (inferInstance:N.Normal) r⁻¹ (N.inv_mem (Subgroup.subset_normalClosure hr)) g
    · exact Subgroup.normalClosure_le_normal (fun r hr=>valid r hr)
  let pres := Group.Presentation.ofFreeGroupHom p sur R ker
  exact pres.isFinitelyPresented rels.finite_toSet

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.finite_presentation_of_dehn
