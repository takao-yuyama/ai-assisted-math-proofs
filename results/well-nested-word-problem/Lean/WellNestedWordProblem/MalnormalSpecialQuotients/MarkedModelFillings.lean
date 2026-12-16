import WellNestedWordProblem.MalnormalSpecialQuotients.SpecialFillingReduction
import WellNestedWordProblem.MalnormalSpecialQuotients.IntrinsicGeometry

/-! Local filling on a finite special model can use an intrinsic
hyperbolic word marking throughout the double-dot hierarchy. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WNPlane
attribute [local instance] WNPlane.projectInstance Electric.Combing.toGroup

/-- Form of special-model filling after supplying the intrinsic
metrics on the finite special model and its peripherals. -/
def SpecialFillingForMarkedModels : Prop :=
  ∀ {H T I : Type} [Group H] [Fintype I] {ev : T → H} (n : Marking ev) (C : ℕ),
    Rips.FourPoint (wordDistance n) C → FiniteSpecialModel H →
    ∀ P : I → Subgroup H, (∀ i, ∃ Q, SetConvex (wordDistance n) (P i : Set H) Q) →
      (∀ i j (g : H), Infinite (P i ⊓ (P j).map (MulAut.conj g).toMonoidHom : Subgroup H) →
        i = j ∧ g ∈ P i) → Cover.FillingModels P

theorem special_filling_of_marked_models (fill : SpecialFillingForMarkedModels) :
    SpecialFillingForFiniteModels := by
  intro A H T I ambient group finite ev m C hyp f inj core model P periph almostMalnormal
  obtain ⟨Q,convex⟩ := core
  let _ : Group.FG f.range := (Group.fg_iff_subgroup_fg _).mpr (finite_generators m f.range Q convex)
  let iso := MonoidHom.ofInjective inj
  let _ : Group.FG H := Group.fg_of_surjective (f := iso.symm.toMonoidHom) iso.symm.surjective
  obtain ⟨U,gen,⟨mark⟩⟩ := fg_marking H
  let n := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mark
  obtain ⟨J,geometry,induced⟩ := intrinsic_geometry_of_quasiconvex_range m n f inj C Q hyp convex
  apply fill n J geometry model P _ almostMalnormal
  intro i
  obtain ⟨R,q⟩ := periph i
  exact induced (P i) R q

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.special_filling_of_marked_models
