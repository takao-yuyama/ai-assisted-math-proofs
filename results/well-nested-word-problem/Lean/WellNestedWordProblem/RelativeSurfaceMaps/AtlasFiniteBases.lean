import WellNestedWordProblem.RelativeSurfaceMaps.BuildPhysicalAtlas
import WellNestedWordProblem.RelativeSurfaceMaps.FiniteVertexBasis
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] [Group.FG G] {t : Rooted V} {a : Action G V t} (A : Atlas a)

/-- A finite basis exists for every free vertex group of the actual
splitting. The sizes are not added as assumptions to accessibility. -/
theorem choose_finite_bases (free : ∀ v, IsFreeGroup (Fix a v)) :
    ∃ (X : Orbit a → Type) (_ : ∀ v, Fintype (X v)) (_ : ∀ v, DecidableEq (X v)),
      Nonempty (∀ v, Fix a (A.domain.point v) ≃* FreeGroup (X v)) := by
  classical
  let H (o : Orbit a) := Fix a (A.domain.point o)
  let _ : ∀ o, IsFreeGroup (H o) := fun o => free (A.domain.point o)
  let X (o : Orbit a) := IsFreeGroup.Generators (H o)
  let b (o : Orbit a) : H o ≃* FreeGroup (X o) := IsFreeGroup.toFreeGroup (H o)
  have fin (o : Orbit a) : Finite (X o) :=
    RigidCopies.finite_vertex_basis A.domain o A.gen A.spans (b o) A.no A.edges
  exact ⟨X, fun o => @Fintype.ofFinite (X o) (fin o), fun _ => Classical.decEq _, ⟨b⟩⟩

#print axioms choose_finite_bases
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
