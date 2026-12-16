import WellNestedWordProblem.AnnulusSplitting.CutInput
import WNGeometrySchreierComponentColor
import WNGeometryCyclicEndpoints

/-! A cyclic subgroup with at least three relative ends gives a multivalent
cut pair in the ordinary boundary. The resulting multiband splitting
uses local connectedness, which follows from the no-global-cut-point
input already present in the classification. -/
namespace WellNestedWordProblem.Classification

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.CyclicStabilizers
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.RelativeSurfaceMaps
attribute [local instance] WNPlane.projectInstance

private theorem group_agrees {G : Type} [Group G] :
    Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl

/-- In the multiband case, the three relative ends give a cyclic
splitting as soon as the ordinary boundary is locally connected. -/
theorem cyclicSplitting_of_three_relative_ends {G : Type} [Group G] [Infinite G] {T : Type} {ev : T → G}
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (one : OneEnded ev)
    [LocallyConnectedSpace (Boundary (wordDistance m) (1 : G))]
    (a : G) (injective : Function.Injective (fun z : ℤ => a^z)) (three : ThreeRelativeEnds m a) :
    CyclicSplitting G := by
  let _ := connected_boundary m C hyp one
  have ii : (letI := Electric.Combing.toGroup G; Function.Injective (fun z : ℤ => a^z)) :=
    (congrArg (fun S : Group G => letI := S; Function.Injective (fun z : ℤ => a^z)) group_agrees).mpr injective
  have torsionFree : (letI := Electric.Combing.toGroup G; ∀ g : G, IsOfFinOrder g → g = 1) :=
    (congrArg (fun S : Group G => letI := S; ∀ g : G, IsOfFinOrder g → g = 1) group_agrees).mpr tf
  obtain ⟨p,q,ne,pos,neg⟩ := signed_power_endpoints m C hyp ii
  obtain ⟨F,components,distinct,large⟩ := three
  have boundaryThree := Schreier.threeComponents_of_three_infinite_schreier_components
    m C hyp pos neg ii F components distinct large
  exact subdivide_cyclic (multiband_action m C hyp ne ii pos neg boundaryThree) torsionFree

theorem multiband_annulus_of_no_global_cut_points (noCut : OneEndedBoundaryHasNoGlobalCutPoints) :
    MultiBandAnnulusInput := by
  intro G _ _ T ev m C hyp tf one a injective three
  let _ := locally_connected_of_uncut m C hyp one (noCut G m C hyp tf one)
  exact cyclicSplitting_of_three_relative_ends m C hyp tf one a injective three

theorem algebraic_annulus_of_surface_type_and_no_global_cut_points
    (surface : SurfaceTypeAnnulusInput) (noCut : OneEndedBoundaryHasNoGlobalCutPoints) : AlgebraicAnnulus :=
  algebraic_annulus_of_multiband_and_surface_type (multiband_annulus_of_no_global_cut_points noCut) surface

/-- The classification can use just the surface-type case of the
annulus theorem, together with its other existing inputs. -/
theorem classification_of_prime_torsion_separation_hierarchy_and_surface_type {G : Type} [Group G] [Group.FG G]
    {T : Type} {ev : T → G} (m : Marking ev) (separate : PrimeTorsionSeparation m)
    (accessibility : FiniteCyclicHierarchy.Existence) (surfaces : Relative.Existence)
    (noCut : OneEndedBoundaryHasNoGlobalCutPoints) (surfaceType : SurfaceTypeAnnulusInput) :
    HasWellNestedWordProblem G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H :=
  classification_of_prime_torsion_separation_and_hierarchy m separate accessibility surfaces noCut
    (algebraic_annulus_of_surface_type_and_no_global_cut_points surfaceType noCut)

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.cyclicSplitting_of_three_relative_ends
#print axioms WellNestedWordProblem.Classification.multiband_annulus_of_no_global_cut_points
#print axioms WellNestedWordProblem.Classification.algebraic_annulus_of_surface_type_and_no_global_cut_points
#print axioms WellNestedWordProblem.Classification.classification_of_prime_torsion_separation_hierarchy_and_surface_type
