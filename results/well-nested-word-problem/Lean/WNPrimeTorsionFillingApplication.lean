import WellNestedWordProblem.CubicalGeometry.PrimeQuotientDescent
import WNPrimeTorsionCells
import WellNestedWordProblem.MalnormalSpecialQuotients.GeometricFillingCombination

/-! Exact terminal detection needed for the classification. Only the
prime-order elements in images of cell stabilizers of the original
wall action need to survive another finite quotient. -/

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup

/-- Finite detection on the cell images of a proper cubical filling,
with the actual orbit squares, embedded cubes and flag link data. -/
def PrimeDetectionAfterCubicalFilling : Prop :=
  ∀ {G A : Type} [GroupLaw G] [GroupLaw A] {seeds : List (Set G)}
    (disc : Discrete seeds) (L : LocalFamily seeds) (π : G →* A), Function.Surjective π →
    (∃ (B : Type) (e : B → A) (v : Marking e) (δ : ℕ), Rips.FourPoint (wordDistance v) δ) →
    (∀ c : Finset (Orientation seeds), Good c → Finite ((stabilizer c).map π)) →
    CubicalOrbitLoops seeds disc π.ker → CellsEmbedded seeds π.ker →
    OrbitLinkFlag seeds disc π.ker → (∀ k, (germSystem disc).UniqueClique π.ker k) →
    ∀ i : L.cells, ∀ a ∈ (stabilizer i.val).map π, (orderOf a).Prime →
      ∃ N : FiniteIndexNormalSubgroup A, a ∉ N

end WellNestedWordProblem.Geometry.Walls.CubicalCenter

namespace WellNestedWordProblem.Classification

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls.CubicalCenter WellNestedWordProblem.MalnormalSpecialQuotients WNPlane
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [originalGroup : Group G] {ev : T → G}

set_option maxHeartbeats 1000000 in
/-- Fill the finite special models and separate the prime-order elements
of the resulting finite cell images. The same finite-index normal
subgroup then excludes every nonidentity torsion element of the source. -/
theorem prime_torsion_of_filled_models
    (fill : SpecialFillingForMarkedModels) (detect : PrimeDetectionAfterCubicalFilling)
    (m : Marking ev) (wp : HasWellNestedWordProblem G) : PrimeTorsionSeparation m := by
  have lang := (hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mp wp
  have filling : SpecialModelFilling := special_model_filling_of_finite_models (special_filling_of_marked_models fill)
  obtain ⟨seeds,disc,⟨L⟩,quotient⟩ := grammar_special_filling filling m lang
  obtain ⟨A,law,quot⟩ := quotient ∅
  let _ := law
  let _ : Group A := @Electric.Combing.toGroup A law
  obtain ⟨π,surjective,hyper,images,_,free,loops,embed,flag,cliques⟩ := quot
  have visible := detect disc L π surjective hyper images loops embed flag cliques
  obtain ⟨N,torsionfree⟩ := torsionfree_cover_of_prime_cell_images L π
    (fun i => images _ (L.good i.val i.property)) free visible
  let coverProperty (gr : Group G) : Prop :=
    let _ := gr
    ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧ ∀ x ∈ K, IsOfFinOrder x → x = 1
  let converted := @Electric.Combing.toGroup G (WNPlane.projectLaw G)
  have raw : coverProperty converted := by
    let _ := converted
    exact ⟨N.toSubgroup,N.isNormal',N.isFiniteIndex',torsionfree⟩
  have group_eq : converted = originalGroup := Group.ext rfl
  have actual : coverProperty originalGroup := Eq.mp (congrArg coverProperty group_eq) raw
  intro C hyp _
  exact (@HyperbolicTorsion.torsionfree_index_iff_prime_separation G T originalGroup ev m C hyp).mp actual

/-- The filled hierarchy reduces the local model preservation input to
cubical combination. Detection of prime-order elements in the final
cubical quotient remains a separate hypothesis. -/
theorem prime_torsion_using_tree_combination
    (combine : AlmostMalnormalTreeCombination) (detect : PrimeDetectionAfterCubicalFilling)
    (m : Marking ev) (wp : HasWellNestedWordProblem G) : PrimeTorsionSeparation m :=
  prime_torsion_of_filled_models
    (marked_model_fillings_of_almost_malnormal_combination combine) detect m wp

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.prime_torsion_of_filled_models
#print axioms WellNestedWordProblem.Classification.prime_torsion_using_tree_combination
