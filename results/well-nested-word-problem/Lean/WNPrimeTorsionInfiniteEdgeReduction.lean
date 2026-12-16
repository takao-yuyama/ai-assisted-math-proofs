import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteEdgeSpecialCombination
import WellNestedWordProblem.MalnormalSpecialQuotients.CollapseRedundantEdge
import WNPrimeTorsionRankInduction
import WellNestedWordProblem.AnnulusSplitting.SurfaceType

/-! The finite and collapsed single-edge cases need no further
combination theorem. It suffices to combine the proper infinite
edge stabilizers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] WNPlane.projectInstance

def InfiniteProperEdgeCombination : Prop :=
  ∀ {A G V T : Type} [Group A] [Group G] {gen : T → A},
    letI := WNPlane.projectLaw A
    ∀ (m : Marking gen) (C : ℕ), Rips.FourPoint (wordDistance m) C →
      ∀ (f : G →* A), Function.Injective f →
        (∃ R, SetConvex (wordDistance m) (f.range : Set A) R) →
        ∀ (X : SimpleGraph V) [MulAction G V],
          X.IsTree → ∀ _moves : WNPlane.TreeAction.Preserves G X,
          WithoutInversions G X → Cocompact (A := G) X →
          ∀ {u v : V}, X.Adj u v →
            (∀ x y, X.Adj x y → Cross G u v x y) →
            Infinite (edgeGroup G u v) →
            edgeGroup G u v ≠ MulAction.stabilizer G u →
            edgeGroup G u v ≠ MulAction.stabilizer G v →
            (∀ x y, X.Adj x y →
              (∃ R, SetConvex (wordDistance m) ((edgeGroup G x y).map f : Set A) R) ∧
              ∀ g : G, Infinite (edgeGroup G x y ⊓
                (edgeGroup G x y).map (MulAut.conj g).toMonoidHom : Subgroup G) →
                g ∈ edgeGroup G x y) →
            (∀ v : V, VirtualFiniteSpecialModel (MulAction.stabilizer G v)) →
            VirtualFiniteSpecialModel G

theorem single_edge_combination_of_infinite_proper_edge (combine : InfiniteProperEdgeCombination) :
    AlmostMalnormalSingleEdgeCombination := by
  intro A G V T ambient group gen m C hyper f inj qc X action tree moves safe compact single data model
  obtain ⟨u,v,edge,transport⟩ := single
  by_cases finite : Finite (edgeGroup G u v)
  · let _ := finite
    exact finite_edge_one_orbit_combination tree moves safe edge transport model
  have infinite := not_finite_iff_infinite.mp finite
  by_cases collapsedV : edgeGroup G u v = MulAction.stabilizer G v
  · exact single_edge_virtual_model_of_collapsed_infinite_edge tree edge transport infinite collapsedV
      (data u v edge).2 (model u)
  by_cases collapsedU : edgeGroup G u v = MulAction.stabilizer G u
  · have reverse : edgeGroup G v u = edgeGroup G u v := inf_comm ..
    have transport' (x y : V) (adj : X.Adj x y) : Cross G v u x y := by
      obtain ⟨g,h|h⟩ := transport x y adj
      · exact ⟨g,.inr ⟨h.2,h.1⟩⟩
      · exact ⟨g,.inl ⟨h.2,h.1⟩⟩
    exact single_edge_virtual_model_of_collapsed_infinite_edge tree edge.symm transport'
      (reverse.symm ▸ infinite) (reverse.trans collapsedU) (data v u edge.symm).2 (model v)
  exact combine m C hyper f inj qc X tree moves safe compact edge transport infinite collapsedU collapsedV data model

end WellNestedWordProblem.MalnormalSpecialQuotients

namespace WellNestedWordProblem.Classification

open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients WNPlane
attribute [local instance] WNPlane.projectInstance

theorem prime_torsion_of_infinite_proper_edge_combination {G T : Type} [Group G] {ev : T → G}
    (combine : InfiniteProperEdgeCombination) (m : Marking ev) (wp : HasWellNestedWordProblem G) :
    PrimeTorsionSeparation m :=
  prime_torsion_of_single_edge_combination (single_edge_combination_of_infinite_proper_edge combine) m wp

theorem classification_of_infinite_proper_edge_combination {G T : Type} [Group G] [Group.FG G] {ev : T → G}
    (combine : InfiniteProperEdgeCombination) (m : Marking ev)
    (accessibility : FiniteCyclicHierarchy.Existence) (surfaces : WellNestedWordProblem.RelativeSurfaceMaps.Relative.Existence)
    (noCut : OneEndedBoundaryHasNoGlobalCutPoints) :
    HasWellNestedWordProblem G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H := by
  refine ⟨fun wp=>?_,hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup⟩
  exact (classification_of_prime_torsion_separation_hierarchy_and_boundary m
    (prime_torsion_of_infinite_proper_edge_combination combine m wp) accessibility surfaces noCut).mp wp

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.single_edge_combination_of_infinite_proper_edge
#print axioms WellNestedWordProblem.Classification.prime_torsion_of_infinite_proper_edge_combination
#print axioms WellNestedWordProblem.Classification.classification_of_infinite_proper_edge_combination
