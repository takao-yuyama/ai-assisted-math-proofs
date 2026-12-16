import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexLocalModel
import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualMalnormality

/-! The edge groups of a quasiconvex splitting in a finite
special model become malnormal in a single normal finite cover. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup

theorem finite_special_torsionfree {G : Type} [Group G] (h : FiniteSpecialModel G) :
    ∀ x : G, IsOfFinOrder x → x = 1 := by
  obtain ⟨L,V,finiteL,_,E,_,_,X,o,⟨e⟩⟩ := h
  exact (Artin.good_subgroup ((Canonical.loops X o).subtype.comp e.toMonoidHom)
    (Subtype.val_injective.comp e.injective) (Artin.good_artin L E)).2

theorem finite_model_malnormal_refinement {G T I : Type} [GroupLaw G] [Fintype I]
    {ev : T → G} (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (model : FiniteSpecialModel G) (H : I → Subgroup G)
    (qc : ∀ i,∃ Q, IsQuasiconvex m (H i) Q) (K : FiniteIndexNormalSubgroup G) :
    ∃ M : FiniteIndexNormalSubgroup G, M.toSubgroup ≤ K.toSubgroup ∧
      ∀ i,Malnormal ((H i).subgroupOf M.toSubgroup) := by
  have sep (i : I) : Separates (H i) := by
    obtain ⟨Q,h⟩ := qc i
    exact (quasiconvex_special_subgroup m model C Q hyp (H i) h).2
  exact simultaneous_malnormal m C hyp H qc sep K (fun x _ hx => finite_special_torsionfree model x hx)

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_model_malnormal_refinement
