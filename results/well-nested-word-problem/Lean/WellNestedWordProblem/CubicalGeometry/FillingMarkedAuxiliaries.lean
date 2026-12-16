import WellNestedWordProblem.MalnormalSpecialQuotients.CoverAuxiliaryGeometry
import WellNestedWordProblem.CubicalGeometry.FillingQuotientHyperbolic
import WellNestedWordProblem.CubicalGeometry.FillingImageQuasiconvex

/-! Deep peripherally finite fillings retain a finite hyperbolic
marking with uniform quasiconvex images of the chosen full groups. -/

namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup WNPlane.projectInstance

variable {G T I J : Type} [GroupLaw G] {ev : T → G}
variable (P : I → Subgroup G) (H : J → Subgroup G) (n : Marking ev)

theorem finite_marked_quotients_with_auxiliaries [Fintype I] [Fintype J]
    (C Q S : ℕ) (hyp : Rips.FourPoint (wordDistance n) C)
    (qc : ∀ i, IsQuasiconvex n (P i) Q) (qh : ∀ j, IsQuasiconvex n (H j) S)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) →
      i = j ∧ r ∈ P i)
    (full : ∀ j, TreeFilling.Full P (H j)) (covers : ∀ i, FiniteTorsionCovers (P i)) :
    ∃ U : (i : I) → FiniteIndexNormalSubgroup (P i),
      ∀ (N : (i : I) → Subgroup (P i)), (∀ i, (N i).Normal) → (∀ i, (N i).FiniteIndex) →
        (∀ i, N i ≤ (U i).toSubgroup) →
      let K := Subgroup.normalClosure (relations P N)
      let π := QuotientGroup.mk' K
      letI := WNPlane.projectLaw (G ⧸ K)
      ∃ (V : Type) (gen : V → G ⧸ K) (v : Marking gen) (δ R : ℕ),
        Rips.FourPoint (wordDistance v) δ ∧ ∀ j, SetConvex (wordDistance v) ((H j).map π : Set _) R := by
  obtain ⟨d₁,δ,geometry⟩ := quotient_hyperbolic (m := n) C Q hyp qc am
  obtain ⟨d₂,R,aux⟩ := image_quasiconvex (m := n) C Q S hyp qc qh am
  obtain ⟨U,depth⟩ := DoubleDot.Stage.finite_threshold_of_depth n P (max d₁ d₂) covers
  refine ⟨U,?_⟩
  intro N normal finite small
  let K := Subgroup.normalClosure (relations P N)
  let π := QuotientGroup.mk' K
  let _ : GroupLaw (G ⧸ K) := WNPlane.projectLaw _
  let _ (i : I) := normal i
  let _ (i : I) := finite i
  have ker : π.ker = K := QuotientGroup.ker_mk' _
  let v := imageMarking n P π (QuotientGroup.mk'_surjective K)
    (fun i => peripheral_image_finite_of_filling P N π ker i)
  have deep := depth small
  have hyper := geometry normal (deep.mono (le_max_left _ _)) π ker v
  have images := aux normal (deep.mono (le_max_right _ _)) π ker
    (fun i j x large a _ => full j i x large a) v
  exact ⟨_,_,v,δ,R,hyper,images⟩

end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

#print axioms WellNestedWordProblem.CubicalGeometry.Depth.FillingWords.finite_marked_quotients_with_auxiliaries
