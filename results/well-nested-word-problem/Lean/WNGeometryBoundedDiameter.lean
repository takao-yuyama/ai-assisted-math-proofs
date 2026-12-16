import WNGeometryElectricBallCover

/-! Bounded electric diameter already gives a finite-index virtually
free subgroup using a single one of the electric ball covers. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem index_of_right_cover {X:Type} [Group X] (H:Subgroup X) (rs:List X) (cover:∀x,∃r∈rs,x*r⁻¹∈H) : H.FiniteIndex := by
  classical
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  let project (r:{r:X // r∈rs}) : X⧸H := ↑r.val⁻¹
  apply Finite.of_surjective project
  intro q
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨r,hr,mem⟩ := cover x⁻¹
  refine ⟨⟨r,hr⟩,QuotientGroup.eq.mpr ?_⟩
  change (r⁻¹)⁻¹*x∈H
  simpa using H.inv_mem mem

theorem finite_electric_diameter (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (bounded:∃R,∀x,(metric m P).d 1 x≤R) : MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G := by
  obtain ⟨R,cap⟩ := bounded
  obtain ⟨H,_,fre,rs,cover⟩ := electric_ball_cover m P sound big embedded C hyp R
  let _ : H.FiniteIndex := index_of_right_cover H rs (fun x=>cover x (cap x))
  exact WNPlane.finite_index_extension H fre

#print axioms finite_electric_diameter
end WellNestedWordProblem.Geometry.Quasiconvex
