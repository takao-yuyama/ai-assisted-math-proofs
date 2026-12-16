import WellNestedWordProblem.CubicalGeometry.FillingBoundedCosets
import WellNestedWordProblem.CubicalGeometry.FillingConfigurationImages

/-! A sufficiently long peripherally finite compatible filling
cannot increase the height of an arbitrary given finite family.
Every configuration with infinite pointwise stabilizer is the
translate of a projected configuration of at least the same size
whose stabilizer still has infinite image. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev:T→G} {m:Marking ev} {P:I→Subgroup G} {H:J→Subgroup G}

theorem height_nonincrease [Fintype I] [Fintype J] [DecidableEq (Coset H)] (C Q S:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (qc:∀i,IsQuasiconvex m (P i) Q) (qh:∀j,IsQuasiconvex m (H j) S)
    (am:∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i) :
    ∃d:Nat,∀{A:Type} [GroupLaw A] {N:(i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
      ∀(π:G→*A),Function.Surjective π → π.ker=Subgroup.normalClosure (relations P N) →
        (∀i,Finite ((π.comp (P i).subtype).range)) → (∀j,Compatible P N (H j)) →
        ∀[DecidableEq (Coset (fun j=>(H j).map π))] (c:Finset (Coset (fun j=>(H j).map π))),
          Infinite (pointwise A c) → ∃g:A,∃s:Finset (Coset H),g • s.image (projectCoset H π)=c ∧
            c.card≤s.card ∧ Infinite ((pointwise G s).map π) := by
  classical
  obtain ⟨d1,R,thin⟩ := projected_phase_thin C Q hyp qc am
  obtain ⟨d2,U,convex⟩ := projected_phase_convex C Q S hyp qc qh am
  let pool := boundedPool m H (U+2*R)
  obtain ⟨d3,images⟩ := configuration_depth C Q hyp qc (fun j=>⟨S,qh j⟩) am pool
  refine ⟨max d1 (max d2 d3),?_⟩
  intro A _ N norm deep π onto ker finite_ ok dec c live
  let v:=imageMarking m P π onto finite_
  let o:=ordinaryImage m π onto
  have dt := deep.mono (Nat.le_max_left ..)
  have dc := (deep.mono (Nat.le_max_right ..)).mono (Nat.le_max_left ..)
  have di := (deep.mono (Nat.le_max_right ..)).mono (Nat.le_max_right ..)
  have thin' := thin norm dt π ker v o
  have close := convex norm dc π ker (fun i j=>ok j i) v o
  obtain ⟨a,s,sub,moved⟩ := translate_pool m π v o R U thin' (relative_le_ordinary m P π o v) close c live
  have eq:=images norm di π onto ker ok s sub
  have inv : a⁻¹ • c=s.image (projectCoset H π) := by rw [←moved,inv_smul_smul]
  have many:=smul_infinite A a⁻¹ c live
  rw [inv,←eq] at many
  refine ⟨a,s,moved,?_,many⟩
  rw [←moved,Finset.card_smul_finset]
  exact Finset.card_image_le

#print axioms height_nonincrease
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

