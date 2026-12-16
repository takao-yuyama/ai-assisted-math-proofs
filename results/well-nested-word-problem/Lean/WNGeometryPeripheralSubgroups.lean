import WNGeometryPeripheralQuasiconvex
import WNGeometryPeripheralSeparation

/-! The subgroup data needed at each peripheral enlargement, for the
actual peripheral subgroups arising from the direction family. -/
namespace WellNestedWordProblem.Geometry.PeripheralQuasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative
open WellNestedWordProblem.Geometry.Electric (peripheralSubgroup HyperbolicallyEmbedded)
open WellNestedWordProblem.Geometry.Itineraries (SoundReps)
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
attribute [local instance] Electric.Combing.toGroup

private theorem residue_mem (P : Presentation A) (sound : SoundReps A P)
    (j:J) (r:G) (hr:r∈P.reps j) : r∈peripheralSubgroup P j := by
  have h := sound j false r hr 0
  change Peripheral A j r
  simpa [label,sign,MullerSchupp.CyclicWeightCoordinates.zpow,MullerSchupp.ParentCosets.pow] using h

theorem generator_mem (P : Presentation A) (sound : SoundReps A P) (j:J) :
    A.gen (A.base j)∈peripheralSubgroup P j := by
  obtain ⟨f,r,hr,n,_⟩ := P.spell j 1 (P.subgroup j).unit
  have h := sound j false r hr 1
  have e : A.gen (A.base j)*r∈peripheralSubgroup P j := by
    change Peripheral A j (GroupLaw.mul (A.gen (A.base j)) r)
    simpa [label,sign,MullerSchupp.CyclicWeightCoordinates.zpow,MullerSchupp.ParentCosets.pow] using h
  simpa using (peripheralSubgroup P j).mul_mem e ((peripheralSubgroup P j).inv_mem (residue_mem P sound j r hr))

/-- The prescribed cyclic axis, as an actual subgroup of the peripheral,
has finite index. -/
theorem cyclic_index (P : Presentation A) (sound : SoundReps A P) (j:J) :
    (Subgroup.zpowers (⟨A.gen (A.base j),generator_mem P sound j⟩:peripheralSubgroup P j)).FiniteIndex := by
  classical
  let H := peripheralSubgroup P j
  let a : H := ⟨A.gen (A.base j),generator_mem P sound j⟩
  let C := Subgroup.zpowers a
  let rep (r : {r:G // r∈P.reps j}) : H := ⟨r.1⁻¹,H.inv_mem (residue_mem P sound j r.1 r.2)⟩
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun r => (rep r : H ⧸ C))
  intro q
  induction q using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨f,r,hr,n,sp⟩ := P.spell j x.val⁻¹ (H.inv_mem x.property)
    let z := sign f (n:Int)
    change x.val⁻¹=MullerSchupp.CyclicWeightCoordinates.zpow a.val z*r at sp
    rw [Electric.Combing.integerPower] at sp
    refine ⟨⟨r,hr⟩,Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)⟩
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨-z,Subtype.ext ?_⟩
    change a.val^(-z)=(r⁻¹)⁻¹*x.val
    rw [zpow_neg]
    have e := congrArg Inv.inv sp
    simp only [inv_inv,mul_inv_rev] at e
    rw [e]; group

theorem peripheral_data (m : Marking ev) (P : Presentation A) (sound : SoundReps A P)
    (big : Powers.BigPowers A.gen) (embedded : HyperbolicallyEmbedded m P) (j:J) :
    (∃ Q : Nat,IsQuasiconvex m (peripheralSubgroup P j) Q) ∧
    ∀ D : Subgroup (peripheralSubgroup P j), Finite D →
      ∀bad : List (peripheralSubgroup P j), (∀x∈bad,x∉D) →
        ∃ H : Subgroup (peripheralSubgroup P j),H.FiniteIndex ∧ D≤H ∧ ∀x∈bad,x∉H := by
  refine ⟨peripheral m P big embedded j (generator_mem P sound j),?_⟩
  intro D h bad outside
  let C := Subgroup.zpowers (⟨A.gen (A.base j),generator_mem P sound j⟩:peripheralSubgroup P j)
  let _ : C.FiniteIndex := cyclic_index P sound j
  exact PeripheralSeparation.avoid_keeping C D bad outside

#print axioms peripheral_data
end WellNestedWordProblem.Geometry.PeripheralQuasiconvex
