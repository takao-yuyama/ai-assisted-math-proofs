import WellNestedWordProblem.RelativeSurfaceMaps.RigidReplacement
import WellNestedWordProblem.RelativeSurfaceMaps.ComponentTrees
import WellNestedWordProblem.RelativeSurfaceMaps.ComponentPeripheralMap
import WellNestedWordProblem.RelativeSurfaceMaps.RetainedOrbitLabels

/-! Each original peripheral component receives exactly the prescribed
total degree from the component maps of the rigid replacement. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open Function MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.RelativeSurfaceMaps.Relative
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V P : Type} [Group G] [MulAction G P] {t : Rooted V} {a : Action G V t}
variable {d : Domain a} {M : PartialMatching d} (B : Placement M)
variable (site : P → V) (move : ∀ (g : G) (p : P), site (g • p) = a.act g (site p))

namespace Placement

abbrev PeripheralLift :=
  letI := vertexMulAction a
  letI := B.sheetAction
  Peripherals.Lift site move B.frame B.keep

abbrev ComponentPeripheral (c : B.Components) :=
  letI := vertexMulAction a
  letI := B.sheetAction
  Peripherals.InComponent site move B.frame B.keep B.lifted c

abbrev ComponentPeripheralOrbit (c : B.Components) :=
  letI := vertexMulAction a
  letI := B.sheetAction
  letI := Peripherals.inComponentAction site move B.frame B.frame_move B.keep B.lifted B.lifted_move c
  MulAction.orbitRel.Quotient (B.ComponentGroup c) (B.ComponentPeripheral site move c)

def componentPeripheralOrbits :
    letI := vertexMulAction a
    letI := B.sheetAction
    letI := Peripherals.markedAction site move B.frame B.frame_move B.keep
    (Σ q : B.ComponentOrbit, B.ComponentPeripheralOrbit site move q.out) ≃
      MulAction.orbitRel.Quotient G (B.PeripheralLift site move) := by
  letI := vertexMulAction a
  letI := B.sheetAction
  letI := Peripherals.markedAction site move B.frame B.frame_move B.keep
  letI := B.componentAction
  exact orbitFibers (Peripherals.componentOf site move B.frame B.keep B.lifted)
    (Peripherals.componentOf_move site move B.frame B.frame_move B.keep B.lifted B.lifted_move)

theorem component_peripheral_orbits_out
    (q : B.ComponentOrbit) (j : B.ComponentPeripheralOrbit site move q.out) :
    letI := vertexMulAction a
    letI := B.sheetAction
    letI := Peripherals.markedAction site move B.frame B.frame_move B.keep
    B.componentPeripheralOrbits site move ⟨q, j⟩ = ⟦j.out.val⟧ := by
  letI := vertexMulAction a
  letI := B.sheetAction
  letI := Peripherals.markedAction site move B.frame B.frame_move B.keep
  calc
    _ = B.componentPeripheralOrbits site move ⟨q, Quotient.mk _ j.out⟩ :=
      congrArg (fun z => B.componentPeripheralOrbits site move ⟨q, z⟩) j.out_eq.symm
    _ = _ := rfl

end Placement

variable (d)
variable [Fintype (Orbit a)] [Fintype (EdgeClass a)]
variable (rigid : Orbit a → Prop) (R : Placement (replacement d rigid))
variable (nonrigid : ∀ p : P, ¬ rigid (orbitOf a (site p)))

theorem replacement_peripheral_orbit_label (p : R.PeripheralLift site move) :
    letI := vertexMulAction a
    letI := R.sheetAction
    letI := Peripherals.markedAction site move R.frame R.frame_move R.keep
    ((replacementPeripheralOrbits d rigid R site move nonrigid).symm ⟦p⟧).1 = ⟦p.val.2⟧ := by
  letI := vertexMulAction a
  letI := R.sheetAction
  letI := Peripherals.markedAction site move R.frame R.frame_move R.keep
  let listed := Peripherals.peripheralLiftOrbits site move R.frame R.frame_move _
    R.vertexMark (fun q => R.unique (vertexClasses a q))
  change (listed.symm (Quotient.mk _ p)).1 = _
  exact retained_vertex_orbits_label (R.frame ∘ site) (Peripherals.marked_frame_move site move R.frame R.frame_move)
    _ _ _ p

set_option maxHeartbeats 1900000 in
/-- The degree-one maps of the components have a boundary enumeration
which preserves the target port. In particular each target port is
covered exactly the common number of times. -/
theorem replacement_component_maps {I : Type}
    (nonrigid : ∀ p : P, ¬ rigid (orbitOf a (site p))) (target : I → G) (base : I → P)
    (names : Bijective (fun i => (⟦base i⟧ : MulAction.orbitRel.Quotient G P)))
    (stab : ∀ i, MulAction.stabilizer G (base i) = Subgroup.zpowers (target i)) :
    letI := vertexMulAction a
    letI := R.sheetAction
    ∃ (rim : ∀ q : R.ComponentOrbit,
        R.ComponentPeripheralOrbit site move q.out → R.ComponentGroup q.out)
      (f : ∀ q, Hom target (rim q))
      (labels : (Σ q : R.ComponentOrbit, R.ComponentPeripheralOrbit site move q.out) ≃
        I × Fin (fullDegree d rigid)),
      (∀ q, (f q).hom = (R.ComponentGroup q.out).subtype) ∧
        (∀ q j, (f q).degree j = 1) ∧
        (∀ q j, Peripherals.forget site move R.frame R.keep R.lifted q.out j.out =
          (f q).turn j • base ((f q).port j)) ∧
        (∀ z : Σ q : R.ComponentOrbit, R.ComponentPeripheralOrbit site move q.out,
          (labels z).1 = (f z.1).port z.2) ∧
        ∀ i, Nat.card {z : Σ q : R.ComponentOrbit, R.ComponentPeripheralOrbit site move q.out //
          (f z.1).port z.2 = i} = fullDegree d rigid := by
  letI := vertexMulAction a
  letI := R.sheetAction
  letI := Peripherals.markedAction site move R.frame R.frame_move R.keep
  let ports := Equiv.ofBijective (fun i => (⟦base i⟧ : MulAction.orbitRel.Quotient G P)) names
  have onto (p : P) : ∃ (i : I) (g : G), p = g • base i := by
    obtain ⟨i, hit⟩ := names.surjective (⟦p⟧ : MulAction.orbitRel.Quotient G P)
    obtain ⟨g, eq⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hit.symm))
    exact ⟨i, g, eq.symm⟩
  choose rim f incl degree at_ using fun q : R.ComponentOrbit =>
    Peripherals.component_peripheral_map site move R.frame R.frame_move R.keep R.lifted R.lifted_move
      q.out R.sheet_fixed target base stab onto
  let order := (R.componentPeripheralOrbits site move).trans
    (replacementPeripheralOrbits d rigid R site move nonrigid).symm
  let labels := order.trans (Equiv.prodCongr ports.symm (Equiv.refl _))
  have label_at (z : Σ q : R.ComponentOrbit, R.ComponentPeripheralOrbit site move q.out) :
      (labels z).1 = (f z.1).port z.2 := by
    rcases z with ⟨q, j⟩
    change ports.symm (order ⟨q, j⟩).1 = (f q).port j
    apply ports.injective
    rw [ports.apply_symm_apply]
    have named : (order ⟨q, j⟩).1 =
        (⟦Peripherals.forget site move R.frame R.keep R.lifted q.out j.out⟧ :
          MulAction.orbitRel.Quotient G P) := by
      change ((replacementPeripheralOrbits d rigid R site move nonrigid).symm
        (R.componentPeripheralOrbits site move ⟨q, j⟩)).1 = _
      rw [R.component_peripheral_orbits_out]
      exact replacement_peripheral_orbit_label (d := d) (rigid := rigid) (R := R)
        (site := site) (move := move) (nonrigid := nonrigid) j.out.val
    rw [named, at_ q j]
    exact Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨(f q).turn j, rfl⟩))
  refine ⟨rim, f, labels, incl, degree, at_, label_at, ?_⟩
  intro i
  let fibre : {z : Σ q : R.ComponentOrbit, R.ComponentPeripheralOrbit site move q.out //
      (f z.1).port z.2 = i} ≃ Fin (fullDegree d rigid) := {
    toFun z := (labels z.val).2
    invFun k := ⟨labels.symm (i, k), by rw [← label_at, labels.apply_symm_apply]⟩
    left_inv z := by
      apply Subtype.ext
      apply labels.injective
      rw [labels.apply_symm_apply]
      exact Prod.ext ((label_at z.val).trans z.property).symm rfl
    right_inv k := congrArg Prod.snd (labels.apply_symm_apply (i, k)) }
  exact (Nat.card_congr fibre).trans (Nat.card_fin _)

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.componentPeripheralOrbits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_peripheral_orbit_label
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_component_maps
