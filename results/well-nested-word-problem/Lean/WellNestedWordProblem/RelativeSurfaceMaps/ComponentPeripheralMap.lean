import WellNestedWordProblem.RelativeSurfaceMaps.RetainedPeripherals
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralOrbitMaps

/-! The actual connected components of the partial sheet forest have
degree-one maps of group pairs into the original marked group. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Peripherals

open Function WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.RelativeSurfaceMaps.Relative

noncomputable section

variable {G X P Ω I : Type} [Group G] [MulAction G X] [MulAction G P] [MulAction G Ω]

variable (site : P → X) (site_move : ∀ (g : G) p, site (g • p) = g • site p)
variable (frame : X → Equiv.Perm Ω)
variable (move : ∀ (g : G) (v : X) (s : Ω), g • frame v s = frame (g • v) s)
variable (keep : MulAction.orbitRel.Quotient G X → Set Ω) (F : Ω → SimpleGraph X)

local notation "D" => retainedGraph (G := G) frame keep F
variable (edgeMove : ∀ (g : G) (s : Ω) {x y : X}, (F s).Adj x y → (F (g • s)).Adj (g • x) (g • y))

set_option maxHeartbeats 1850000 in
/-- A component has one rim for each orbit of retained peripheral
lifts under its stabilizer. Its peripheral degree is one at every rim. -/
theorem component_peripheral_map (c : (D).ConnectedComponent)
    (fix : ∀ (x : X) (g : G), g • x = x → ∀ s : Ω, g • s = s)
    (target : I → G) (base : I → P)
    (target_stabilizer : ∀ i, MulAction.stabilizer G (base i) = Subgroup.zpowers (target i))
    (target_orbits : ∀ p : P, ∃ (i : I) (g : G), p = g • base i) :
    letI := retainedAction frame move keep
    letI := partAction D (preserves_retained frame move keep F edgeMove)
    let K := MulAction.stabilizer G c
    letI := inComponentAction site site_move frame move keep F edgeMove c
    let J := MulAction.orbitRel.Quotient K (InComponent site site_move frame keep F c)
    ∃ (rim : J → K) (f : Hom target rim),
      f.hom = K.subtype ∧ (∀ j, f.degree j = 1) ∧
      ∀ j, forget site site_move frame keep F c j.out = f.turn j • base (f.port j) := by
  let _ := retainedAction frame move keep
  let _ := partAction D (preserves_retained frame move keep F edgeMove)
  let K := MulAction.stabilizer G c
  let _ := inComponentAction site site_move frame move keep F edgeMove c
  obtain ⟨injective, equivariant, stabilizer⟩ := component_peripherals site site_move frame move keep F edgeMove c fix
  have distinctOut (i j : MulAction.orbitRel.Quotient K (InComponent site site_move frame keep F c))
      (g : K) (eq : g • i.out = j.out) : i = j := by
    have orbitEq : MulAction.orbitRel K (InComponent site site_move frame keep F c) j.out i.out :=
      MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, eq⟩)
    exact (i.out_eq.symm.trans ((Quotient.sound orbitEq).symm.trans j.out_eq))
  exact exists_hom_of_peripheral_orbits target base Quotient.out
    (forget site site_move frame keep F c) equivariant injective distinctOut target_stabilizer
    (fun j => stabilizer j.out) (fun j => target_orbits (forget site site_move frame keep F c j.out))

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Peripherals

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Peripherals.component_peripheral_map
