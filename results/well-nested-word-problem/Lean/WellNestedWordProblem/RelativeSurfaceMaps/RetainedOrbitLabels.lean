import WellNestedWordProblem.RelativeSurfaceMaps.RetainedForest
import WellNestedWordProblem.RelativeSurfaceMaps.ComponentOrbits

/-! The equivalence counting retained lifts remembers the original
orbit through which each vertex or peripheral lift was copied. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open Function WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut

noncomputable section

variable {G X Ω : Type} [Group G] [MulAction G X] [MulAction G Ω]
variable (frame : X → Equiv.Perm Ω)
variable (move : ∀ (g : G) (x : X) (s : Ω), g • frame x s = frame (g • x) s)

local notation "BaseOrbit" => MulAction.orbitRel.Quotient G X

variable (C : MulAction.orbitRel.Quotient G X → Type)
variable (mark : ∀ q, C q → Ω) (inj : ∀ q, Injective (mark q))

private theorem active_orbit_coordinates (i : Σ q, C q) :
    liftedOrbitCoordinates frame move (activeOrbits frame move C mark inj i).val =
      (mark i.1 i.2, i.1) :=
  (liftedOrbitCoordinates frame move).apply_symm_apply (mark i.1 i.2, i.1)

/-- Reading the label of the orbit of an explicit retained vertex
recovers the orbit of its second coordinate. -/
theorem retained_vertex_orbits_label
    (v : retained (G := G) frame (fun q => Set.range (mark q))) :
    letI := retainedAction frame move (fun q => Set.range (mark q))
    ((retainedVertexOrbits frame move C mark inj).symm (Quotient.mk _ v)).1 = (⟦v.val.2⟧ : BaseOrbit) := by
  let _ := retainedAction frame move (fun q => Set.range (mark q))
  let coord := liftedOrbitCoordinates frame move
  let hit : {o : MulAction.orbitRel.Quotient G (Ω × X) //
      (coord o).1 ∈ Set.range (mark (coord o).2)} := ⟨⟦v.val⟧, v.property⟩
  let read := activeOrbits frame move C mark inj
  change (read.symm hit).1 = _
  have same := active_orbit_coordinates frame move C mark inj (read.symm hit)
  change coord (read (read.symm hit)).val = _ at same
  rw [read.apply_symm_apply] at same
  exact (congrArg Prod.snd same).symm

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.retained_vertex_orbits_label
