import WellNestedWordProblem.RelativeSurfaceMaps.CleanTreeStars
import WellNestedWordProblem.RelativeSurfaceMaps.ReplacementStars

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts
attribute [local instance] WNPlane.projectInstance
attribute [local instance] Classical.propDecidable

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable (d : Domain a) (o : Orbit a)

def germNeighbor (p : Ports d o) : Neighbors t (d.point o) :=
  ⟨(germ d o p).dst, by simpa only [starts] using (germ d o p).edge⟩

abbrev NeighborOrbits :=
  letI := neighborAction a (d.point o)
  MulAction.orbitRel.Quotient (Fix a (d.point o)) (Neighbors t (d.point o))

private theorem neighbor_orbit_of_germ (p : Ports d o) (y : Neighbors t (d.point o))
    (g : Fix a (d.point o)) (hit : a.act g (germ d o p).dst = y.val) :
    (⟦y⟧ : NeighborOrbits d o) = ⟦germNeighbor d o p⟧ := by
  let _ := neighborAction a (d.point o)
  exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, Subtype.ext hit⟩)

/-- The ports of a domain are exactly the orbits of actual neighboring
vertices under the based vertex stabilizer. -/
def germNeighborOrbits (no : NoInversion a) : Ports d o ≃ NeighborOrbits d o := by
  letI := neighborAction a (d.point o)
  refine Equiv.ofBijective (fun p => ⟦germNeighbor d o p⟧) ⟨?_, ?_⟩
  · intro p q same
    obtain ⟨h, hit⟩ := MulAction.orbitRel_apply.mp (Quotient.exact same)
    exact (different_germs d o no h (congrArg Subtype.val hit)).symm
  · intro x
    induction x using Quotient.inductionOn with
    | _ y =>
      obtain ⟨p, h, hit⟩ := germ_cover d o y.val y.property
      exact ⟨p, (neighbor_orbit_of_germ d o p y h hit).symm⟩

theorem two_ports_of_clean [Fintype (Ports d o)]
    (clean : CleanIncidenceDeletion a (d.point o)) (p : Ports d o) :
    2 ≤ Fintype.card (Ports d o) := by
  let _ := neighborAction a (d.point o)
  obtain ⟨⟨y, outside⟩⟩ := (clean (germNeighbor d o p)).1
  obtain ⟨q, h, hits⟩ := germ_cover d o y.val y.property
  have apart : q ≠ p := by
    rintro rfl
    exact outside ⟨h, Subtype.ext hits⟩
  have : Nontrivial (Ports d o) := ⟨⟨q, p, apart⟩⟩
  exact Fintype.one_lt_card_iff_nontrivial.mpr this

variable [Fintype (Orbit a)] [Fintype (EdgeClass a)] (rigid : Orbit a → Prop)
variable (B : Placement (replacement d rigid))

set_option maxHeartbeats 1500000 in
/-- The local graph of the replacement removes precisely one neighbor
orbit in each rigid copy. This holds on the actual tree, where a
single orbit can contain infinitely many neighbors. -/
theorem replacement_rigid_deleted_neighbors_iff (no : NoInversion a) (h : rigid o)
    (x : vertexCopies d rigid o) (y : Neighbors t (d.point o)) :
    letI := neighborAction a (d.point o)
    (B.lifted (B.frame (d.point o) (B.mark o x))).Adj (d.point o) y.val ↔
      y ∉ MulAction.orbit (Fix a (d.point o)) (germNeighbor d o (rigidCopies d rigid o h x).1) := by
  let _ := neighborAction a (d.point o)
  let removed := (rigidCopies d rigid o h x).1
  rw [replacement_rigid_neighbors d rigid B no o h]
  constructor
  · rintro ⟨p, retained, g, hit⟩ ⟨k, gone⟩
    have old := neighbor_orbit_of_germ d o p y g hit
    have new : (⟦y⟧ : NeighborOrbits d o) = ⟦germNeighbor d o removed⟧ :=
      Quotient.sound (MulAction.orbitRel_apply.mpr ⟨k, gone⟩)
    have equal : removed = p := (germNeighborOrbits d o no).injective (new.symm.trans old)
    exact retained equal
  · intro survives
    obtain ⟨p, g, hit⟩ := germ_cover d o y.val y.property
    refine ⟨p, ?_, g, hit⟩
    intro equal
    have gone : g • germNeighbor d o p = y := Subtype.ext hit
    rw [← equal] at gone
    exact survives ⟨g, gone⟩

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.germNeighborOrbits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.two_ports_of_clean
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_rigid_deleted_neighbors_iff
