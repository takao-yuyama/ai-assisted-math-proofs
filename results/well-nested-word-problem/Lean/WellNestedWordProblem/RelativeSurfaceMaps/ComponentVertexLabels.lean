import WellNestedWordProblem.RelativeSurfaceMaps.ComponentTrees
import WellNestedWordProblem.RelativeSurfaceMaps.RetainedOrbitLabels

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable {d : Domain a} {M : PartialMatching d} (B : Placement M)

theorem vertex_orbits_label (v : B.Vertices) :
    letI := B.vertexAction
    (B.vertexOrbits.symm (Quotient.mk _ v)).1 = orbitOf a v.val.2 := by
  letI := vertexMulAction a
  letI := B.sheetAction
  letI := B.vertexAction
  let C (o : MulAction.orbitRel.Quotient G V) := M.VertexCopy (vertexClasses a o)
  let lifted := retainedVertexOrbits B.frame B.frame_move C B.vertexMark
    (fun o => B.unique (vertexClasses a o))
  change vertexClasses a (lifted.symm (Quotient.mk _ v)).1 = _
  rw [retained_vertex_orbits_label]
  rfl

def componentVertexBase (c : B.Components) : Orbit (B.componentTreeAction c) → Orbit a :=
  Quotient.map (B.baseVertex c) (by
    intro v w rel
    obtain ⟨g, hit⟩ := rel
    exact ⟨g.val, congrArg (B.baseVertex c) hit⟩)

/-- The correspondence between component vertex classes and copies
preserves the original Bass--Serre vertex orbit. -/
theorem component_vertex_orbits_label (q : B.ComponentOrbit) (o : Orbit (B.componentTreeAction q.out)) :
    (B.componentVertexOrbits ⟨q, o⟩).1 = B.componentVertexBase q.out o := by
  letI := B.vertexAction
  letI := B.componentAction
  letI := B.componentVertexAction q.out
  induction o using Quotient.inductionOn with
  | _ v =>
    change (B.vertexOrbits.symm
      (orbitFibers B.forest.connectedComponentMk B.component_mk_move
        ⟨q, (B.componentLocalVertexOrbits q.out).symm (orbitOf _ v)⟩)).1 =
        orbitOf a (B.baseVertex q.out v)
    have named : (B.componentLocalVertexOrbits q.out).symm (orbitOf (B.componentTreeAction q.out) v) =
        (Quotient.mk (MulAction.orbitRel (B.ComponentGroup q.out) q.out) v) := by
      apply (B.componentLocalVertexOrbits q.out).injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [named]
    exact B.vertex_orbits_label v.val

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.vertex_orbits_label
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.component_vertex_orbits_label
