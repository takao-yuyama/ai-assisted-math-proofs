import WellNestedWordProblem.MalnormalSpecialQuotients.TreeCoverAction
import WellNestedWordProblem.RelativeSurfaceMaps.ForestComponents

/-! Count ordered edge orbits using finite sets of representatives. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WNPlane.TreeAction (Preserves)
noncomputable section

variable {G V : Type} [Group G] [MulAction G V]

theorem finite_orbits_of_reps (S : Finset V) (meets : ∀ v, ∃ g : G, g • v∈S) :
    Finite (MulAction.orbitRel.Quotient G V) := by
  apply Finite.of_surjective (fun v : S => Quotient.mk (MulAction.orbitRel G V) v.val)
  intro q
  induction q using Quotient.inductionOn with
  | _ v =>
    obtain ⟨g,member⟩ := meets v
    exact ⟨⟨g • v,member⟩,Quotient.sound
      (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩))⟩

theorem reps_of_finite_orbits (finite : Finite (MulAction.orbitRel.Quotient G V)) :
    ∃ S : Finset V, ∀ v, ∃ g : G, g • v∈S := by
  classical
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofFinite _
  let S := (Finset.univ : Finset (MulAction.orbitRel.Quotient G V)).image Quotient.out
  refine ⟨S,fun v => ?_⟩
  let q := Quotient.mk (MulAction.orbitRel G V) v
  obtain ⟨g,shadow⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact q.out_eq))
  exact ⟨g,shadow.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩

abbrev DirectedEdge (X : SimpleGraph V) := {p : V×V // X.Adj p.1 p.2}

@[instance_reducible] def directedAction {X : SimpleGraph V} (moves : Preserves G X) :
    MulAction G (DirectedEdge X) where
  smul g p := ⟨(g • p.val.1,g • p.val.2),moves g p.property⟩
  one_smul _ := Subtype.ext (Prod.ext (one_smul G _) (one_smul G _))
  mul_smul g h _ := Subtype.ext (Prod.ext (mul_smul g h _) (mul_smul g h _))

abbrev DirectedOrbit {X : SimpleGraph V} (moves : Preserves G X) :=
  letI := directedAction moves
  MulAction.orbitRel.Quotient G (DirectedEdge X)

theorem finite_orbits_of_cocompact {X : SimpleGraph V} (moves : Preserves G X)
    (compact : Cocompact (A := G) X) :
    Finite (MulAction.orbitRel.Quotient G V) ∧ Finite (DirectedOrbit moves) := by
  classical
  let _ := directedAction moves
  obtain ⟨⟨S,meetVertices⟩,F,meetEdges⟩ := compact
  let E := F.subtype (fun p => X.Adj p.1 p.2)
  refine ⟨finite_orbits_of_reps S meetVertices,finite_orbits_of_reps E ?_⟩
  intro p
  obtain ⟨g,hg⟩ := meetEdges p.val.1 p.val.2 p.property
  exact ⟨g,Finset.mem_subtype.mpr hg⟩

theorem cocompact_of_finite_orbits {X : SimpleGraph V} (moves : Preserves G X)
    (vertices : Finite (MulAction.orbitRel.Quotient G V)) (edges : Finite (DirectedOrbit moves)) :
    Cocompact (A := G) X := by
  classical
  let _ := directedAction moves
  obtain ⟨E,meets⟩ := reps_of_finite_orbits (V := DirectedEdge X) edges
  refine ⟨reps_of_finite_orbits vertices,E.image Subtype.val,?_⟩
  intro u v e
  obtain ⟨g,hg⟩ := meets ⟨(u,v),e⟩
  exact ⟨g,Finset.mem_image_of_mem Subtype.val hg⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.finite_orbits_of_cocompact
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.cocompact_of_finite_orbits
