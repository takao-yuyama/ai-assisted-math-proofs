import WellNestedWordProblem.RelativeSurfaceMaps.ReplacementCleanLocal
import WellNestedWordProblem.RelativeSurfaceMaps.ProjectedStars
import WellNestedWordProblem.RelativeSurfaceMaps.RigidGroupPairImprovement
import WellNestedWordProblem.RelativeSurfaceMaps.FiniteCoverTree

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts
open WellNestedWordProblem.RelativeSurfaceMaps.Relative
attribute [local instance] WNPlane.projectInstance
attribute [local instance] Classical.propDecidable

noncomputable section

variable {G V : Type} [Group G] {T : Rooted V} {a : Action G V T} {d : Domain a}
variable [Fintype (Orbit a)] [Fintype (EdgeClass a)]
variable {rigid : Orbit a → Prop} (B : Placement (replacement d rigid))

theorem replacement_full_at_vertex (no : NoInversion a) (c : B.Components) (v : c)
    (whole : ¬rigid (orbitOf a (B.baseVertex c v))) (y : V) :
    (B.lifted v.val.val.1).Adj (B.baseVertex c v) y ↔ T.Adj (B.baseVertex c v) y := by
  refine ⟨fun h => B.lifted_le _ h, ?_⟩
  intro adjacent
  let x := B.baseVertex c v
  let o := orbitOf a x
  let g := coord d x
  have location : a.act g (d.point o) = x := locates d x
  obtain ⟨k, sheet⟩ := B.component_sheet_coordinate c v
  let s := B.frame (d.point o) (B.mark o k)
  have sameSheet : B.action g s = v.val.val.1 :=
    (B.frame_move g (d.point o) (B.mark o k)).trans
      ((congrArg (fun u => B.frame u (B.mark o k)) location).trans sheet.symm)
  have start : a.act g⁻¹ x = d.point o := reverse_location d x
  have before : T.Adj (d.point o) (a.act g⁻¹ y) := by
    have moved : T.Adj (a.act g⁻¹ x) (a.act g⁻¹ y) := a.edge g⁻¹ adjacent
    rwa [start] at moved
  have retained := (replacement_whole_neighbors d rigid B no o whole k (a.act g⁻¹ y)).mpr before
  have moved := B.lifted_move g s retained
  rwa [sameSheet, location, ← act_mul, mul_inv_cancel, act_one] at moved

variable {P : Type} [MulAction G P]
variable (site : P → V) (move : ∀ (g : G) (p : P), site (g • p) = a.act g (site p))

/-- The rigid-copy construction has the required local condition at
every vertex, using clean deletion on the rigid vertices and the
entire original star at the other vertices. -/
theorem replacement_projected_from_original_stars (no : NoInversion a)
    (unmarked : ∀ p : P, ¬ rigid (orbitOf a (site p)))
    (clean : ∀ v, rigid (orbitOf a v) → CleanIncidenceDeletion a v)
    (rank : ∀ v, rigid (orbitOf a v) →
      ∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E), Nonempty (Fix a v ≃* FreeGroup E))
    (whole : letI := vertexPeripheralAction a site move
      ∀ v, ¬ rigid (orbitOf a v) → LocalIrreducible a (VertexPeripherals site) v)
    (c : B.Components) (v : c) :
    B.ProjectedIrreducible c site move v := by
  by_cases yes : rigid (orbitOf a (B.baseVertex c v))
  · exact replacement_projected_rigid B site move no c v yes unmarked (rank _ yes) (clean _ yes)
  · exact B.projected_irreducible_of_full_neighbors c site move v
      (fun y => (replacement_full_at_vertex B no c v yes y).mpr) (whole _ yes)


variable (d) (rigid)
local instance instFintypePorts_wNWiltonReplacementCompleteStars (o : Orbit a) : Fintype (Ports d o) := Fintype.ofFinite _

include B in
set_option maxHeartbeats 1600000 in
/-- The bipartite replacement supplies a strict competitor whose
components all have rank at least two. The local conditions are
read on the original tree and its clean rigid stars. -/
theorem bipartite_replacement_competitor {I E : Type} [Fintype I] [Fintype E] [Nontrivial V]
    (ambient : FreeGroup E ≃* G)
    {X : Orbit a → Type} [∀ o, Fintype (X o)]
    (basis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o)) (no : NoInversion a)
    (cyclic : ∀ e : Edge T, ∃ z : Rim (a := a) e,
      (∀ h : Rim (a := a) e, ∃ n : ℤ, z ^ n = h) ∧ ¬ IsOfFinOrder (z : G))
    (someRigid : Nonempty (RigidVertex rigid))
    (rigidNoncyclic : ∀ v, rigid (orbitOf a v) → ¬IsCyclic (Fix a v))
    (edgeNoncyclic : ∀ e : Edge T, ¬IsCyclic (Fix a e.src) ∨ ¬IsCyclic (Fix a e.dst))
    (unmarked : ∀ p : P, ¬ rigid (orbitOf a (site p)))
    (clean : ∀ v, rigid (orbitOf a v) → CleanIncidenceDeletion a v)
    (whole : letI := vertexPeripheralAction a site move
      ∀ v, ¬ rigid (orbitOf a v) → LocalIrreducible a (VertexPeripherals site) v)
    (target : I → G) (base : I → P)
    (names : Function.Bijective (fun i => (⟦base i⟧ : MulAction.orbitRel.Quotient G P)))
    (stab : ∀ i, MulAction.stabilizer G (base i) = Subgroup.zpowers (target i))
    (live : ∀ i, ¬ IsOfFinOrder (target i)) :
    ∃ W : RigidCompetitor target (fullDegree d rigid) (Nat.card E), ∀ q, Nontrivial (W.Alphabet q) := by
  classical
  have rigidBase (r : RigidVertex rigid) : rigid (orbitOf a (d.point r.val)) :=
    (d.class_point r.val).symm ▸ r.property
  have many (r : RigidVertex rigid) : Nontrivial (X r.val) :=
    nontrivial_free_basis (basis r.val) (rigidNoncyclic _ (rigidBase r))
  have two (r : RigidVertex rigid) : 2 ≤ valence (incidence d rigid) r := by
    obtain ⟨y, neighbor⟩ :=
      (WellNestedWordProblem.Geometry.TreeSplitting.is_tree T).connected.preconnected.exists_adj_of_nontrivial (d.point r.val)
    obtain ⟨p, _, _⟩ := germ_cover d r.val y neighbor
    exact two_ports_of_clean d r.val (clean _ (rigidBase r)) p
  have rank (v : V) (isRigid : rigid (orbitOf a v)) :
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nontrivial Y), Nonempty (Fix a v ≃* FreeGroup Y) := by
    let f := vertexBasisAt a d basis v
    exact ⟨X (orbitOf a v), inferInstance, nontrivial_free_basis f (rigidNoncyclic v isRigid), ⟨f⟩⟩
  have positive (r : RigidVertex rigid) : 1 < Nat.card (X r.val) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr (many r)
  have active : ∃ r : RigidVertex rigid, 1 < Nat.card (X r.val) :=
    someRigid.elim fun r => ⟨r, positive r⟩
  obtain ⟨W, realized⟩ := replacement_rigid_competitor_realized d rigid B ambient basis no cyclic
    two (fun r => (positive r).le) active site move unmarked target base names stab live
    (replacement_projected_from_original_stars B site move no unmarked clean rank whole)
  refine ⟨W, fun q => ?_⟩
  obtain ⟨c, ⟨f⟩⟩ := realized q
  exact nontrivial_free_basis f (replacement_components_noncyclic d rigid B no two someRigid edgeNoncyclic c)

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_full_at_vertex
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_projected_from_original_stars

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.bipartite_replacement_competitor
