import WellNestedWordProblem.RelativeSurfaceMaps.RetainedNeighborOrbits

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts
open WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
attribute [local instance] WNPlane.projectInstance
attribute [local instance] Classical.propDecidable

noncomputable section

variable {G V P : Type} [Group G] [MulAction G P] {t : Rooted V} {a : Action G V t}

private def moveNeighbor {u v : V} {g : G} (h : a.act g u = v) :
    Neighbors t u ≃ Neighbors t v :=
  h ▸ movedNeighbors (a := a) g u

private theorem move_neighbor_value {u v : V} {g : G} (h : a.act g u = v)
    (y : Neighbors t u) : (moveNeighbor h y).val = a.act g y.val := by
  subst v
  rfl

private theorem move_neighbor_equivariant {u v : V} {g : G} (h : a.act g u = v)
    (x : Fix a u) (y : Neighbors t u) :
    letI := neighborAction a u
    (moveNeighbor h (x • y)).val = a.act (g * (x : G) * g⁻¹) (moveNeighbor h y).val := by
  let _ := neighborAction a u
  rw [move_neighbor_value h (x • y), move_neighbor_value h y]
  change a.act g (a.act x y.val) = a.act (g * (x : G) * g⁻¹) (a.act g y.val)
  rw [← act_mul, ← act_mul, inv_mul_cancel_right]

variable {d : Domain a} [Fintype (Orbit a)] [Fintype (EdgeClass a)]
variable {rigid : Orbit a → Prop} (B : Placement (replacement d rigid))

set_option maxHeartbeats 1600000 in
/-- At an arbitrary vertex of a rigid copy, adjacency in its sheet
is precisely the complement of one orbit of the original neighbors. -/
theorem replacement_rigid_deleted_at_vertex (no : NoInversion a) (c : B.Components) (v : c)
    (isRigid : rigid (orbitOf a (B.baseVertex c v))) :
    letI := neighborAction a (B.baseVertex c v)
    ∃ removed : Neighbors t (B.baseVertex c v), ∀ y : Neighbors t (B.baseVertex c v),
      (B.lifted v.val.val.1).Adj (B.baseVertex c v) y.val ↔
        y ∉ MulAction.orbit (Fix a (B.baseVertex c v)) removed := by
  let _ := vertexMulAction a
  let base := B.baseVertex c v
  let o := orbitOf a base
  let _ := neighborAction a (d.point o)
  let _ := neighborAction a base
  let g := coord d base
  obtain ⟨x, sheet⟩ := B.component_sheet_coordinate c v
  let s := B.frame (d.point o) (B.mark o x)
  have location : a.act g (d.point o) = base := locates d base
  have sheet_move : B.action g s = v.val.val.1 :=
    (B.frame_move g (d.point o) (B.mark o x)).trans
      ((congrArg (fun u => B.frame u (B.mark o x)) location).trans sheet.symm)
  let f := moveNeighbor location
  let b : Fix a (d.point o) ≃* Fix a base :=
    MulAction.stabilizerEquivStabilizer (g := g) location.symm
  have moves (h : Fix a (d.point o)) (y : Neighbors t (d.point o)) :
      f (h • y) = b h • f y := by
    apply Subtype.ext
    let x : MulAction.stabilizer G (d.point o) := h
    have values : (b h : G) = g * (h : G) * g⁻¹ :=
      MulAction.stabilizerEquivStabilizer_apply (g := g) location.symm x
    exact (move_neighbor_equivariant location h y).trans
      (congrArg (fun k : G => a.act k (f y).val) values.symm)
  let removed := germNeighbor d o (rigidCopies d rigid o isRigid x).1
  refine ⟨f removed, ?_⟩
  intro y
  obtain ⟨y₀, rfl⟩ := f.surjective y
  have adjacent := B.lifted_move_iff g s (d.point o) y₀.val
  rw [sheet_move, location, ← move_neighbor_value location y₀] at adjacent
  exact (adjacent.trans (replacement_rigid_deleted_neighbors_iff d o rigid B no isRigid x y₀)).trans
    (not_congr (mem_orbit_iff_of_equiv b f moves removed y₀))

variable (site : P → V) (move : ∀ (g : G) (p : P), site (g • p) = a.act g (site p))

set_option maxHeartbeats 1750000 in
/-- Clean deletion on the original tree gives the projected local
irreducibility required for a rigid vertex of the replacement. -/
theorem replacement_projected_rigid (no : NoInversion a) (c : B.Components) (v : c)
    (isRigid : rigid (orbitOf a (B.baseVertex c v)))
    (nonrigid : ∀ p : P, ¬ rigid (orbitOf a (site p)))
    (rank : ∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E),
      Nonempty (Fix a (B.baseVertex c v) ≃* FreeGroup E))
    (clean : CleanIncidenceDeletion a (B.baseVertex c v)) :
    B.ProjectedIrreducible c site move v := by
  let _ := B.projectedStarAction c site move v
  let _ := B.retainedNeighborAction c v
  let _ := neighborAction a (B.baseVertex c v)
  obtain ⟨removed, remains⟩ := replacement_rigid_deleted_at_vertex B no c v isRigid
  let H := Fix a (B.baseVertex c v)
  let Z := OutsideOrbit (H := H) removed
  let into : B.RetainedNeighbors c v → Z := fun y =>
    ⟨⟨y.val, B.lifted_le _ y.property⟩, (remains _).mp y.property⟩
  let eqv := Equiv.ofBijective into ⟨
    fun y z eq => Subtype.ext (congrArg (fun p : Z => p.val.val) eq),
    fun z => ⟨⟨z.val.val, (remains z.val).mpr z.property⟩, Subtype.ext (Subtype.ext rfl)⟩⟩
  let _ : IsEmpty (VertexPeripherals site (B.baseVertex c v)) :=
    ⟨fun p => nonrigid p.val (by rw [p.property]; exact isRigid)⟩
  let f : B.ProjectedStar c site v ≃ Z := (Equiv.sumEmpty _ _).trans eqv
  have moves (h : H) (y : B.ProjectedStar c site v) : f (h • y) = (MulEquiv.refl H) h • f y := by
    cases y with
    | inl y => exact Subtype.ext (Subtype.ext rfl)
    | inr y => exact isEmptyElim y
  exact Or.inr ⟨rank, indecomposable_flags_of_equiv (MulEquiv.refl H) f moves (clean removed).2⟩

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_rigid_deleted_at_vertex
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_projected_rigid
