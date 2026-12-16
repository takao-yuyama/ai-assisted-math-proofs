import WellNestedWordProblem.RelativeSurfaceMaps.CleanPortGeometry
import WellNestedWordProblem.RelativeSurfaceMaps.RigidVertexCovers

namespace WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut WellNestedWordProblem.GraphPair.Whitehead.Sheets
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V E : Type} [Group G] {T : Rooted V}

def coverAction (a : Action G V T) (M : Subgroup G) : Action M V T where
  act g := a.act (g : G)
  unit := a.unit
  mul g h := a.mul g h
  edge g := a.edge g

theorem cover_no_inversion {a : Action G V T} (M : Subgroup G) (no : NoInversion a) :
    NoInversion (coverAction a M) := fun g => no (g : G)

variable {a : Action G V T} {d : Domain a} {o : Orbit a}
variable {z : ∀ q, Rim (a := a) (representative d q)} {w : Multiword (Ports d o) E}
variable (mark : Marked d o z w)

def movedNeighbors (g : G) (v : V) : Neighbors T v ≃ Neighbors T (a.act g v) where
  toFun y := ⟨a.act g y.val, a.edge g y.property⟩
  invFun y := ⟨a.act g⁻¹ y.val, by
    have edge := a.edge g⁻¹ y.property
    rwa [← act_mul, inv_mul_cancel, act_one] at edge⟩
  left_inv y := Subtype.ext (by
    change a.act g⁻¹ (a.act g y.val) = y.val
    rw [← act_mul, inv_mul_cancel, act_one])
  right_inv y := Subtype.ext (by
    change a.act g (a.act g⁻¹ y.val) = y.val
    rw [← act_mul, mul_inv_cancel, act_one])

def movedMarkedBasis (g : G) : FreeGroup E ≃* Fix a (a.act g (d.point o)) :=
  letI := WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.vertexMulAction a
  mark.basis.trans (MulAction.stabilizerEquivStabilizer (g := g) rfl)

abbrev movedVertexMap (g : G) : FreeGroup E →* G :=
  (Fix a (a.act g (d.point o))).subtype.comp (movedMarkedBasis mark g).toMonoidHom

theorem moved_vertex_map (g : G) :
    movedVertexMap mark g = (MulAut.conj g).toMonoidHom.comp mark.embed := by
  let _ := WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.vertexMulAction a
  apply MonoidHom.ext
  intro x
  exact MulAction.stabilizerEquivStabilizer_apply (g := g) rfl _

/-- The vertex group of the restricted tree action is the actual
preimage of the covering subgroup in any free basis of the vertex. -/
def coverFixBasis (M : Subgroup G) {W : Type} {v : V} (b : FreeGroup W ≃* Fix a v) :
    Fix (coverAction a M) v ≃* M.comap ((Fix a v).subtype.comp b.toMonoidHom) where
  toFun h := ⟨b.symm ⟨(h.val : G), h.property⟩, by
    change ((b (b.symm ⟨(h.val : G), h.property⟩)) : G) ∈ M
    rw [b.apply_symm_apply]
    exact h.val.property⟩
  invFun x := ⟨⟨(b x.val : G), x.property⟩, (b x.val).property⟩
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    change ((b (b.symm ⟨(h.val : G), h.property⟩)) : G) = (h.val : G)
    exact congrArg (fun x : Fix a v => (x : G)) (b.apply_symm_apply ⟨(h.val : G), h.property⟩)
  right_inv x := Subtype.ext (b.symm_apply_apply x.val)
  map_mul' h k := Subtype.ext (b.symm.map_mul ⟨(h.val : G), h.property⟩ ⟨(k.val : G), k.property⟩)

theorem cover_basis_value (M : Subgroup G) {W : Type} {v : V} (b : FreeGroup W ≃* Fix a v)
    (h : Fix (coverAction a M) v) :
    ((b (coverFixBasis M b h).val) : G) = (h.val : G) :=
  congrArg Subtype.val (b.apply_symm_apply ⟨(h.val : G), h.property⟩)

/-- In coordinates at a conjugate lift, the cover vertex group acts
as its subgroup in the marked free group. -/
theorem cover_neighbor_coordinate_move (M : Subgroup G) (g : G)
    (h : Fix (coverAction a M) (a.act g (d.point o))) (y : Neighbors T (a.act g (d.point o))) :
    letI := neighborAction (coverAction a M) (a.act g (d.point o))
    letI := coveredNeighborAction mark (M.comap (movedVertexMap mark g))
    (movedNeighbors (a := a) g (d.point o)).symm (h • y) =
      coverFixBasis M (movedMarkedBasis mark g) h • (movedNeighbors (a := a) g (d.point o)).symm y := by
  let v := d.point o
  let H := Fix (coverAction a M) (a.act g v)
  let U := M.comap (movedVertexMap mark g)
  let _ : MulAction H (Neighbors T (a.act g v)) := neighborAction (coverAction a M) (a.act g v)
  let _ := coveredNeighborAction mark U
  let b : H ≃* U := coverFixBasis M (movedMarkedBasis mark g)
  let f := movedNeighbors (a := a) g v
  change f.symm (h • y) = b h • f.symm y
  apply f.injective
  rw [f.apply_symm_apply]
  have value : g * mark.embed (b h).val * g⁻¹ = (h.val : G) := by
    have eq := cover_basis_value M (movedMarkedBasis mark g) h
    change movedVertexMap mark g (b h).val = (h.val : G) at eq
    rw [moved_vertex_map mark] at eq
    exact eq
  apply Subtype.ext
  change a.act (h.val : G) y.val = a.act g (a.act (mark.embed (b h).val) (f.symm y).val)
  have reaches : a.act g (f.symm y).val = y.val := congrArg Subtype.val (f.apply_symm_apply y)
  rw [← reaches, ← act_mul, ← act_mul, ← value, inv_mul_cancel_right]

variable [Fintype (Ports d o)] (min : Minimal w) (live : ∀ i, 0 < (w i).length)
variable (no : NoInversion a)
variable (span : ∀ q (h : Rim (a := a) (representative d q)), ∃ n : ℤ, z q ^ n = h)

include no span in
omit [Fintype (Ports d o)] in
private theorem neighbor_misses_orbit (U : Subgroup (FreeGroup E)) (separate : twoOrbits U)
    (y : Neighbors T (d.point o)) :
    letI := coveredNeighborAction mark U
    ∃ k : Neighbors T (d.point o), k ∉ MulAction.orbit U y := by
  let _ := freeNeighborAction mark
  let _ := coveredNeighborAction mark U
  obtain ⟨p, x, hit⟩ := marked_places_onto mark y
  have st : MulAction.stabilizer (FreeGroup E) y =
      Subgroup.zpowers ((MulAut.conj x) (eval (w p))) := by
    rw [← hit, MulAction.stabilizer_smul_eq_stabilizer_map_conj, marked_place_span mark no span,
      MonoidHom.map_zpowers]
    rfl
  obtain ⟨k, out⟩ := separate _ y _ st.le
  refine ⟨k • y, ?_⟩
  rintro ⟨h, meets⟩
  exact out h meets

def CleanIncidenceDeletion (a : Action G V T) (v : V) : Prop :=
  letI := neighborAction a v
  ∀ removed : Neighbors T v,
    Nonempty (OutsideOrbit (H := Fix a v) removed) ∧
    IndecomposableFlags (Fix a v) (id : OutsideOrbit (H := Fix a v) removed → _)

include min live no span in
set_option maxHeartbeats 2000000 in
/-- At every conjugate lift in the restricted tree action, the
incidence set has a second orbit and each single-orbit deletion is
relatively freely indecomposable. -/
theorem clean_star_at_lift (M : Subgroup G) [M.FiniteIndex] (g : G)
    (separate : twoOrbits (M.comap (movedVertexMap mark g)))
    (clean : ∀ (t : Tag w) (q : Sheet (M.comap (movedVertexMap mark g))),
      ¬splitAfter w (M.comap (movedVertexMap mark g)) t q)
    : CleanIncidenceDeletion (coverAction a M) (a.act g (d.point o)) := by
  intro removed
  let v := d.point o
  let H := Fix (coverAction a M) (a.act g v)
  let U := M.comap (movedVertexMap mark g)
  let _ : MulAction H (Neighbors T (a.act g v)) := neighborAction (coverAction a M) (a.act g v)
  let _ := coveredNeighborAction mark U
  let b : H ≃* U := coverFixBasis M (movedMarkedBasis mark g)
  let f := movedNeighbors (a := a) g v
  have equivariant (h : H) (y : Neighbors T (a.act g v)) : f.symm (h • y) = b h • f.symm y :=
    cover_neighbor_coordinate_move mark M g h y
  let flags := outsideOrbitEquiv b f.symm equivariant removed
  obtain ⟨y, hy⟩ := neighbor_misses_orbit mark no span U separate (f.symm removed)
  refine ⟨⟨flags.symm ⟨y, hy⟩⟩, ?_⟩
  exact WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.indecomposable_flags_of_equiv b flags
    (outside_orbit_equiv_move b f.symm equivariant removed)
    (marked_cover_deleted_star mark min live no span U clean (f.symm removed))

section Simultaneous

variable {a : Action G V T} (d : Domain a) (rigid : Orbit a → Prop)
variable [Finite (Orbit a)] [∀ o, Fintype (Ports d o)]
variable {X : {o : Orbit a // rigid o} → Type}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nontrivial (X i)]
variable (z : ∀ q, Rim (a := a) (representative d q))
variable (word : ∀ i : {o : Orbit a // rigid o}, Multiword (Ports d i.val) (X i))
variable (chart : ∀ i, Marked d i.val z (word i))

include chart in
set_option maxHeartbeats 550000 in
/-- A single finite normal cover supplies the deletion property at
all rigid lifts, including every further finite-index refinement. -/
theorem simultaneous_clean_stars (F : Subgroup G) [F.FiniteIndex] [IsFreeGroup F]
    (no : NoInversion a)
    (span : ∀ q (h : Rim (a := a) (representative d q)), ∃ n : ℤ, z q ^ n = h)
    (min : ∀ i, Minimal (word i)) (live : ∀ i p, 0 < (word i p).length)
    (unsplit : ∀ i, ¬HasFreeSplitting (word i))
    (na : ∀ i, ¬RelativeAmalgam (word i)) (nh : ∀ i, ¬RelativeHNN (word i))
    (np : ∀ i, ¬PantsRows (word i)) :
    ∃ N : FiniteIndexNormalSubgroup G,
      ∀ (M : Subgroup G) [M.FiniteIndex], M ≤ N.toSubgroup →
        ∀ (i : {o : Orbit a // rigid o}) (g : G),
          CleanIncidenceDeletion (coverAction a M) (a.act g (d.point i.val)) := by
  let H (i : {o : Orbit a // rigid o}) := Fix a (d.point i.val)
  let f (i : {o : Orbit a // rigid o}) : H i ≃* FreeGroup (X i) := (chart i).basis.symm
  have fg (i : {o : Orbit a // rigid o}) : (H i).FG :=
    (Group.fg_iff_subgroup_fg (H i)).mp
      (Group.fg_of_surjective (f := (f i).symm.toMonoidHom) (f i).symm.surjective)
  obtain ⟨N, supports⟩ := rigid_vertex_covers H word f F fg min unsplit na nh np
  refine ⟨N, ?_⟩
  intro M _ sub i g
  obtain ⟨separate, clean⟩ := supports M sub i g
  have maps : movedVertexMap (chart i) g =
      (MulAut.conj g).toMonoidHom.comp (vertexIn H f i) := by
    rw [moved_vertex_map]
    rfl
  rw [← maps] at separate clean
  exact clean_star_at_lift (chart i) (min i) (live i) no span M g separate clean

end Simultaneous

end

end WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.moved_vertex_map
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.clean_star_at_lift

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.simultaneous_clean_stars

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.cover_neighbor_coordinate_move
