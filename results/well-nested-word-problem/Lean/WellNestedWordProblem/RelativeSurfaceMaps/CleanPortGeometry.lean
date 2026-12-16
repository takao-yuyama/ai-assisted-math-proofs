import WellNestedWordProblem.RelativeSurfaceMaps.CleanFlagDeletion
import WellNestedWordProblem.RelativeSurfaceMaps.ProjectedStars
import WNBassMarkedPorts
import WNBassGermCoverage
import WNGraphPairGeometricIncidences

namespace WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.GraphPair.Whitehead.Sheets WellNestedWordProblem.GraphPair.Whitehead.TreeRay
open WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V E : Type} [Group G] {T : Rooted V} {a : Action G V T}

abbrev Neighbors (T : Rooted V) (v : V) := {y : V // T.Adj v y}

/-- The action of the vertex group on the actual neighbors in the tree. -/
@[instance_reducible] def neighborAction (a : Action G V T) (v : V) :
    MulAction (Fix a v) (Neighbors T v) where
  smul h y := ⟨a.act h y.val, by
    have hit : a.act h v = v := h.property
    simpa only [hit] using a.edge (h : G) y.property⟩
  one_smul y := Subtype.ext (a.unit y.val)
  mul_smul g h y := Subtype.ext (a.mul g h y.val)

variable {d : Domain a} {o : Orbit a} {z : ∀ q, Rim (a := a) (representative d q)}
variable {w : Multiword (Ports d o) E} (mark : Marked d o z w)

@[instance_reducible] def freeNeighborAction : MulAction (FreeGroup E) (Neighbors T (d.point o)) :=
  letI := neighborAction a (d.point o)
  MulAction.compHom _ mark.basis.toMonoidHom

@[instance_reducible] def coveredNeighborAction (H : Subgroup (FreeGroup E)) :
    MulAction H (Neighbors T (d.point o)) :=
  letI := freeNeighborAction mark
  MulAction.compHom _ H.subtype

def markedPlace (p : Ports d o) : Neighbors T (d.point o) := ⟨mark.site p, mark.touches p⟩

theorem marked_place_span (no : NoInversion a)
    (span : ∀ q (h : Rim (a := a) (representative d q)), ∃ n : ℤ, z q ^ n = h)
    (p : Ports d o) :
    letI := freeNeighborAction mark
    MulAction.stabilizer (FreeGroup E) (markedPlace mark p) = Subgroup.zpowers (eval (w p)) := by
  let _ := freeNeighborAction mark
  ext x
  constructor
  · intro h
    have hit : a.act (mark.embed x) (mark.site p) = mark.site p := congrArg Subtype.val h
    rw [← value_eq]
    exact (mark.detect no span p p x hit).2
  · intro h
    rw [← value_eq] at h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    have fixes : value FreeGroup.of (w p) ∈ MulAction.stabilizer (FreeGroup E) (markedPlace mark p) := by
      apply Subtype.ext
      change a.act ((mark.basis (value FreeGroup.of (w p))) : G) (mark.site p) = mark.site p
      rw [mark.reads p]
      change a.act ((mark.turn p : G) * (valueAtPort d o z p : G) * (mark.turn p : G)⁻¹)
        (a.act (mark.turn p : G) (germ d o p).dst) = a.act (mark.turn p : G) (germ d o p).dst
      rw [← act_mul, inv_mul_cancel_right, act_mul, rim_moves d o z]
    exact (MulAction.stabilizer (FreeGroup E) (markedPlace mark p)).zpow_mem fixes n

theorem marked_places_apart (no : NoInversion a)
    (span : ∀ q (h : Rim (a := a) (representative d q)), ∃ n : ℤ, z q ^ n = h)
    (i j : Ports d o) (x y : FreeGroup E) :
    letI := freeNeighborAction mark
    x • markedPlace mark i = y • markedPlace mark j → i = j := by
  let _ := freeNeighborAction mark
  intro hit
  have compare : (y⁻¹ * x) • markedPlace mark i = markedPlace mark j := by
    rw [mul_smul, hit, inv_smul_smul]
  exact (mark.detect no span i j (y⁻¹ * x) (congrArg Subtype.val compare)).1

theorem marked_places_onto (v : Neighbors T (d.point o)) :
    letI := freeNeighborAction mark
    ∃ (p : Ports d o) (x : FreeGroup E), x • markedPlace mark p = v := by
  let _ := freeNeighborAction mark
  obtain ⟨p, g, hit⟩ := germ_cover d o v.val v.property
  refine ⟨p, mark.basis.symm (g * (mark.turn p)⁻¹), Subtype.ext ?_⟩
  change a.act ((mark.basis (mark.basis.symm (g * (mark.turn p)⁻¹))) : G)
    (a.act (mark.turn p : G) (germ d o p).dst) = v.val
  rw [mark.basis.apply_symm_apply, ← act_mul]
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right] using hit

variable [Fintype (Ports d o)] (min : Minimal w) (live : ∀ i, 0 < (w i).length)
variable (no : NoInversion a)
variable (span : ∀ q (h : Rim (a := a) (representative d q)), ∃ n : ℤ, z q ^ n = h)

/-- Indexed lines in a marked vertex free group parametrize precisely
the neighbors in its original tree. -/
def markedNeighbors : Lines w ≃ Neighbors T (d.point o) := by
  let _ := freeNeighborAction mark
  refine Equiv.ofBijective (incidence w min live (markedPlace mark)) ⟨?_, ?_⟩
  · exact incidence_injective w min live _ (marked_place_span mark no span) (marked_places_apart mark no span)
  · intro v
    obtain ⟨p, x, rfl⟩ := marked_places_onto mark v
    exact ⟨x • lineBase w live p, incidence_base w min live _ (marked_place_span mark no span) p x⟩

theorem marked_neighbors_move (x : FreeGroup E) (L : Lines w) :
    letI := freeNeighborAction mark
    markedNeighbors mark min live no span (x • L) = x • markedNeighbors mark min live no span L := by
  let _ := freeNeighborAction mark
  obtain ⟨y, eq⟩ := line_representative w live (immersed_multicycle min) L
  change incidence w min live (markedPlace mark) (x • L) = x • incidence w min live (markedPlace mark) L
  rw [eq, ← mul_smul, incidence_base w min live _ (marked_place_span mark no span),
    incidence_base w min live _ (marked_place_span mark no span), mul_smul]

include min live no span in
set_option maxHeartbeats 400000 in
/-- Every single incidence orbit can be removed from the actual star
after a clean cover. The remaining neighbor stabilizers are relatively
freely indecomposable in the restricted vertex group. -/
theorem marked_cover_deleted_star (H : Subgroup (FreeGroup E)) [H.FiniteIndex]
    (cover : ∀ (t : Tag w) (q : Sheet H), ¬ splitAfter w H t q)
    (removed : Neighbors T (d.point o)) :
    letI := coveredNeighborAction mark H
    IndecomposableFlags H (id : OutsideOrbit (H := H) removed → _) := by
  let _ := coveredNeighborAction mark H
  let f : Lines w ≃ Neighbors T (d.point o) := markedNeighbors mark min live no span
  let g : H ≃* H := MulEquiv.refl H
  have forward (h : H) (x : Lines w) : f (h • x) = h • f x :=
    marked_neighbors_move mark min live no span (h : FreeGroup E) x
  have backward (h : H) (y : Neighbors T (d.point o)) : f.symm (h • y) = g h • f.symm y := by
    apply f.injective
    calc
      f (f.symm (h • y)) = h • y := f.apply_symm_apply _
      _ = h • f (f.symm y) := congrArg (fun q : Neighbors T (d.point o) => h • q)
        (f.apply_symm_apply y).symm
      _ = f (g h • f.symm y) := (forward h (f.symm y)).symm
  let U := OutsideOrbit (H := H) removed
  let W := OutsideOrbit (H := H) (f.symm removed)
  let flags : U ≃ W := outsideOrbitEquiv g f.symm backward removed
  have commutes (h : H) (p : U) : flags (h • p) = g h • flags p :=
    outside_orbit_equiv_move g f.symm backward removed h p
  have indecomposable : IndecomposableFlags H (id : W → W) :=
    indecomposable_deleted_lines w H min cover (f.symm removed)
  exact WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.indecomposable_flags_of_equiv g flags commutes indecomposable

end

end WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.marked_neighbors_move
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.marked_cover_deleted_star
