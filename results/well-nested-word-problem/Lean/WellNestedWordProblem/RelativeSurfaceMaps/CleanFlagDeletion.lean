import WNGraphPairElevationOrbits
import WNGraphPairElevationStabilizers
import WNGraphPairRigidCleanCover
import WNGraphPairNaturalStars

namespace WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.GraphPair.Whitehead.Sheets WellNestedWordProblem.GraphPair.Whitehead.TreeRay

/-- The flags that remain when one orbit is removed. -/
abbrev OutsideOrbit {H Y : Type} [Group H] [MulAction H Y] (removed : Y) :=
  {y : Y // y ∉ MulAction.orbit H removed}

section OrbitComplement

variable {H K Y Z : Type} [Group H] [Group K] [MulAction H Y] [MulAction K Z]

instance outsideOrbitAction (removed : Y) : MulAction H (OutsideOrbit (H := H) removed) where
  smul h y := ⟨h • y.val, by
    intro inside
    obtain ⟨k, hit⟩ := inside
    apply y.property
    refine ⟨h⁻¹ * k, ?_⟩
    change k • removed = h • y.val at hit
    change (h⁻¹ * k) • removed = y.val
    rw [mul_smul, hit, inv_smul_smul]⟩
  one_smul y := Subtype.ext (one_smul H y.val)
  mul_smul h k y := Subtype.ext (mul_smul h k y.val)

theorem mem_orbit_iff_of_equiv (group : H ≃* K) (flags : Y ≃ Z)
    (moves : ∀ (h : H) (y : Y), flags (h • y) = group h • flags y)
    (removed y : Y) : y ∈ MulAction.orbit H removed ↔ flags y ∈ MulAction.orbit K (flags removed) := by
  constructor
  · rintro ⟨h, hit⟩
    exact ⟨group h, (moves h removed).symm.trans (congrArg flags hit)⟩
  · rintro ⟨k, hit⟩
    refine ⟨group.symm k, flags.injective ?_⟩
    rwa [moves, group.apply_symm_apply]

def outsideOrbitEquiv (group : H ≃* K) (flags : Y ≃ Z)
    (moves : ∀ (h : H) (y : Y), flags (h • y) = group h • flags y) (removed : Y) :
    OutsideOrbit (H := H) removed ≃ OutsideOrbit (H := K) (flags removed) :=
  flags.subtypeEquiv (fun y => not_congr (mem_orbit_iff_of_equiv group flags moves removed y))

theorem outside_orbit_equiv_move (group : H ≃* K) (flags : Y ≃ Z)
    (moves : ∀ (h : H) (y : Y), flags (h • y) = group h • flags y) (removed : Y)
    (h : H) (y : OutsideOrbit (H := H) removed) :
    outsideOrbitEquiv group flags moves removed (h • y) =
      group h • outsideOrbitEquiv group flags moves removed y :=
  Subtype.ext (moves h y.val)

end OrbitComplement

variable {I E : Type} [Fintype I]

set_option maxHeartbeats 1100000 in
/-- Clean deletion is indecomposability of the remaining flags with their
actual stabilizers, without choices of representatives for the other orbits. -/
theorem indecomposable_deleted_lines (w : Multiword I E)
    (H : Subgroup (FreeGroup E)) [H.FiniteIndex] (min : Minimal w)
    (cover : ∀ (t : Tag w) (q : Sheet H), ¬splitAfter w H t q)
    (removed : Lines w) :
    IndecomposableFlags H (id : OutsideOrbit (H := H) removed → _) := by
  intro L R gl gr nl nr e elliptic
  obtain ⟨⟨y, t⟩, rfl⟩ := Quotient.exists_rep removed
  apply cover t (atSheet H y)
  refine ⟨L, R, gl, gr, nl, nr, e, ?_⟩
  intro x u survives
  let flag := lineOf (cyclicNext w) (cyclicDir w) x u
  have outside : flag ∉ MulAction.orbit H (lineOf (cyclicNext w) (cyclicDir w) y t) := by
    rintro ⟨h, hit⟩
    exact survives ((deleted_iff_elevation_orbit w H min y x t u).mpr ⟨h, hit.symm⟩)
  let p : OutsideOrbit (H := H) (lineOf (cyclicNext w) (cyclicDir w) y t) := ⟨flag, outside⟩
  have generator : elevated w H x u ∈ MulAction.stabilizer H p := by
    apply Subtype.ext
    change elevated w H x u ∈ MulAction.stabilizer H flag
    rw [elevation_stabilizer w H min]
    exact Subgroup.mem_zpowers _
  obtain ⟨k, side⟩ := elliptic p
  exact ⟨k, side.imp (fun one => one _ generator) (fun two => two _ generator)⟩

end WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.outside_orbit_equiv_move
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.indecomposable_deleted_lines
