import Marsh.GeometryBudget
import Marsh.RadiusComplex
import Marsh.RobustWindow

/-! Finite-rank obstruction for chains on radial curves. -/

namespace Marsh.GeometricInduction

open Set Filter RadiusPerturbations DyadicEqualChords TypedCompactness
open scoped Topology

theorem radial_denseStep : DenseStep := by
  intro q Q η T r hQ hη hsmall _ _ prof N hN snap nested
  let L := slope q Q
  have hL : 0 ≤ L := (slope_pos hQ _).le
  obtain ⟨A,hA,lip⟩ := RadiusComplex.plane_uniform_lip prof hQ hη hL
  exact RobustWindow.dense_deficiency q N hN (fun n => perturbed r L (N n))
    (fun n => RadiusComplex.plane r L (N n)) RadiusComplex.toComplex
    (fun n _ hx => (RadiusComplex.plane_eq_raw prof L (N n) hx).symm)
    (fun n => RadiusComplex.plane_periodic r L (N n)) A hA (fun n => lip (N n))
    (RadiusComplex.base r) RadiusComplex.direction (Q+4*Real.pi) (2*Real.pi) L
    (RadiusComplex.base_closed prof) (by positivity) hL (slope_gap hQ _)
    RadiusComplex.direction_unit (RadiusComplex.base_lip prof hQ hsmall)
    RadiusComplex.direction_lip (fun n => RadiusComplex.plane_chart r L (N n)) snap nested

/-- For every positive type count, a radius arbitrarily close to one has
no chain on the specified interval of times. Its radial Lipschitz budget
depends only on the type count. -/
theorem radial_obstruction (n : ℕ) {T η : ℝ} (hT : 0 < T) (hT' : T < 1/4) (hη : 0 < η) :
    ∃ r : ℝ → ℝ, Profile (budget n) η r ∧ ¬ HasChain (n+1) T (background r) :=
  obstruction_of_dense radial_denseStep n hT hT' hη

#print axioms radial_obstruction

end Marsh.GeometricInduction
