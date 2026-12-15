import Marsh.TypeCollapse
import Marsh.RadiusPerturbations

/-! Rational times and finite circular chains used by the radial induction. -/

namespace Marsh.GeometricInduction

open Set Filter TypedCompactness
open scoped Topology

abbrev Observation (T : ℝ) := {s : ℚ // 0 < (s : ℝ) ∧ (s : ℝ) < T}

def time {T : ℝ} (s : Observation T) : ℝ := (s.val : ℝ)

noncomputable def shifts : Finset ℝ := {-1,0,1}

theorem zero_mem_shifts : (0 : ℝ) ∈ shifts := by simp [shifts]

def HasChain (q : ℕ) (T : ℝ) (B : ℝ → Endpoints) : Prop :=
  ∃ A : ∀ t : Observation T, Configuration q shifts B (time t),
    ∀ s t, time s < time t → Nested (A s) (A t)

end Marsh.GeometricInduction
