import KanazawaSalvati.FiniteRank.PolygonGrid
import KanazawaSalvati.FiniteRank.PolygonAffine

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set

/-- Both coordinates of a point are rational in the lattice basis. -/
def RationalPoint (p : Plane) : Prop :=
  (∃ x : ℚ, (x:ℝ) = p.1) ∧ (∃ y : ℚ, (y:ℝ) = p.2)

namespace Polygon

/-- A coarse square grid with rational anchors and a rational unit direction
on every cell. The tolerance itself may be any positive real. -/
theorem exists_rational_cell_directions (η : ℝ) (hη : 0 < η) :
    ∃ (C : Finset ℝ) (V : ℝ → Plane), (∀ x, ‖V x‖ = 1) ∧
      (∀ x y : ℝ, x ≤ y → V x ≠ V y → ∃ c ∈ C, c ∈ Icc x y) ∧
      (∀ x ∈ Icc (0:ℝ) 7, ‖V x-square x‖ ≤ η) ∧
      (∀ c ∈ C, ∃ z : ℚ, (z:ℝ) = c) ∧ (∀ x, RationalPoint (V x)) := by
  obtain ⟨h,hh,hh'⟩ := exists_rat_btwn (half_pos hη)
  obtain ⟨C,V,unit,jump,near,marks,dirs⟩ := exists_cell_directions_of_step η h hh hh'.le
  refine ⟨C,V,unit,jump,near,?_,?_⟩
  · intro c hc
    obtain ⟨k,rfl⟩ := marks c hc
    exact ⟨k*h,by push_cast; rfl⟩
  · intro x
    obtain ⟨k,he⟩ := dirs x
    rw [he,show (k:ℝ)*h = ((k*h : ℚ):ℝ) by push_cast; rfl]
    exact square_rational _

end Polygon
end WellNestedWordProblem.MCFG.FiniteRank
