import KanazawaSalvati.FiniteRank.Polygon

namespace WellNestedWordProblem.MCFG.FiniteRank.Polygon

open WellNestedWordProblem.MCFG.RankThree Set

/-- Sample the square at the left end of each cell. Extending the first and
last directions constantly gives finitely many break points on the whole line. -/
theorem exists_cell_directions_of_step (η h : ℝ) (hh : 0 < h) (hsmall : h ≤ η/2) :
    ∃ (C : Finset ℝ) (V : ℝ → Plane), (∀ x, ‖V x‖ = 1) ∧
      (∀ x y : ℝ, x ≤ y → V x ≠ V y → ∃ c ∈ C, c ∈ Icc x y) ∧
      (∀ x ∈ Icc (0:ℝ) 7, ‖V x-square x‖ ≤ η) ∧
      (∀ c ∈ C, ∃ k : ℕ, c = k*h) ∧ (∀ x, ∃ k : ℕ, V x = square (k*h)) := by
  classical
  let n := ⌊7/h⌋₊
  let cell (x : ℝ) := min ⌊x/h⌋₊ n
  let mark (k : ℕ) := (k:ℝ)*h
  let C := (Finset.range (n+1)).image mark
  refine ⟨C,fun x => square (mark (cell x)),fun _ => norm_square _, ?_, ?_, ?_, fun x => ⟨cell x,rfl⟩⟩
  · intro x y hxy hd
    have hlt : cell x < cell y := lt_of_le_of_ne
      (min_le_min_right _ (Nat.floor_mono (div_le_div_of_nonneg_right hxy hh.le)))
      (fun he => hd (congrArg (fun k => square (mark k)) he))
    -- The left end of the later cell lies between the two arguments.
    have hy : cell y ≤ n := min_le_right _ _
    refine ⟨mark (cell y), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)), ?_, ?_⟩
    · have hk : ⌊x/h⌋₊ < cell y := by dsimp [cell] at hlt hy ⊢; omega
      have hup := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x/h))
      have hcast : (⌊x/h⌋₊:ℝ)+1 ≤ cell y := by exact_mod_cast (Nat.succ_le_of_lt hk)
      exact hup.le.trans (mul_le_mul_of_nonneg_right hcast hh.le)
    · have hpos : cell y ≠ 0 := by omega
      exact (le_div_iff₀ hh).mp ((Nat.le_floor_iff' hpos).mp (min_le_left _ _))
  · intro x hx
    have hc : cell x = ⌊x/h⌋₊ :=
      min_eq_left (Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hh.le))
    change ‖square (mark (cell x))-square x‖ ≤ η
    rw [hc]
    have hlo := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx.1 hh.le))
    have hup := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x/h))
    apply (square_lip _ _).trans
    dsimp only [mark]
    rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
    linarith
  · intro c hc
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨k,rfl⟩

theorem exists_cell_directions (η : ℝ) (hη : 0 < η) :
    ∃ (C : Finset ℝ) (V : ℝ → Plane), (∀ x, ‖V x‖ = 1) ∧
      (∀ x y : ℝ, x ≤ y → V x ≠ V y → ∃ c ∈ C, c ∈ Icc x y) ∧
      (∀ x ∈ Icc (0:ℝ) 7, ‖V x-square x‖ ≤ η) := by
  obtain ⟨C,V,unit,jump,near,_⟩ := exists_cell_directions_of_step η (η/2) (half_pos hη) le_rfl
  exact ⟨C,V,unit,jump,near⟩

end WellNestedWordProblem.MCFG.FiniteRank.Polygon
