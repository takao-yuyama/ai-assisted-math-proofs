import Marsh.GeometrySetup

/-! Explicit finite-rank budgets and the induction from robust-window
deficiency. The Euclidean Lipschitz constant of a base radial curve of
radius at most two is Q + 4π; the plane compactness estimates use the
maximum norm independently. -/

namespace Marsh.GeometricInduction

open Set Filter EqualChordMass DyadicEqualChords RadiusPerturbations TypedCompactness
open scoped Topology BigOperators

noncomputable def slope (q : ℕ) (Q : ℝ) := (2:ℝ)^(2*q)*(Q+4*Real.pi)+1

noncomputable def budget : ℕ → ℝ
  | 0 => 0
  | n+1 => budget n + slope (n+2) (budget n)

theorem slope_pos {Q : ℝ} (h : 0 ≤ Q) (q : ℕ) : 0 < slope q Q := by
  unfold slope
  positivity

theorem budget_nonneg (n : ℕ) : 0 ≤ budget n := by
  induction n with
  | zero => rfl
  | succ n ih => exact add_nonneg ih (slope_pos ih _).le

theorem slope_gap {Q : ℝ} (h : 0 ≤ Q) (q : ℕ) :
    ((2:ℝ)^(2*q)-1)*(Q+4*Real.pi) < slope q Q := by
  unfold slope
  nlinarith only [h,Real.pi_pos]

/-- Positivity of an occupied chord is enough to exclude rank one using
the exact chord sum. The quantitative bound holds for any radial profile. -/
theorem no_rank_one {Q η : ℝ} {r : ℝ → ℝ} (h : Profile Q η r) {T : ℝ} (hT : 0 < T) :
    ¬ HasChain 1 T (background r) := by
  rintro ⟨a,_⟩
  obtain ⟨c,hc₀,hcT⟩ := exists_rat_btwn hT
  let s : Observation T := ⟨c,hc₀,hcT⟩
  let A := a s
  have mass : (A.row 0).mass = (c:ℝ) := by simpa [A,time,s] using A.mass
  have occ : (A.row 0).tiles.Nonempty := by
    by_contra! hn
    rw [Packing.mass,hn] at mass
    simp at mass
    linarith
  obtain ⟨I,hI⟩ := occ
  have nonzero : A.value 0 ≠ 0 := by
    have hw := (A.row 0).within I hI
    have hl := (A.row 0).positive I hI
    have hs := A.short 0 I hI
    have rad (x : ℝ) (hx : x ∈ Icc 0 2) : 1 ≤ liftRadius r x := by
      rw [lift_eq]
      exact h.positive _ (wrap_mem hx)
    have short : (2*Real.pi)*(I.2-I.1) ≤ Real.pi := by
      dsimp [span] at hs
      nlinarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
    have low := radial_chord_lower (by positivity : 0 < 2*Real.pi) hl.le short
      (rad _ ⟨hw.1,hl.le.trans hw.2⟩) (rad _ ⟨hw.1.trans hl.le,hw.2⟩)
    rw [← A.common 0 I hI]
    exact norm_pos_iff.mp ((mul_pos (by positivity) (sub_pos.mpr hl)).trans_le low)
  have count : (A.row 0).tiles.card • A.value 0 = 0 := by
    have e := A.neutral
    simp only [Fin.sum_univ_one,totalChord] at e
    rw [Finset.sum_congr rfl (fun I hI => A.common 0 I hI),Finset.sum_const] at e
    exact e
  exact nonzero ((nsmul_eq_zero_iff_right (Finset.card_pos.mpr ⟨I,hI⟩).ne').mp count)

/-- One analytical property used in the finite-rank induction. Its inputs
are exact chains on the concrete dyadic approximants. -/
def DenseStep : Prop :=
  ∀ (q : ℕ) {Q η T : ℝ} {r : ℝ → ℝ}, 0 ≤ Q → 0 ≤ η → η ≤ 1 → 0 < T → T < 1/4 →
    Profile Q η r → ∀ (N : ℕ → ℕ), Tendsto N atTop atTop →
    ∀ (A : ∀ n t, Configuration q shifts (perturbed r (slope q Q) (N n)) (time (T := T) t)),
    (∀ n s t, time s < time t → Nested (A n s) (A n t)) →
    ∀ (t : Observation T) ε, 0 < ε → ∀ᶠ n in atTop, ∃ s, |time s-time t| ≤ ε ∧ DeficientAt (A n s) ε

/-- The radial Lipschitz budget depends only on the number of types. The
amplitude and the upper observation time are specified after that budget. -/
theorem obstruction_of_dense (dense : DenseStep) (n : ℕ) {T η : ℝ}
    (hT : 0 < T) (hT' : T < 1/4) (hη : 0 < η) :
    ∃ r : ℝ → ℝ, Profile (budget n) η r ∧ ¬ HasChain (n+1) T (background r) := by
  induction n generalizing η with
  | zero =>
    exact ⟨fun _ => 1,Profile.constant hη.le,no_rank_one (Profile.constant hη.le) hT⟩
  | succ n ih =>
    let ρ := min (η/2) (1/2)
    have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
    have less : ρ < η := (min_le_left _ _).trans_lt (by linarith)
    have small : ρ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    obtain ⟨r,prof,no⟩ := ih hρ
    let L := slope (n+2) (budget n)
    have hL : 0 ≤ L := (slope_pos (budget_nonneg n) _).le
    have good : ∀ᶠ m in atTop, Profile (budget (n+1)) η (newRadius r L m) := by
      simpa [budget,L] using prof.eventually_new hL (sub_pos.mpr less)
    obtain ⟨M,hM⟩ := eventually_atTop.mp good
    let N (m : ℕ) := m+M
    have hN : Tendsto N atTop atTop := tendsto_add_atTop_nat _
    by_contra! fail
    have all (m : ℕ) : HasChain (n+2) T (perturbed r L (N m)) := by
      exact fail _ (hM (N m) (Nat.le_add_left ..))
    choose A hA using all
    obtain ⟨pieces⟩ := prof.affine
    exact no (dyadic_drop_of_dense_deficiency (Nat.succ_pos n) shifts zero_mem_shifts time pieces
      (by linarith : 0 ≤ 1+ρ) (budget_nonneg n) hL prof.ends prof.positive
      (fun _ hx => prof.abs_upper hx) prof.lip N hN A hA
      (dense (n+2) (budget_nonneg n) hρ.le small hT hT' prof N hN A hA))

end Marsh.GeometricInduction
