import WNGraphPairSimpleLift
import WNGraphPairLineStabilizer

/-! An elevation of a cyclic word is the orbit of its indexed line
under the covering subgroup. The deletion predicate records precisely
the positions belonging to that elevation. -/

namespace WellNestedWordProblem.GraphPair.Whitehead.Sheets

open Function WellNestedWordProblem.GraphPair.Whitehead.TreeRay

noncomputable section

variable {I E : Type} [Fintype I] (w : Multiword I E) (H : Subgroup (FreeGroup E))

/-- Move one letter along a cyclic word at a sheet of the cover. -/
def elevationStep : Equiv.Perm (Sheet H × Tag w) where
  toFun p := (advance H (letter (cyclicDir w p.2)) p.1, cyclicNext w p.2)
  invFun p := (advance H (letter (cyclicDir w ((cyclicNext w).symm p.2)))⁻¹ p.1,
    (cyclicNext w).symm p.2)
  left_inv p := by
    simp only [Equiv.symm_apply_apply, ← advance_mul, mul_inv_cancel, advance_one]
  right_inv p := by
    simp only [Equiv.apply_symm_apply, ← advance_mul, inv_mul_cancel, advance_one]

private def sheetState (p : FreeGroup E × Tag w) : Sheet H × Tag w :=
  (atSheet H p.1, p.2)

omit [Fintype I] in
private theorem step_projects : Semiconj (sheetState w H)
    (along (cyclicNext w) (cyclicDir w)) (elevationStep w H) := fun _ => rfl

omit [Fintype I] in
private theorem step_projects_zpow (p : FreeGroup E × Tag w) (j : ℤ) :
    sheetState w H (((along (cyclicNext w) (cyclicDir w)) ^ j) p) =
      ((elevationStep w H) ^ j) (sheetState w H p) := by
  let a := along (cyclicNext w) (cyclicDir w)
  let b := elevationStep w H
  let f := sheetState w H
  have inverse : Semiconj f a.symm b.symm := by
    intro x
    apply b.injective
    rw [b.apply_symm_apply]
    exact ((step_projects w H (a.symm x)).symm.trans (congrArg f (a.apply_symm_apply x)))
  change f ((a ^ j) p) = (b ^ j) (f p)
  cases j with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, ← Equiv.Perm.iterate_eq_pow] using
      (step_projects w H).iterate_right n p
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    change f ((a.symm ^ (n + 1)) p) = (b.symm ^ (n + 1)) (f p)
    simpa only [← Equiv.Perm.iterate_eq_pow] using inverse.iterate_right (n + 1) p

theorem elevation_step_iterate (min : Minimal w) (q : Sheet H) (t : Tag w) (n : ℕ) :
    (elevationStep w H)^[n] (q, t) =
      (advance H (prefixWordAt w t n) q, (cyclicNext w)^[n] t) := by
  classical
  have same := ((step_projects w H).iterate_right n (rep H q, t)).symm
  rw [forward_steps _ _ (immersed_multicycle min), pos_shift] at same
  change (elevationStep w H)^[n] (atSheet H (rep H q), t) =
    (atSheet H (rep H q * prefixWordAt w t n), (cyclicNext w)^[n] t) at same
  rwa [← advance_at, represents] at same

theorem elevation_step_laps (min : Minimal w) (q : Sheet H) (t : Tag w) (j k : ℕ) :
    (elevationStep w H)^[j * LoopCover.period (cyclicNext w) t + k] (q, t) =
      (advance H (prefixWordAt w t k) ((travel H (elevationWord w t))^[j] q), (cyclicNext w)^[k] t) := by
  let l := LoopCover.period (cyclicNext w) t
  let a := travel H (elevationWord w t)
  let b := elevationStep w H
  have lap (s : Sheet H) : b^[l] (s, t) = (a s, t) := by
    rw [show b^[l] (s, t) = _ from elevation_step_iterate w H min s t l, show (cyclicNext w)^[l] t = t from iterate_minimalPeriod]
    rfl
  have full (n : ℕ) : b^[n * l] (q, t) = (a^[n] q, t) := by
    induction n with
    | zero => simp only [Nat.zero_mul, Function.iterate_zero_apply]
    | succ n ih =>
      rw [Nat.succ_mul, Nat.add_comm (n * l) l, iterate_add_apply, ih, lap, iterate_succ_apply']
  change b^[j * l + k] (q, t) = (advance H (prefixWordAt w t k) (a^[j] q), (cyclicNext w)^[k] t)
  rw [Nat.add_comm, iterate_add_apply, full]
  exact elevation_step_iterate w H min _ t k

set_option maxHeartbeats 1250000 in
theorem deleted_iff_same_cycle [H.FiniteIndex] (min : Minimal w)
    (q s : Sheet H) (t u : Tag w) :
    deleted w H t q s u ↔ (elevationStep w H).SameCycle (q, t) (s, u) := by
  classical
  let b := elevationStep w H
  let l := LoopCover.period (cyclicNext w) t
  let m := lengthAt w H t q
  constructor
  · rintro ⟨p, sheet, tag⟩
    refine ⟨(p.1.val * l + p.2.val : ℕ), ?_⟩
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, elevation_step_laps w H min]
    exact Prod.ext sheet tag
  · intro same
    obtain ⟨n, hit⟩ := same.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hit
    have lp : 0 < l := permutation_period_pos (cyclicNext w) t
    have mp : 0 < m := permutation_period_pos (travel H (elevationWord w t)) q
    have closes : IsPeriodicPt b (m * l) (q, t) := by
      change b^[m * l] (q, t) = (q, t)
      have counted := elevation_step_laps w H min q t m 0
      have returns : (travel H (elevationWord w t))^[m] q = q := iterate_minimalPeriod
      rw [returns] at counted
      simpa only [Nat.add_zero, Function.iterate_zero_apply, prefixWordAt, LoopCover.prefixProduct,
        advance_one] using counted
    let r := n % (m * l)
    have bound : r < m * l := Nat.mod_lt _ (Nat.mul_pos mp lp)
    let p : LiftPos w H t q :=
      (⟨r / l, (Nat.div_lt_iff_lt_mul lp).mpr bound⟩, ⟨r % l, Nat.mod_lt _ lp⟩)
    have indices : p.1.val * l + p.2.val = r := by
      change r / l * l + r % l = r
      simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div r l
    have arrives : b^[r] (q, t) = (s, u) := (closes.iterate_mod_apply n).trans hit
    have eq := elevation_step_laps w H min q t p.1.val p.2.val
    change b^[p.1.val * l + p.2.val] (q, t) = (position w H t q p, (cyclicNext w)^[p.2.val] t) at eq
    rw [indices, arrives] at eq
    exact ⟨p, (congrArg Prod.fst eq).symm, (congrArg Prod.snd eq).symm⟩

set_option maxHeartbeats 1500000 in
/-- A labelled position is deleted exactly when its indexed line lies
in the orbit of the chosen line under the covering subgroup. -/
theorem deleted_iff_elevation_orbit [H.FiniteIndex] (min : Minimal w)
    (y x : FreeGroup E) (t u : Tag w) :
    deleted w H t (atSheet H y) (atSheet H x) u ↔
      ∃ h : H, lineOf (cyclicNext w) (cyclicDir w) x u =
        (h : FreeGroup E) • lineOf (cyclicNext w) (cyclicDir w) y t := by
  rw [deleted_iff_same_cycle w H min]
  let a := along (cyclicNext w) (cyclicDir w)
  let f := sheetState w H
  constructor
  · rintro ⟨j, hit⟩
    let p := (a ^ j) (y, t)
    have coords : f p = f (x, u) := (step_projects_zpow w H (y, t) j).trans hit
    have sub : x * p.1⁻¹ ∈ H := (same H).mp (congrArg Prod.fst coords)
    let h : H := ⟨x * p.1⁻¹, sub⟩
    have source : lineOf (cyclicNext w) (cyclicDir w) y t =
        lineOf (cyclicNext w) (cyclicDir w) p.1 p.2 := Quotient.sound ⟨j, rfl⟩
    have move : (h : FreeGroup E) * p.1 = x := by change (x * p.1⁻¹) * p.1 = x; group
    have tag : p.2 = u := congrArg Prod.snd coords
    exact ⟨h, by rw [source, shift_line, move, tag]⟩
  · rintro ⟨h, eq⟩
    have source : lineOf (cyclicNext w) (cyclicDir w) y t =
        lineOf (cyclicNext w) (cyclicDir w) ((h : FreeGroup E)⁻¹ * x) u := by
      simpa only [shift_line, inv_mul_cancel_left] using
        congrArg (fun l : IndexedLine (cyclicNext w) (cyclicDir w) => (h : FreeGroup E)⁻¹ • l) eq.symm
    obtain ⟨j, place⟩ := Quotient.exact source
    refine ⟨j, ?_⟩
    change ((elevationStep w H) ^ j) (f (y, t)) = f (x, u)
    rw [← step_projects_zpow w H (y, t) j]
    exact (congrArg f place).trans (Prod.ext (translate H h⁻¹ x) rfl)

end

end WellNestedWordProblem.GraphPair.Whitehead.Sheets

#print axioms WellNestedWordProblem.GraphPair.Whitehead.Sheets.deleted_iff_same_cycle
#print axioms WellNestedWordProblem.GraphPair.Whitehead.Sheets.deleted_iff_elevation_orbit
