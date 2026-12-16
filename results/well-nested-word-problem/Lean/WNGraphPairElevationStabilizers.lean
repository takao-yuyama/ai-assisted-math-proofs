import WNGraphPairSimpleLift
import WNGraphPairLineStabilizer

namespace WellNestedWordProblem.GraphPair.Whitehead.Sheets

open Function WellNestedWordProblem.GraphPair.Whitehead.TreeRay

noncomputable section

theorem travel_zpow_apply {G : Type} [Group G] (H : Subgroup G)
    (a : G) (q : Sheet H) (n : ℤ) :
    ((travel H a) ^ n) q = advance H (a ^ n) q := by
  cases n with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, ← Equiv.Perm.iterate_eq_pow] using
      laps H a q n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    change ((travel H a⁻¹) ^ (n + 1)) q = advance H (a⁻¹ ^ (n + 1)) q
    rw [← Equiv.Perm.iterate_eq_pow, laps]

/-- The covering subgroup acts on the same indexed lines by restriction. -/
instance restrictedLineAction {T E : Type} (next : Equiv.Perm T) (dir : T → Direction E)
    (H : Subgroup (FreeGroup E)) : MulAction H (IndexedLine next dir) :=
  MulAction.compHom _ H.subtype

variable {I E : Type} [Fintype I] (w : Multiword I E) (H : Subgroup (FreeGroup E))

/-- The elevated loop generates the full stabilizer of its indexed line
in the covering subgroup, including when the original word is a power. -/
theorem elevation_stabilizer (min : Minimal w) (x : FreeGroup E) (t : Tag w) :
    MulAction.stabilizer H (lineOf (cyclicNext w) (cyclicDir w) x t) =
      Subgroup.zpowers (elevated w H x t) := by
  classical
  let L := lineOf (cyclicNext w) (cyclicDir w) x t
  let b := elevationWord w t
  let q := atSheet H x
  let m := lengthAt w H t q
  let conj := (MulAut.conj x).toMonoidHom
  have ambient : MulAction.stabilizer (FreeGroup E) L = Subgroup.zpowers (conj b) := by
    have place : x • lineOf (cyclicNext w) (cyclicDir w) 1 t = L := by
      simp [L]
    rw [← place, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
      line_stabilizer _ _ (immersed_multicycle min), MonoidHom.map_zpowers]
    rfl
  have exponent (n : ℤ) : conj b ^ n ∈ H ↔ (m : ℤ) ∣ n := by
    rw [← map_zpow]
    change x * b ^ n * x⁻¹ ∈ H ↔ _
    rw [← (same H), ← advance_at, ← travel_zpow_apply]
    rw [eq_comm]
    exact MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := travel H b) (b := q) (n := n)
  have base : (elevated w H x t : FreeGroup E) = (conj b) ^ m := by
    rw [← map_pow]
    rfl
  ext h
  change (h : FreeGroup E) ∈ MulAction.stabilizer (FreeGroup E) L ↔
    h ∈ Subgroup.zpowers (elevated w H x t)
  rw [ambient]
  constructor
  · rintro ⟨n, power⟩
    change conj b ^ n = (h : FreeGroup E) at power
    have inside : conj b ^ n ∈ H := by rw [power]; exact h.property
    obtain ⟨j, hj⟩ := (exponent n).mp inside
    refine ⟨j, Subtype.ext ?_⟩
    change H.subtype (elevated w H x t ^ j) = (h : FreeGroup E)
    rw [map_zpow, show H.subtype (elevated w H x t) = _ from base, ← zpow_natCast,
      ← zpow_mul, ← hj]
    exact power
  · rintro ⟨j, rfl⟩
    refine ⟨(m : ℤ) * j, ?_⟩
    change (conj b) ^ ((m : ℤ) * j) = H.subtype (elevated w H x t ^ j)
    rw [map_zpow, show H.subtype (elevated w H x t) = _ from base, zpow_mul, zpow_natCast]

end

end WellNestedWordProblem.GraphPair.Whitehead.Sheets

#print axioms WellNestedWordProblem.GraphPair.Whitehead.Sheets.elevation_stabilizer
