import WellNestedWordProblem.AnnulusSplitting.CrossingDynamics
import WNGeometryCrossingPowers
import WNGeometryPoleOrbits

/-! The poles of a conjugate cyclic group are the translates of the
original poles. Independence of the periods can be read from pole pairs. -/

namespace WellNestedWordProblem.Geometry.RayBoundary

open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)

attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}
variable (m : Marking ev) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)

local notation "X" => Boundary (wordDistance m) (1 : G)
local notation "α" => boundaryAction m δ hyp

/-- The translate of a positive pole follows the positive powers of
the conjugate element. -/
theorem shadow_conjugate_of_boundaryAction (g : G) {a : G} {p : X}
    (live : Function.Injective (fun n : ℤ => a ^ n)) (along : Shadows m (repr p) (fun n => a ^ n)) :
    Shadows m (repr (α g p)) (fun n => (MulAut.conj g a) ^ n) := by
  let O := wordDistance m
  obtain ⟨B, close⟩ := along
  have alongShift : Shadows m (repr (α g p)) (axis g a false) := by
    refine ⟨3 * O.d 1 g + 3 * δ + B, fun n => ?_⟩
    obtain ⟨k, near⟩ := close n
    have translatedNear : O.d (g * (repr p).pt k) (g * a ^ n) ≤ B := by
      rw [translated m g]
      exact near
    have bound := (O.triangle ((repr (α g p)).pt k) (g * (repr p).pt k) (g * a ^ n)).trans
      (Nat.add_le_add (moved_track m δ hyp g p k) translatedNear)
    exact ⟨k, by simpa [axis, zpow_natCast] using bound⟩
  exact (tracks_axis_generator m δ hyp (α g p) g a false live alongShift).2.1

/-- The fixed points of any nonzero integral power of an infinite-order
element belong to its two-point pole set. -/
theorem fixed_integerPower_mem_poles {g : G} {p q x : X}
    (live : Function.Injective (fun n : ℤ => g ^ n))
    (along : Shadows m (repr p) (fun n => g ^ n)) (against : Shadows m (repr q) (fun n => g⁻¹ ^ n))
    (k : ℤ) (nonzero : k ≠ 0) (fix : α (g ^ k) x = x) : x ∈ ({p, q} : Set X) := by
  cases k with
  | ofNat n =>
    have positive : 0 < n := Nat.pos_of_ne_zero (fun eq => nonzero (by simp [eq]))
    exact CyclicWallTree.fixed_power_poles m δ hyp live along against n positive x (by simpa using fix)
  | negSucc n =>
    have inverseLive : Function.Injective (fun j : ℤ => g⁻¹ ^ j) := by
      intro i j same
      exact live (by simpa using same)
    have inverseAlong : Shadows m (repr p) (fun n => (g⁻¹)⁻¹ ^ n) := by simpa using along
    have fixed := CyclicWallTree.fixed_power_poles m δ hyp inverseLive against inverseAlong (n + 1) (Nat.succ_pos n) x
      (by simpa only [zpow_negSucc, inv_pow] using fix)
    rwa [Set.pair_comm] at fixed

/-- A two-point invariant set for an infinite-order element consists
of its attracting and repelling poles. -/
theorem invariant_pair_eq_poles {g : G} {p q x y : X}
    (live : Function.Injective (fun n : ℤ => g ^ n))
    (along : Shadows m (repr p) (fun n => g ^ n)) (against : Shadows m (repr q) (fun n => g⁻¹ ^ n))
    (distinct : x ≠ y) (forward : MapsTo (α g) ({x, y} : Set X) {x, y}) :
    ({x, y} : Set X) = {p, q} := by
  have square (u w : X) (uw : u ≠ w) (keep : MapsTo (α g) ({u, w} : Set X) {u, w}) : α (g ^ 2) u = u := by
    rcases mem_insert_iff.mp (keep (mem_insert u _)) with fixed | other
    · rw [pow_two, map_mul, Homeomorph.mul_apply, fixed, fixed]
    · have toW := mem_singleton_iff.mp other
      have toU : α g w = u :=
        (mem_insert_iff.mp (keep (mem_insert_of_mem _ (mem_singleton w)))).resolve_right fun h =>
          uw ((α g).injective (toW.trans (mem_singleton_iff.mp h).symm))
      rw [pow_two, map_mul, Homeomorph.mul_apply, toW, toU]
  have flip : MapsTo (α g) ({y, x} : Set X) {y, x} := by
    rw [Set.pair_comm y x]
    exact forward
  have first := CyclicWallTree.fixed_power_poles m δ hyp live along against 2 (by decide) x (square x y distinct forward)
  have second := CyclicWallTree.fixed_power_poles m δ hyp live along against 2 (by decide) y (square y x distinct.symm flip)
  simp only [mem_insert_iff, mem_singleton_iff] at first second
  rcases first with xp | xq <;> rcases second with yp | yq
  · exact (distinct (xp.trans yp.symm)).elim
  · rw [xp, yq]
  · rw [xq, yp, Set.pair_comm q p]
  · exact (distinct (xq.trans yq.symm)).elim

include δ hyp in
/-- Infinite cyclic groups with disjoint pole pairs share only the
identity among their powers. -/
theorem trivial_common_period_of_disjoint_poles {a b : G} {p q r s : X}
    (liveA : Function.Injective (fun n : ℤ => a ^ n)) (liveB : Function.Injective (fun n : ℤ => b ^ n))
    (alongA : Shadows m (repr p) (fun n => a ^ n)) (alongB : Shadows m (repr r) (fun n => b ^ n))
    (againstB : Shadows m (repr s) (fun n => b⁻¹ ^ n))
    (apart : Disjoint ({p, q} : Set X) {r, s}) :
    ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1 := by
  intro i j same
  by_contra nontrivial
  have jnz : j ≠ 0 := fun zero => nontrivial (by simp [same, zero])
  let H := boundaryStab α ({p} : Set X)
  have stabilizes : a ∈ H := by
    change α a '' ({p} : Set X) = {p}
    have fixed : α a p = p := fixed_shadow m δ hyp p liveA alongA
    rw [Set.image_singleton, fixed]
  have fixedA : α (a ^ i) p = p := by
    have preserved := H.zpow_mem stabilizes i
    change α (a ^ i) '' ({p} : Set X) = {p} at preserved
    rwa [Set.image_singleton, Set.singleton_eq_singleton_iff] at preserved
  have fixedB := fixed_integerPower_mem_poles m δ hyp liveB alongB againstB j jnz (same ▸ fixedA)
  exact Set.disjoint_left.mp apart (mem_insert p _) fixedB

/-- A cyclic translation moves a pole pair disjoint from its own poles
to a disjoint copy of that pair. -/
theorem pole_pair_disjoint_translate_by_independent_period {a b : G} {p q r s : X}
    (liveA : Function.Injective (fun n : ℤ => a ^ n)) (liveB : Function.Injective (fun n : ℤ => b ^ n))
    (alongA : Shadows m (repr p) (fun n => a ^ n)) (againstA : Shadows m (repr q) (fun n => a⁻¹ ^ n))
    (alongB : Shadows m (repr r) (fun n => b ^ n)) (againstB : Shadows m (repr s) (fun n => b⁻¹ ^ n))
    (apart : Disjoint ({p, q} : Set X) {r, s}) :
    Disjoint (α a '' ({r, s} : Set X)) {r, s} := by
  rcases pole_pair_orbits m δ hyp liveB alongB againstB a with same | disjoint
  · let _ : T2Space X := hausdorff_boundary m δ hyp
    have forward : MapsTo (α a) ({r, s} : Set X) {r, s} :=
      fun _ hit => same ▸ mem_image_of_mem _ hit
    have away : r ≠ q := fun eq => Set.disjoint_left.mp apart (mem_insert_of_mem _ (mem_singleton q))
      (Or.inl eq.symm)
    have attracting := attracting_pole_mem_closed_forward_invariant m δ hyp liveA alongA againstA
      ((Set.finite_singleton s).insert r).isClosed forward (mem_insert r _) away
    exact (Set.disjoint_left.mp apart (mem_insert p _) attracting).elim
  · exact disjoint

#print axioms shadow_conjugate_of_boundaryAction
#print axioms trivial_common_period_of_disjoint_poles
#print axioms pole_pair_disjoint_translate_by_independent_period

end WellNestedWordProblem.Geometry.RayBoundary
