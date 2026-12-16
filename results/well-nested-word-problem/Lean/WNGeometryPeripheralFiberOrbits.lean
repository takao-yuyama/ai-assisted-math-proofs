import WNGeometryPeriodicPoles

/-! Only finitely many fibres in any one peripheral orbit can contain
pairs at a prescribed visual separation. A repelling pole in the
initial fibre makes the orbit constant. Otherwise north–south dynamics
puts the entire fibre in a small cone. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open Set Topology WellNestedWordProblem.Geometry.Relative
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup

variable {G T J I : Type} [GroupLaw G] {ev : T → G} {A : Axes G J I}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1 : G)
local notation "β" => boundaryAction m C hyp
variable {Z : Type} [TopologicalSpace Z] [T1Space Z]

private theorem finite_separated_positive_fibres
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (α : G →* Z ≃ₜ Z) (q : Y → Z) (cont : Continuous q)
    (equiv : ∀ g x, q (β g x) = α g (q x)) (d : G)
    (di : Function.Injective (fun i : ℤ => d ^ i)) (z' : Z) (k : ℕ) :
    {z : Z | (∃ n : ℕ, α (d ^ n) z' = z) ∧
      ∃ x y, q x = z ∧ q y = z ∧ ¬Close x y k}.Finite := by
  obtain ⟨p, r, _, pos, neg⟩ := exists_power_poles m C hyp wp d di
  by_cases hit : q r = z'
  · have inv : Function.Injective (fun i : ℤ => d⁻¹ ^ i) := by
      intro i j e
      exact di (by simpa using e)
    have fixed : β d⁻¹ r = r := fixed_shadow m C hyp r inv neg
    have back : α d⁻¹ z' = z' := by rw [← hit, ← equiv, fixed]
    have fix : α d z' = z' := by
      rw [map_inv, Homeomorph.inv_apply] at back
      exact ((α d).symm_apply_eq.mp back).symm
    have same (n : ℕ) : α (d ^ n) z' = z' := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', map_mul, Homeomorph.mul_apply, ih, fix]
    apply (finite_singleton z').subset
    rintro _ ⟨⟨n, rfl⟩, _⟩
    exact same n
  · let U := {x : Y | Close p x (k + C)}
    obtain ⟨N, shrink⟩ := north_south m C hyp p r di pos neg (interior U)
      (q ⁻¹' ({z'} : Set Z)ᶜ) isOpen_interior (mem_interior_iff_mem_nhds.mpr (cone_nhds C hyp p _))
      (isClosed_singleton.isOpen_compl.preimage cont) hit
    apply ((finite_Iio N).image (fun n : ℕ => α (d ^ n) z')).subset
    rintro _ ⟨⟨n, rfl⟩, x, y, hx, hy, apart⟩
    refine ⟨n, ?_, rfl⟩
    by_contra outside
    have large : N ≤ n := le_of_not_gt outside
    have close (u : Y) (hu : q u = α (d ^ n) z') : Close p u (k + C) := by
      let v := (β (d ^ n)).symm u
      have equal : β (d ^ n) v = u := (β (d ^ n)).apply_symm_apply _
      have inside : q v = z' := (α (d ^ n)).injective (by rw [← equiv, equal, hu])
      have pushed : β (d ^ n) v ∈ U :=
        interior_subset (shrink n large v (fun bad => bad inside))
      rwa [equal] at pushed
    exact apart (both_comp C hyp 1 k (close_symm (close x hx)) (close y hy))

theorem finite_separated_peripheral_fibers (P : Presentation A) (big : Powers.BigPowers A.gen)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (α : G →* Z ≃ₜ Z) (q : Y → Z) (cont : Continuous q)
    (equiv : ∀ g x, q (β g x) = α g (q x)) (j : J) (z' : Z) (k : ℕ) :
    {z : Z | (∃ h, Peripheral A j h ∧ α h z' = z) ∧
      ∃ x y, q x = z ∧ q y = z ∧ ¬Close x y k}.Finite := by
  let a := A.gen (A.base j)
  have live : Function.Injective (fun i : ℤ => a ^ i) := axis_injective big j
  have inv : Function.Injective (fun i : ℤ => a⁻¹ ^ i) := by
    intro i l e
    exact live (by simpa using e)
  have finite (r : G) :=
    (finite_separated_positive_fibres m C hyp wp α q cont equiv a live (α r z') k).union
      (finite_separated_positive_fibres m C hyp wp α q cont equiv a⁻¹ inv (α r z') k)
  apply ((P.reps j).finite_toSet.biUnion (fun r _ => finite r)).subset
  rintro _ ⟨⟨h, hh, rfl⟩, witnesses⟩
  obtain ⟨flip, r, hr, n, eq⟩ := P.spell j h hh
  change h = MullerSchupp.CyclicWeightCoordinates.zpow a (sign flip (n : ℤ)) * r at eq
  rw [Electric.Combing.integerPower] at eq
  apply mem_iUnion₂.mpr
  refine ⟨r, hr, ?_⟩
  cases flip with
  | false =>
    left
    refine ⟨⟨n, ?_⟩, witnesses⟩
    simp [eq, sign, map_mul, Homeomorph.mul_apply]
  | true =>
    right
    refine ⟨⟨n, ?_⟩, witnesses⟩
    simp [eq, sign, map_mul, Homeomorph.mul_apply]

#print axioms finite_separated_peripheral_fibers
end WellNestedWordProblem.Geometry.RayBoundary
