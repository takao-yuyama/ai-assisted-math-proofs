import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
open scoped Pointwise
variable {G : Type} [Group G]

abbrev Class (G : Type) [Group G] := MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)

def direction (x : G) : Class G := ⟦Subgroup.centralizer ({x} : Set G)⟧

theorem centralizer_conj (g x : G) :
    ConjAct.toConjAct g • Subgroup.centralizer ({x} : Set G) =
      Subgroup.centralizer ({(MulAut.conj g) x} : Set G) := by
  let f := (MulAut.conj g)
  change (Subgroup.centralizer _).map f.toMonoidHom = Subgroup.centralizer _
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change f y * f x = f x * f y
    rw [← map_mul, ← map_mul]
    exact congrArg f (Subgroup.mem_centralizer_singleton_iff.mp hy)
  · intro hz
    refine ⟨f.symm z, ?_, f.apply_symm_apply z⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply f.injective
    simpa only [map_mul, f.apply_symm_apply] using
      (Subgroup.mem_centralizer_singleton_iff.mp hz)

@[simp] theorem conjugate_direction (g x : G) : direction ((MulAut.conj g) x) = direction x := by
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  exact MulAction.mem_orbit_iff.mpr ⟨ConjAct.toConjAct g, centralizer_conj g x⟩

variable (cyclic : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))

include cyclic in
theorem same_centralizer {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) (h : Commute x y) :
    Subgroup.centralizer ({x} : Set G) = Subgroup.centralizer ({y} : Set G) := by
  have le {a b : G} (ha : a ≠ 1) (hb : Commute b a) :
      Subgroup.centralizer ({a} : Set G) ≤ Subgroup.centralizer ({b} : Set G) := by
    let H := Subgroup.centralizer ({a} : Set G)
    let _ : IsCyclic H := cyclic a ha
    let _ : CommGroup H := IsCyclic.commGroup
    intro c hc
    let b' : H := ⟨b, Subgroup.mem_centralizer_singleton_iff.mpr hb⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (mul_comm (⟨c, hc⟩ : H) b'))
  exact le_antisymm (le hx h.symm) (le hy h)

include cyclic in
theorem same_direction {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) (h : Commute x y) :
    direction x = direction y := congrArg Quotient.mk'' (same_centralizer cyclic hx hy h)

include cyclic in
/-- A representative for each direction can be chosen as a generator
of its centralizer. Any other element with the same direction is a
conjugate of a power of this representative. -/
theorem generator_and_powers (x : G) (hx : x ≠ 1) :
    ∃ z : G, z ≠ 1 ∧ ∀ y : G, direction y = direction x →
      ∃ (g : G) (n : ℤ), y = (MulAut.conj g) (z ^ n) := by
  let C := Subgroup.centralizer ({x} : Set G)
  obtain ⟨z, root⟩ := C.isCyclic_iff_exists_zpowers_eq_top.mp (cyclic x hx)
  have xmem : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have non : z ≠ 1 := by
    intro h
    rw [h, Subgroup.zpowers_one_eq_bot] at root
    exact hx (Subgroup.mem_bot.mp (root ▸ xmem))
  refine ⟨z, non, ?_⟩
  intro y eq
  obtain ⟨g, conjugate⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact eq))
  have belongs : y ∈ g • C := conjugate.symm ▸
    (Subgroup.mem_centralizer_singleton_iff.mpr rfl : y ∈ Subgroup.centralizer ({y} : Set G))
  obtain ⟨p, hp, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists ..).mp belongs
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (root ▸ hp)
  exact ⟨ConjAct.ofConjAct g, n, rfl⟩

#print axioms generator_and_powers
end WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
