import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralCover
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The named peripheral elevations of a normal cover are exactly
the orbit representatives of its restricted peripheral action. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.Cover

open Function WellNestedWordProblem.SurfaceGraph.Schreier
variable {G Q I P : Type} [Group G] [Group Q] [Fintype Q] [MulAction G P]
variable (π : G →* Q) (onto : Surjective π) (a : I → G) (base : I → P)

noncomputable def flag (e : Elevation π a) : P := turn π onto a e • base e.1

section Flags
variable (spans : ∀ i, MulAction.stabilizer G (base i) = Subgroup.zpowers (a i))
include spans

private theorem find_peripheral (e f : Elevation π a) (g : π.ker) (same : e.1 = f.1)
    (hit : (g : G) • flag π onto a base e = flag π onto a base f) :
    e = f ∧ g ∈ Subgroup.zpowers (rim π onto a f) := by
  have fixes : ((turn π onto a f)⁻¹ * (g : G) * turn π onto a e) ∈
      MulAction.stabilizer G (base f.1) := by
    change ((turn π onto a f)⁻¹ * (g : G) * turn π onto a e) • base f.1 = base f.1
    change (g : G) • (turn π onto a e • base e.1) = turn π onto a f • base f.1 at hit
    rw [← same, mul_smul, mul_smul, hit, inv_smul_smul, same]
  rw [spans] at fixes
  exact (map π onto a).essential e f g same fixes

theorem flag_stabilizer (e : Elevation π a) :
    letI := MulAction.compHom P π.ker.subtype
    MulAction.stabilizer π.ker (flag π onto a base e) = Subgroup.zpowers (rim π onto a e) := by
  let _ := MulAction.compHom P π.ker.subtype
  refine le_antisymm (fun g fixes => (find_peripheral π onto a base spans e e g rfl fixes).2) ?_
  apply Subgroup.zpowers_le.mpr
  change ((rim π onto a e : G) • flag π onto a base e) = flag π onto a base e
  let t := turn π onto a e
  have pow : (a e.1 ^ index π a e) • base e.1 = base e.1 := by
    change a e.1 ^ index π a e ∈ MulAction.stabilizer G (base e.1)
    rw [spans]
    exact (Subgroup.zpowers (a e.1)).pow_mem (Subgroup.mem_zpowers _) _
  change (t * a e.1 ^ index π a e * t⁻¹) • (t • base e.1) = t • base e.1
  rw [← mul_smul, inv_mul_cancel_right, mul_smul, pow]

set_option maxHeartbeats 850000 in
theorem flag_orbits
    (names : Bijective (fun i => (⟦base i⟧ : MulAction.orbitRel.Quotient G P))) :
    letI := MulAction.compHom P π.ker.subtype
    Bijective (fun e : Elevation π a => (⟦flag π onto a base e⟧ : MulAction.orbitRel.Quotient π.ker P)) := by
  let _ := MulAction.compHom P π.ker.subtype
  have orig (e : Elevation π a) :
      (⟦flag π onto a base e⟧ : MulAction.orbitRel.Quotient G P) = ⟦base e.1⟧ :=
    Quotient.sound (MulAction.orbitRel_apply.mpr ⟨turn π onto a e, rfl⟩)
  constructor
  · intro e f eq
    have relation := MulAction.orbitRel_apply.mp (Quotient.exact eq.symm)
    obtain ⟨g, hit⟩ := relation
    have old : (⟦flag π onto a base f⟧ : MulAction.orbitRel.Quotient G P) =
        ⟦flag π onto a base e⟧ :=
      Quotient.sound (MulAction.orbitRel_apply.mpr ⟨(g : G), hit⟩)
    have same : e.1 = f.1 := names.1 ((orig e).symm.trans (old.symm.trans (orig f)))
    exact (find_peripheral π onto a base spans e f g same hit).1
  · intro q
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    obtain ⟨i, eq⟩ := names.2 (⟦p⟧ : MulAction.orbitRel.Quotient G P)
    obtain ⟨g, hit⟩ := MulAction.orbitRel_apply.mp (Quotient.exact eq.symm)
    let e : Elevation π a := ⟨i, ⟦π g⟧⟩
    have inCoset : e.2.out⁻¹ * π g ∈ Subgroup.zpowers (π (a i)) :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact e.2.out_eq)
    obtain ⟨n, power⟩ := Subgroup.mem_zpowers_iff.mp inCoset
    have image : π g = π (turn π onto a e) * (π (a i)) ^ n := by
      rw [projection, power, mul_inv_cancel_left]
    let t := turn π onto a e
    let h : π.ker := ⟨g * a i ^ (-n) * t⁻¹, by
      change π (g * a i ^ (-n) * t⁻¹) = 1
      rw [map_mul, map_mul, map_zpow, map_inv, image, zpow_neg, mul_inv_cancel_right, mul_inv_cancel]⟩
    have fix : a i ^ (-n) • base i = base i := by
      change a i ^ (-n) ∈ MulAction.stabilizer G (base i)
      rw [spans]
      exact ⟨-n, rfl⟩
    have arrives : h • flag π onto a base e = p := by
      change (g * a i ^ (-n) * t⁻¹) • (t • base i) = p
      rw [← mul_smul, inv_mul_cancel_right, mul_smul, fix]
      exact hit
    exact ⟨e, (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨h, arrives⟩)).symm⟩

end Flags

include onto in
theorem rim_infinite (e : Elevation π a) (infinite : ¬IsOfFinOrder (a e.1)) :
    ¬ IsOfFinOrder (rim π onto a e) := by
  intro tor
  obtain ⟨m, pm, equal⟩ := tor.exists_pow_eq_one
  let t := turn π onto a e
  let n := index π a e
  have eq : (t * (a e.1)^n * t⁻¹)^m = 1 := congrArg (fun h : π.ker => (h : G)) equal
  rw [conj_pow] at eq
  have power : ((a e.1)^n)^m = 1 := by
    simpa [mul_assoc] using congrArg (fun x : G => t⁻¹ * x * t) eq
  exact infinite ((isOfFinOrder_iff_pow_eq_one.mpr ⟨m, pm, power⟩).of_pow (orderOf_pos _).ne')

#print axioms flag_stabilizer
#print axioms flag_orbits
#print axioms rim_infinite

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.Cover
