import WellNestedWordProblem.RelativeSurfaceMaps.SurfaceMaps
import WellNestedWordProblem.RelativeSurfaceMaps.CorePhysicalLoops
import WellNestedWordProblem.RelativeSurfaceMaps.LeaflessCore
import WNGraphPairFreeProductBasis

/-! Realize an injective marked free pair by its actual finite
folded core, with closed reduced representatives of the peripheral
cyclic walks and the same Euler characteristic. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
open WellNestedWordProblem.GraphPair.Whitehead.Sheets

noncomputable section

variable {I J A E : Type} [DecidableEq E]
variable {target : I → FreeGroup E} {rim : J → FreeGroup A} (f : Hom target rim)

omit [DecidableEq E] in
theorem positive_peripheral_read (j : J) :
    f.hom (signed (f.sign j) (rim j)) =
      f.turn j * target (f.port j) ^ f.degree j * (f.turn j)⁻¹ := by
  rw [← signed_map, f.reads]
  cases f.sign j <;> simp [signed, inv_pow, mul_inv_rev, mul_assoc]

/-- A stabilizing power of the original peripheral is a multiple
of the specified degree, at the exact marked coset of the map. -/
theorem power_in_peripheral_image (j : J) (live : ¬IsOfFinOrder (target (f.port j))) (n : ℤ) :
    f.turn j * target (f.port j) ^ n * (f.turn j)⁻¹ ∈ f.hom.range ↔ (f.degree j : ℤ) ∣ n := by
  let t := f.turn j
  let a := target (f.port j)
  let d := f.degree j
  let x := signed (f.sign j) (rim j)
  have read : f.hom x = t * a ^ d * t⁻¹ := positive_peripheral_read f j
  change t * a ^ n * t⁻¹ ∈ f.hom.range ↔ (d : ℤ) ∣ n
  constructor
  · rintro ⟨y, hit⟩
    have turn : t⁻¹ * f.hom y * t ∈ Subgroup.zpowers a := by
      have eq : t⁻¹ * f.hom y * t = a ^ n := by rw [hit]; group
      exact ⟨n, eq.symm⟩
    have inside := (f.essential j j y rfl turn).2
    have same : Subgroup.zpowers (rim j) = Subgroup.zpowers x := by
      cases h : f.sign j <;> simp [x, signed, h, Subgroup.zpowers_inv]
    rw [same] at inside
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp inside
    refine ⟨m, ?_⟩
    have origin : f.hom (x ^ m) = t * a ^ ((d : ℤ) * m) * t⁻¹ := by
      rw [map_zpow, read, zpow_mul, zpow_natCast, conj_zpow]
    have exponents : a ^ ((d : ℤ) * m) = a ^ n := by
      simpa [mul_assoc] using congrArg (fun z : FreeGroup E => t⁻¹ * z * t) (origin.symm.trans hit)
    exact ((injective_zpow_iff_not_isOfFinOrder.mpr live) exponents).symm
  · rintro ⟨m, rfl⟩
    exact ⟨x ^ m, by rw [map_zpow, read, zpow_mul, zpow_natCast, conj_zpow]⟩

variable (M : CoreModel f.hom.range)

/-- Written in the root coordinate of the core, before cyclic
reduction, the positive target generator of a peripheral. -/
def corePeripheral (j : J) : FreeGroup E :=
  (MulAut.conj (M.offset⁻¹ * f.turn j)) (target (f.port j))

theorem core_peripheral_loop (j : J) :
    ∃ (u : M.V) (p : Word M.E),
      M.site u = atSheet f.hom.range (M.offset * conjugator (corePeripheral f M j)) ∧
      Trace M.src M.dst u p u ∧
      rename M.label p = (List.replicate (f.degree j) (cyclicWord (corePeripheral f M j))).flatten ∧
      (cyclicWord (corePeripheral f M j)).length = (cyclicWord (target (f.port j))).length := by
  let y := corePeripheral f M j
  have inside : M.offset * y ^ f.degree j * M.offset⁻¹ ∈ f.hom.range := by
    refine ⟨signed (f.sign j) (rim j), ?_⟩
    rw [positive_peripheral_read f j]
    change f.turn j * target (f.port j) ^ f.degree j * (f.turn j)⁻¹ =
      M.offset * ((MulAut.conj (M.offset⁻¹ * f.turn j)) (target (f.port j))) ^ f.degree j * M.offset⁻¹
    rw [← map_pow, MulAut.conj_apply]
    group
  let seats : Seats f.hom.range M.src M.dst M.label := ⟨M.site, M.injective, M.edge⟩
  obtain ⟨u, p, place, walk, reads⟩ :=
    peripheral_loop seats M.tree.tree.root M.offset y M.base_site (f.degree j)
      (f.positive j) (M.lifts inside)
  exact ⟨u, p, place, walk, reads, length_conjugate _ _ _ (show y = _ from rfl)⟩

variable [Fintype A]

omit [DecidableEq E] in
theorem core_free_rank : Nat.card (NonTree M.tree) = Nat.card A := by
  classical
  let map := embedding (l := M.label) M.tree
  let g : FreeGroup (NonTree M.tree) ≃* map.range :=
    MulEquiv.ofBijective map.rangeRestrict
      ⟨fun _ _ h => folded_injective M.folded M.tree (congrArg Subtype.val h), map.rangeRestrict_surjective⟩
  let m : map.range ≃* f.hom.range :=
    ((MulAut.conj M.offset).subgroupMap map.range).trans (MulEquiv.subgroupCongr M.image)
  let i : FreeGroup A ≃* f.hom.range :=
    MulEquiv.ofBijective f.hom.rangeRestrict
      ⟨fun _ _ h => f.faithful (congrArg Subtype.val h), f.hom.rangeRestrict_surjective⟩
  let f₀ := (g.trans m).trans i.symm
  let _ := Fintype.ofFinite (NonTree M.tree)
  have rank := Group.rank_congr f₀
  rw [MarshallHall.rank_freeGroup_finite, MarshallHall.rank_freeGroup_finite] at rank
  simpa only [Nat.card_eq_fintype_card] using rank

omit [DecidableEq E] in
theorem core_euler :
    (Nat.card M.E : ℤ) - Nat.card M.V = (Nat.card A : ℤ) - 1 := by
  classical
  let _ := Fintype.ofFinite M.V
  let _ := Fintype.ofFinite M.E
  have count := euler M.tree
  rw [core_free_rank f M, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at count
  omega

/-- Every noncyclic free pair appearing in the competitor has such
a leafless core and a physical peripheral walk for each boundary. -/
theorem leafless_core_with_peripherals [Finite E] [Nontrivial A] :
    ∃ M : CoreModel f.hom.range,
      (∀ v, 2 ≤ degree M.src M.dst v) ∧
      (Nat.card M.E : ℤ) - Nat.card M.V = (Nat.card A : ℤ) - 1 ∧
      ∀ j, ∃ (u : M.V) (p : Word M.E),
        M.site u = atSheet f.hom.range (M.offset * conjugator (corePeripheral f M j)) ∧
        Trace M.src M.dst u p u ∧
        rename M.label p = (List.replicate (f.degree j) (cyclicWord (corePeripheral f M j))).flatten ∧
        (cyclicWord (corePeripheral f M j)).length = (cyclicWord (target (f.port j))).length := by
  classical
  have fg : f.hom.range.FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective f.hom.rangeRestrict_surjective)
  have nontrivial : f.hom.range ≠ ⊥ := by
    intro bottom
    let e : A := Classical.choice inferInstance
    have member : f.hom (FreeGroup.of e) ∈ f.hom.range := ⟨FreeGroup.of e, rfl⟩
    rw [bottom, Subgroup.mem_bot] at member
    exact FreeGroup.of_ne_one e (f.faithful (member.trans (map_one f.hom).symm))
  obtain ⟨M, leafless⟩ := CoreModel.exists_leafless fg nontrivial
  exact ⟨M, leafless, core_euler f M, core_peripheral_loop f M⟩

end

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.power_in_peripheral_image
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.leafless_core_with_peripherals
