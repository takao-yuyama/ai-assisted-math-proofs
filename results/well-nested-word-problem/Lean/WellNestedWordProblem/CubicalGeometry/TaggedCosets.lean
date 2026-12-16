import WellNestedWordProblem.CubicalGeometry.DeepIntersections
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The action on labelled left cosets of a family of subgroups.
Distinct labels are retained, including when two subgroups coincide. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open scoped Pointwise
variable {G I : Type} [Group G]

structure Coset (H : I → Subgroup G) where
  label : I
  coset : G ⧸ H label

instance instMulActionCoset (H : I → Subgroup G) : MulAction G (Coset H) where
  smul g x := ⟨x.label, g • x.coset⟩
  one_smul x := by
    cases x with | mk i q => exact congrArg (Coset.mk i) (one_smul G q)
  mul_smul g h x := by
    cases x with | mk i q => exact congrArg (Coset.mk i) (mul_smul g h q)

theorem coset_mk_inj (H : I → Subgroup G) (i : I) :
    Function.Injective (Coset.mk i : G ⧸ H i → Coset H) := by
  intro a b e
  injection e

def representative (H : I → Subgroup G) (i : I) (r : G) : Coset H := ⟨i, QuotientGroup.mk r⟩

theorem fixes_rep (H : I → Subgroup G) (i : I) (r g : G) :
    g • representative H i r = representative H i r ↔ r⁻¹*g*r ∈ H i := by
  change Coset.mk i (g • (QuotientGroup.mk r : G ⧸ H i)) = Coset.mk i (QuotientGroup.mk r) ↔ _
  rw [(coset_mk_inj H i).eq_iff, MulAction.Quotient.smul_coe]
  constructor
  · intro eq
    have yes := QuotientGroup.eq.mp eq.symm
    simpa [mul_assoc] using yes
  · intro yes
    exact (QuotientGroup.eq.mpr (by simpa [mul_assoc] using yes)).symm

theorem own_rep (H : I → Subgroup G) (x : Coset H) :
    representative H x.label x.coset.out = x := by
  cases x with
  | mk i q => exact congrArg (Coset.mk i) (QuotientGroup.out_eq' q)

theorem fixes_coset (H : I → Subgroup G) (x : Coset H) (g : G) :
    g • x = x ↔ x.coset.out⁻¹*g*x.coset.out ∈ H x.label := by
  simpa only [own_rep] using fixes_rep H x.label x.coset.out g

theorem fixed_cosets (H : I → Subgroup G) [DecidableEq (Coset H)] (c : Finset (Coset H)) {g : G} :
    g ∈ pointwise G c ↔ ∀ x : c, x.val.coset.out⁻¹*g*x.val.coset.out ∈ H x.val.label := by
  rw [mem_fixingSubgroup_iff]
  exact ⟨fun all x => (fixes_coset H x.val g).mp (all x.val x.property),
    fun all x hx => (fixes_coset H x g).mpr (all ⟨x,hx⟩)⟩

theorem translate_rep (H : I → Subgroup G) (g : G) (i : I) (r a : G) (mem : a ∈ H i) :
    representative H i (g*(r*a)) = g • representative H i r := by
  change Coset.mk i (QuotientGroup.mk (g*(r*a))) = Coset.mk i (g • (QuotientGroup.mk r : G ⧸ H i))
  rw [MulAction.Quotient.smul_coe, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ mem]
  rfl

#print axioms fixed_cosets
end WellNestedWordProblem.CubicalGeometry.Depth
