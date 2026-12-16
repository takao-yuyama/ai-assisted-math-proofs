import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! Maximal collections of distinct cosets with infinite common
stabilizer yield almost malnormal peripheral groups. This part of the
height argument uses only the action on cosets. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open scoped Pointwise
variable (G : Type) {X : Type} [Group G] [MulAction G X] [DecidableEq X]

abbrev pointwise (c : Finset X) := fixingSubgroup G (c : Set X)
abbrev setwise (c : Finset X) := MulAction.stabilizer G c

private theorem smul_member (c : Finset X) (g : setwise G c) (x : c) : g.val • x.val ∈ c := by
  have eq : g.val • c = c := g.property
  exact (congrArg (fun s : Finset X => g.val • x.val ∈ s) eq).mp (Finset.smul_mem_smul_finset x.property)

def permutation (c : Finset X) : setwise G c →* Equiv.Perm c where
  toFun g := {
    toFun := fun x => ⟨g.val • x.val, smul_member G c g x⟩
    invFun := fun x => ⟨g.val⁻¹ • x.val, smul_member G c g⁻¹ x⟩
    left_inv := fun x => Subtype.ext (inv_smul_smul g.val x.val)
    right_inv := fun x => Subtype.ext (smul_inv_smul g.val x.val) }
  map_one' := Equiv.ext (fun x => Subtype.ext (one_smul G x.val))
  map_mul' g h := Equiv.ext (fun x => Subtype.ext (mul_smul g.val h.val x.val))

theorem pointwise_le (c : Finset X) : pointwise G c ≤ setwise G c := by
  intro g mem
  change g • c = c
  ext x
  constructor
  · rintro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hx
    simpa [(mem_fixingSubgroup_iff G).mp mem y hy] using hy
  · intro hx
    exact Finset.mem_smul_finset.mpr ⟨x,hx,(mem_fixingSubgroup_iff G).mp mem x hx⟩

theorem pointwise_finite_index (c : Finset X) : ((pointwise G c).subgroupOf (setwise G c)).FiniteIndex := by
  apply Subgroup.finiteIndex_of_le (H := (permutation G c).ker)
  intro g hg
  apply (mem_fixingSubgroup_iff G).mpr
  intro x hx
  have eq : permutation G c g = 1 := hg
  exact congrArg (fun y : c => y.val) (congrArg (fun p : Equiv.Perm c => p ⟨x,hx⟩) eq)

theorem infinite_union (c d : Finset X) (inf_ : Infinite (setwise G c ⊓ setwise G d : Subgroup G)) :
    Infinite (pointwise G (c ∪ d)) := by
  let H := setwise G c ⊓ setwise G d
  have toUnion : H ≤ setwise G (c ∪ d) := by
    intro g hg
    change g • (c ∪ d) = c ∪ d
    rw [Finset.smul_finset_union, show g • c = c from hg.1, show g • d = d from hg.2]
  let hom := (permutation G (c ∪ d)).comp (Subgroup.inclusion toUnion)
  have _ : Infinite H := inf_
  have large : Infinite hom.ker := by
    by_contra! small
    have fin : Finite H := (Subgroup.finite_iff_finite_and_finiteIndex hom.ker).mpr ⟨small,inferInstance⟩
    exact not_finite H
  let embed (g : hom.ker) : pointwise G (c ∪ d) := ⟨g.val.val,(mem_fixingSubgroup_iff G).mpr (by
    intro x hx
    have eq : hom g.val = 1 := g.property
    exact congrArg (fun y : (c ∪ d : Finset X) => y.val)
      (congrArg (fun p : Equiv.Perm (c ∪ d : Finset X) => p ⟨x,hx⟩) eq))⟩
  exact Infinite.of_injective embed (fun a b e => Subtype.ext (Subtype.ext (congrArg (fun y : pointwise G (c ∪ d) => y.val) e)))

theorem distinct_deepest {h : Nat} (height : ∀ c : Finset X, Infinite (pointwise G c) → c.card ≤ h)
    {c d : Finset X} (hc : c.card = h) (hd : d.card = h)
    (overlap : Infinite (setwise G c ⊓ setwise G d : Subgroup G)) : c = d := by
  have union := height (c ∪ d) (infinite_union G c d overlap)
  have eq1 : c = c ∪ d := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hc ▸ union)
  have eq2 : d = c ∪ d := Finset.eq_of_subset_of_card_le Finset.subset_union_right (hd ▸ union)
  exact eq1.trans eq2.symm

/-- Distinct translates of deepest configurations have almost
disjoint stabilizers. For equal configurations the translating element
lies in their setwise stabilizer, the peripheral itself. -/
theorem deepest_malnormal {h : Nat} (height : ∀ c : Finset X, Infinite (pointwise G c) → c.card ≤ h)
    {c d : Finset X} (hc : c.card = h) (hd : d.card = h) (g : G)
    (overlap : Infinite (setwise G c ⊓ (setwise G d).map (MulAut.conj g).toMonoidHom : Subgroup G)) :
    g • d = c := by
  unfold setwise at overlap
  rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj] at overlap
  have card : (g • d).card = d.card := Finset.card_image_of_injective _ (MulAction.injective g)
  exact (distinct_deepest G height hc (card.trans hd) overlap).symm

#print axioms deepest_malnormal
end WellNestedWordProblem.CubicalGeometry.Depth
