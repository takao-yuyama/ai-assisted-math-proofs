import WNPlaneCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

/-! Every infinite-order element of a virtually cyclic group generates
a subgroup of finite index. -/
namespace WNPlane
variable {G : Type} [Group G]

theorem finite_index_of_infinite_axis [Group.IsVirtuallyCyclic G] (a : G) (inf : ¬IsOfFinOrder a) :
    (Subgroup.zpowers a).FiniteIndex := by
  obtain ⟨C,hc,fi,norm⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal (G:=G)
  have _ : IsCyclic C := hc
  have _ : C.Normal := norm
  have _ : C.FiniteIndex := fi
  obtain ⟨z,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
  have all : Subgroup.zpowers z.val=C := by
    have e := congrArg (Subgroup.map C.subtype) gen
    change Subgroup.zpowers (C.subtype z)=C
    simpa only [MonoidHom.map_zpowers,Subgroup.map_top,Subgroup.range_subtype] using e
  have mem : a^C.index∈Subgroup.zpowers z.val := by rw [all]; exact C.pow_index_mem a
  obtain ⟨i,eq⟩ := mem
  have nz : i≠0 := by
    rintro rfl
    simp only [zpow_zero] at eq
    exact inf ((isOfFinOrder_iff_pow_eq_one).mpr ⟨C.index,Nat.pos_of_ne_zero fi.index_ne_zero,eq.symm⟩)
  let B := Subgroup.zpowers (z.val^i)
  have sub : B≤C := Subgroup.zpowers_le.mpr (C.zpow_mem z.property _)
  have pos : B.relIndex C ≠0 := by
    rw [←all,Subgroup.relIndex_zpowers_zpow]
    change i.natAbs.gcd _ ≠ 0
    exact Nat.gcd_ne_zero_left (Int.natAbs_ne_zero.mpr nz)
  have _ : B.FiniteIndex := ⟨by rw [←Subgroup.relIndex_mul_index sub]; exact Nat.mul_ne_zero pos fi.index_ne_zero⟩
  exact Subgroup.finiteIndex_of_le (show B≤Subgroup.zpowers a from Subgroup.zpowers_le.mpr (by rw [show z.val^i=a^C.index from eq]; exact Subgroup.npow_mem_zpowers _ _))

#print axioms finite_index_of_infinite_axis
end WNPlane
