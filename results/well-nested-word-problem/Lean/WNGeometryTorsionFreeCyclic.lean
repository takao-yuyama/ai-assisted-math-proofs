import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.Group

/-! A torsion-free virtually cyclic group is cyclic. A finite-index
normal cyclic subgroup is central: conjugation fixing a nontrivial
power of its generator fixes the generator. Transfer to that cyclic
subgroup then has trivial kernel. -/
namespace WellNestedWordProblem.Geometry.CyclicStabilizers
open Subgroup
variable {G:Type} [Group G]

private theorem central_generator (tf:∀x:G,IsOfFinOrder x → x=1)
    (c:G) [N:(zpowers c).Normal] [F:(zpowers c).FiniteIndex] (x:G) :
    Commute x c := by
  by_cases hc:c=1
  · simp [hc]
  by_cases hx:x=1
  · simp [hx]
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr (fun tor=>hc (tf c tor))
  let K:=zpowers c
  obtain ⟨n,pn,_,member⟩ := K.exists_pow_mem_of_index_ne_zero F.index_ne_zero x
  obtain ⟨k,hk⟩:=mem_zpowers_iff.mp member
  have kn:k≠0 := by
    intro e; rw [e,zpow_zero] at hk
    exact hx (tf x (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pn,hk.symm⟩))
  let f:=MulAut.conj x
  have conj:f c∈K := N.conj_mem c (mem_zpowers c) x
  obtain ⟨s,hs⟩:=mem_zpowers_iff.mp conj
  have same:f (x^n)=x^n := by
    change x*x^n*x⁻¹=x^n
    rw [(Commute.self_pow x n).eq]; group
  have powers:c^(s*k)=c^k := by rw [zpow_mul,hs,←map_zpow,hk,same]
  have si:s=1 := by have eq:=inj powers; exact mul_right_cancel₀ kn (eq.trans (one_mul k).symm)
  rw [si,zpow_one] at hs
  change c=x*c*x⁻¹ at hs
  change x*c=c*x; calc x*c=(x*c*x⁻¹)*x := by group
                      _=c*x := by rw [←hs]

theorem torsionfree_cyclic [Group.IsVirtuallyCyclic G]
    (tf:∀x:G,IsOfFinOrder x → x=1) : IsCyclic G := by
  classical
  obtain ⟨H,cyc,finite,normal⟩:=Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal (G:=G)
  obtain ⟨c,rfl⟩:=H.isCyclic_iff_exists_zpowers_eq_top.mp cyc
  let K:=zpowers c
  let _ : CommGroup K := IsCyclic.commGroup
  have central (x y:G) (hy:y∈K) : Commute x y := by
    obtain ⟨k,rfl⟩:=mem_zpowers_iff.mp hy; exact (central_generator tf c x).zpow_right k
  let φ:=MonoidHom.transfer (MonoidHom.id K)
  apply isCyclic_of_injective φ
  apply (injective_iff_map_eq_one φ).mpr; intro x eq
  have simpl:=MonoidHom.transfer_eq_pow (MonoidHom.id K) x (fun k g mem=>by
    have cmt:=central g _ mem
    change g*(g⁻¹*x^k*g)=(g⁻¹*x^k*g)*g at cmt
    exact (mul_right_cancel (b:=g) (by simpa only [←mul_assoc,mul_inv_cancel,one_mul] using cmt.symm)))
  have power:x^K.index=1 := by
    have basic:=congrArg Subtype.val (eq.symm.trans simpl)
    exact basic.symm
  exact tf x (isOfFinOrder_iff_pow_eq_one.mpr ⟨K.index,Nat.pos_of_ne_zero finite.index_ne_zero,power⟩)

#print axioms torsionfree_cyclic
end WellNestedWordProblem.Geometry.CyclicStabilizers
