import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualRetractSeparation
import WNGeometryDoubleCosets
import WellNestedWordProblem.CubicalGeometry.FiniteTorsionCovers

/-! In a hyperbolic group, a separable quasiconvex subgroup becomes
almost malnormal in a finite cover containing it. A common
torsion-free normal finite-index cover makes a finite collection of
such subgroups simultaneously malnormal upon restriction. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] {ev:T→G}

theorem separable_to_almost (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m H Q) (sep:Separates H) :
    ∃K:Subgroup G,K.FiniteIndex ∧ H≤K ∧
      ∀r∈K,r∉H → Finite (H⊓H.map (MulAut.conj r).toMonoidHom:Subgroup G) := by
  classical
  let pool:=(MullerSchupp.Treewidth.finiteBall m 1 (2*(max Q Q+4*C))).toFinset
  let bad:=pool.filter (fun x=>x∉H)
  obtain ⟨K,idx,inc,miss⟩:=separates_finite H sep bad (fun _ h=>(Finset.mem_filter.mp h).2)
  refine ⟨K,idx,inc,?_⟩
  intro r kr diff
  by_contra! live
  let A:=H⊓H.map (MulAut.conj r).toMonoidHom
  let _ : Infinite A:=live
  have many : {x:G|x∈H ∧ r⁻¹*x*r∈H}.Infinite := by
    apply (Set.infinite_coe_iff.mp (inferInstance:Infinite A)).mono
    intro x hx
    obtain ⟨h,hh,eq⟩:=hx.2
    exact ⟨hx.1,by rw [←eq]; simpa [MulAut.conj_apply,mul_assoc] using hh⟩
  obtain ⟨t,ht,u,hu,v,hv,eq⟩:=Transverse.double_coset_pool m C hyp H H Q Q qc qc r many
  have outside:t∉H:=fun h=>diff (eq ▸ H.mul_mem (H.mul_mem hu h) hv)
  have inside:t∈K:=by
    have e:u⁻¹*r*v⁻¹=t:=by rw [eq]; group
    exact e ▸ K.mul_mem (K.mul_mem (K.inv_mem (inc hu)) kr) (K.inv_mem (inc hv))
  exact miss t (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht,outside⟩) inside

def Malnormal {A:Type} [Group A] (H:Subgroup A) : Prop :=
  ∀r:A,r∉H → H⊓H.map (MulAut.conj r).toMonoidHom=⊥

theorem simultaneous_malnormal [Fintype I] (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:I→Subgroup G) (qc:∀i,∃Q,IsQuasiconvex m (H i) Q) (sep:∀i,Separates (H i))
    (B:FiniteIndexNormalSubgroup G) (tf:∀x∈B,IsOfFinOrder x→x=1) :
    ∃M:FiniteIndexNormalSubgroup G,M.toSubgroup≤B.toSubgroup ∧ ∀i,Malnormal ((H i).subgroupOf M.toSubgroup) := by
  classical
  choose q cv using qc
  choose K ki sub good using fun i=>separable_to_almost m C hyp (H i) (q i) (cv i) (sep i)
  let Kall:=⨅i,K i
  let _ : Kall.FiniteIndex:=Subgroup.finiteIndex_iInf ki
  let M:=B⊓FiniteIndexNormalSubgroup.ofSubgroup Kall.normalCore
  refine ⟨M,fun _ h=>h.1,?_⟩
  intro i r outside
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have kr:r.val∈K i := Subgroup.mem_iInf.mp (Kall.normalCore_le r.property.2) i
  have _:=good i r.val kr outside
  let A:=H i⊓(H i).map (MulAut.conj r.val).toMonoidHom
  obtain ⟨v,hv,eq⟩:=hx.2
  have mem:x.val∈A:=⟨hx.1,⟨v.val,hv,congrArg Subtype.val eq⟩⟩
  obtain ⟨n,pos,pow⟩:=(isOfFinOrder_of_finite (⟨x.val,mem⟩:A)).exists_pow_eq_one
  exact Subtype.ext (tf x.val x.property.1 (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg Subtype.val pow⟩))

#print axioms simultaneous_malnormal
end WellNestedWordProblem.MalnormalSpecialQuotients

