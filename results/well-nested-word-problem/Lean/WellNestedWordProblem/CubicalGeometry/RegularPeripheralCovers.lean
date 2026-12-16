import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteExtension
import WellNestedWordProblem.CubicalGeometry.FillingHyperbolicFillings

/-! Regular covers extending deep peripheral covers. This is the
group-theoretic input to the regularization of the boundary in
Agol's gluing construction. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing
open WellNestedWordProblem.CubicalGeometry.Depth
variable {A G I:Type} [Group A] [Group G] [Fintype I]

theorem finite_image_restrictions (H:I→Subgroup G) (π:G→*A) (covers:FiniteTorsionCovers A)
    (finite_:∀i,Finite ((H i).map π)):
    ∃K:FiniteIndexNormalSubgroup G,∀i,K.toSubgroup.comap (H i).subtype=π.ker.comap (H i).subtype:=by
  classical
  letI (i:I):Fintype ((H i).map π):=@Fintype.ofFinite _ (finite_ i)
  let U (i:I):Finset A:=Finset.univ.image ((↑):((H i).map π)→A)
  let S:=Finset.univ.biUnion U
  obtain ⟨N,miss,_⟩:=covers (S.erase 1) (Finset.notMem_erase _ _)
  refine ⟨N.comap π,?_⟩
  intro i
  ext h
  change π h.val∈N.toSubgroup ↔ π h.val=1
  refine ⟨?_,fun eq=>eq ▸ N.toSubgroup.one_mem⟩
  intro member
  by_contra ne
  have mem:π h.val∈U i:=Finset.mem_image.mpr ⟨⟨π h.val,h.val,h.property,rfl⟩,Finset.mem_univ _,rfl⟩
  exact miss _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem⟩⟩) member

end WellNestedWordProblem.CubicalGeometry.Gluing

namespace WellNestedWordProblem.CubicalGeometry.Gluing
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.CubicalGeometry.Depth.FillingWords WellNestedWordProblem.MalnormalSpecialQuotients.Cover
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] [Fintype I] {ev:T→G}

theorem deep_regular_covers (m:Marking ev) (C Q:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:I→Subgroup G) (qc:∀i,IsQuasiconvex m (H i) Q)
    (am:∀i j (r:G),Infinite (H i⊓(H j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈H i)
    (local_:∀i,FiniteTorsionCovers (H i)) (filling:FillingCovers H):
    ∃U:(i:I)→FiniteIndexNormalSubgroup (H i),∀N:(i:I)→Subgroup (H i),
      (∀i,(N i).Normal) → (∀i,(N i).FiniteIndex) → (∀i,N i≤(U i).toSubgroup) →
      ∃K:FiniteIndexNormalSubgroup G,∀i,K.toSubgroup.comap (H i).subtype=N i:=by
  classical
  obtain ⟨T,good⟩:=filling
  obtain ⟨d,long⟩:=long_injective C Q hyp qc am
  choose E no1 excluded using fun i=>finite_exclusions m (H i) (d*(6+0))
  choose V avoids _ using fun i=>local_ i (E i) (no1 i)
  refine ⟨fun i=>T i⊓V i,?_⟩
  intro N normal finiteN small
  have depth:Deep m N (d*(6+0)):=by
    intro i h nz
    by_contra! short
    have ne:h.val≠1:=fun e=>nz (Subtype.ext e)
    exact avoids i _ (excluded i h.val ne short) (small i h.property).2
  obtain ⟨exact_,_⟩:=long 0 normal depth
  have rr:relations H N=raw H N:=rfl
  rw [rr] at exact_
  let R:=Subgroup.normalClosure (raw H N)
  let π:=QuotientGroup.mk' R
  have ck (i:I):π.ker.comap (H i).subtype=N i:=by
    ext h
    rw [QuotientGroup.ker_mk']
    exact exact_ i h
  have img (i:I):Finite ((H i).map π):=by
    let φ:=π.subgroupMap (H i)
    have same:φ.ker=N i:=by
      rw [←ck]
      ext x
      exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
    let _ : φ.ker.FiniteIndex:=same ▸ finiteN i
    exact (QuotientGroup.quotientKerEquivOfSurjective φ (π.subgroupMap_surjective _)).finite_iff.mp inferInstance
  obtain ⟨K,restr⟩:=finite_image_restrictions H π (good N normal finiteN (fun i x hx=>(small i hx).1)) img
  exact ⟨K,fun i=>(restr i).trans (ck i)⟩

#print axioms deep_regular_covers
end WellNestedWordProblem.CubicalGeometry.Gluing
