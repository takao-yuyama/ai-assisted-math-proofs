import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWordMetric
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinResidual
import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualRetractSeparation
import CenterGeodesic

/-! One finite quotient of the Artin group distinguishes all
nearby different parallel walls, in every label and uniformly
over all their translates. A wall is specified by the left
coset of the link at the initial vertex of a positive edge. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section
variable {L:Type} [Fintype L] (E:L→L→Prop)

theorem link_separates (a:L):Separates (linkGroup E a):=by
  have rf:Group.ResiduallyFinite (Artin E):=(Artin.good_artin L E).1
  let H:=linkGroup E a
  let r:Artin E→*Artin E:=Artin.filter (link E a)
  intro x miss
  have ne:x≠r x:=fun eq=>miss (eq ▸ Artin.filter_mem (link E a) x)
  obtain ⟨N,bad⟩:=Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite x (r x) ne
  let π:=QuotientGroup.mk' N.toSubgroup
  let f:=π.prod (π.comp r)
  let A:Subgroup (Artin E):=(Artin.diagonal (Artin E⧸N.toSubgroup)).comap f
  exact ⟨A,inferInstanceAs ((Artin.diagonal (Artin E⧸N.toSubgroup)).comap f).FiniteIndex,
     fun g hg=>congrArg π (Artin.filter_fixes (link E a) g hg).symm,bad⟩

theorem finite_ball (R:Nat):{g:Artin E|size E g≤R}.Finite:=by
  classical
  let words:=MullerSchupp.CenterGeometry.ballWords (Finset.univ.toList:List (L×Bool)) R
  let S:Finset (Artin E):=(words.map (eval E)).toFinset
  apply S.finite_toSet.subset
  intro g h
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨spelling E g,MullerSchupp.CenterGeometry.ball_contains _ (by simp) _ h,spelled E g⟩)

theorem finite_spread (R:Nat):∃N:FiniteIndexNormalSubgroup (Artin E),
    let π:=QuotientGroup.mk' N.toSubgroup
    ∀(a:L) (x y:Artin E),(wordMetric E).d x y≤R→
    (QuotientGroup.mk (π x):(Artin E⧸N.toSubgroup)⧸(linkGroup E a).map π)=QuotientGroup.mk (π y)→
    (QuotientGroup.mk x:Index E a)=QuotientGroup.mk y:=by
  classical
  let ball:Finset (Artin E):=(finite_ball E R).toFinset
  let outside (a:L):=ball.filter (fun g=>g∉linkGroup E a)
  choose K idx inc miss using fun a:L=>separates_finite (linkGroup E a) (link_separates E a) (outside a)
    (fun g h=>(Finset.mem_filter.mp h).2)
  let F:=⨅a,K a
  let _ : F.FiniteIndex:=Subgroup.finiteIndex_iInf idx
  let N:=FiniteIndexNormalSubgroup.ofSubgroup F.normalCore
  let π:=QuotientGroup.mk' N.toSubgroup
  refine ⟨N,?_⟩
  dsimp only
  intro a x y le eq
  apply QuotientGroup.eq.mpr
  by_contra no
  have tup:x⁻¹*y∈outside a:=Finset.mem_filter.mpr ⟨(finite_ball E R).mem_toFinset.mpr le,no⟩
  obtain ⟨l,hl,e⟩:=QuotientGroup.eq.mp eq
  have e':π l=π (x⁻¹*y):=by simpa only [map_mul,map_inv] using e
  have k:((x⁻¹*y)*l⁻¹)∈N.toSubgroup:=(QuotientGroup.eq_one_iff _).mp (by change π (_*l⁻¹)=1;rw [map_mul,map_inv,←e',mul_inv_cancel])
  have good:=Subgroup.mem_iInf.mp (F.normalCore_le k) a
  have both:((x⁻¹*y)*l⁻¹)*l∈K a:=(K a).mul_mem good (inc a hl)
  exact miss a _ tup (by simpa using both)

#print axioms finite_spread
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
