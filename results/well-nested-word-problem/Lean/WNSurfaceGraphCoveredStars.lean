import WNSurfaceGraphSheetOrbits
import WNBassCoordinates
namespace WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.BassSerre MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {F Q G U J:Type} [Group F] [Group Q] [Group G] {t:Rooted U}
variable (π:F→*Q) (f:F→*G) (a:Action G U t) (rim:J→F) (loc:J→U)
abbrev Germ := (j:J) × Components (π (rim j))
variable (rep:∀q:Germ π rim,F) (coset:∀q,π (rep q)=q.2.out)
noncomputable def neighbor (q:Germ π rim) := a.act (f (rep q)) (loc q.1)
noncomputable def elevation (q:Germ π rim) := rep q*(rim q.1)^orderOf (π (rim q.1))*(rep q)⁻¹

include coset in
theorem recovered {j:J} (q s:Components (π (rim j))) (k:π.ker)
    (h:(rep ⟨j,s⟩)⁻¹*k.val*rep ⟨j,q⟩∈Subgroup.zpowers (rim j)) : s=q := by
  obtain ⟨n,h⟩:=h
  have hk:π k.val=1:=k.property
  have deck:(π (rim j))^n=s.out⁻¹*q.out := by
    have eq:=congrArg π h
    simpa only [map_zpow,map_mul,map_inv,coset,hk,mul_one] using eq
  have member:s.out⁻¹*q.out∈Subgroup.zpowers (π (rim j)):=⟨n,deck⟩
  exact (Quotient.out_eq' s).symm.trans ((Quotient.sound' (QuotientGroup.leftRel_apply.mpr member)).trans (Quotient.out_eq' q))

theorem period_stabilizer (q:Germ π rim) (k:π.ker)
    (h:(rep q)⁻¹*k.val*rep q∈Subgroup.zpowers (rim q.1)) :
    k.val∈Subgroup.zpowers (elevation π rim rep q) := by
  obtain ⟨n,hn⟩:=h
  change (rim q.1)^n=(rep q)⁻¹*k.val*rep q at hn
  have hk:π k.val=1:=k.property
  have deck:(π (rim q.1))^n=1 := by
    simpa only [map_zpow,map_mul,map_inv,hk,mul_one,inv_mul_cancel] using congrArg π hn
  obtain ⟨b,hb⟩:=orderOf_dvd_iff_zpow_eq_one.mpr deck
  refine ⟨b,?_⟩
  change ((MulAut.conj (rep q)) ((rim q.1)^orderOf (π (rim q.1))))^b=_
  rw [←map_zpow,←zpow_natCast,←zpow_mul,←hb,hn,MulAut.conj_apply]
  group

include coset in
/-- A no-fold peripheral star remains a no-fold star on every regular
finite cover. Its stabilizers are exactly the actual lifted rims. -/
theorem covered_stars (base:∀j k x,a.act (f x) (loc j)=loc k → j=k ∧ x∈Subgroup.zpowers (rim k))
    (q s:Germ π rim) (k:π.ker)
    (hit:a.act (f k.val) (neighbor π f a rim loc rep q)=neighbor π f a rim loc rep s) :
    q=s ∧ k.val∈Subgroup.zpowers (elevation π rim rep s) := by
  have move:a.act (f ((rep s)⁻¹*k.val*rep q)) (loc q.1)=loc s.1 := by
    simpa only [neighbor,map_mul,map_inv,←act_mul,mul_assoc,inv_mul_cancel,act_one] using congrArg (a.act (f (rep s))⁻¹) hit
  obtain ⟨same,mem⟩:=base _ _ _ move
  obtain ⟨i,q⟩:=q; obtain ⟨j,s⟩:=s
  obtain rfl:i=j:=same
  obtain rfl:s=q:=recovered π rim rep coset q s k mem
  exact ⟨rfl,period_stabilizer π rim rep _ k mem⟩

#print axioms covered_stars
end WellNestedWordProblem.SurfaceGraph.Schreier
