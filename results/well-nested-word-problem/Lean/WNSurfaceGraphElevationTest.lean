import WNSurfaceGraphCoveredStars
namespace WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.BassSerre MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {F K H U V J B:Type} [Group F] [Group K] [Group H] {t:Rooted U}
variable (ι:K→*F) (f:F→*H) (a:Action H U t) (ρ:F→*Equiv.Perm V) (o:V)
variable (p:B→J) (rim:J→F) (g:B→F) (site:J→U) (at_:B→V) (size:B→ℕ) (up:B→K)

theorem elevation_test (faithful:Function.Injective ι) (loop:∀k,ρ (ι k) o=o)
    (rootPath:∀j,ρ (g j) (at_ j)=o)
    (value:∀j,ι (up j)=g j*(rim (p j))^(size j)*(g j)⁻¹)
    (ground:∀i j x,a.act (f x) (site i)=site j → i=j ∧ x∈Subgroup.zpowers (rim j))
    (orbits:∀i j (n:ℤ),p i=p j → ρ ((rim (p j))^n) (at_ i)=at_ j → i=j ∧ (size j:ℤ)∣n)
    (i j:B) (k:K)
    (hit:a.act (f (ι k)) (a.act (f (g i)) (site (p i)))=a.act (f (g j)) (site (p j))) :
    i=j ∧ k∈Subgroup.zpowers (up j) := by
  have pulled:a.act (f ((g j)⁻¹*ι k*g i)) (site (p i))=site (p j) := by
    simpa only [map_mul,map_inv,←act_mul,mul_assoc,inv_mul_cancel,act_one] using congrArg (a.act (f (g j))⁻¹) hit
  obtain ⟨same,n,eq⟩:=ground _ _ _ pulled
  change (rim (p j))^n=(g j)⁻¹*ι k*g i at eq
  have move:ρ ((rim (p j))^n) (at_ i)=at_ j := by
    rw [eq,map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,rootPath,loop]
    exact (ρ (g j)).symm_apply_eq.mpr (rootPath j).symm
  obtain ⟨rfl,b,hb⟩:=orbits i j n same move
  refine ⟨rfl,b,faithful ?_⟩
  change ι ((up i)^b)=ι k
  rw [map_zpow,value]
  change ((MulAut.conj (g i)) ((rim (p i))^(size i)))^b=_
  rw [←map_zpow,←zpow_natCast,←zpow_mul,←hb,eq,MulAut.conj_apply]
  group

#print axioms elevation_test
end WellNestedWordProblem.SurfaceGraph.Schreier
