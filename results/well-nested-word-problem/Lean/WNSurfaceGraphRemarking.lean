import WNSurfaceGraphCoveredStars
import WNSurfaceGraphNielsen
namespace WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.BassSerre MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance
variable {F K G U J B:Type} [Group F] [Group K] [Group G] {t:Rooted U}
variable (ι:K→*F) (f:F→*G) (a:Action G U t) (where_:J→U) (rim:J→F)
variable (old:B→J) (r:B→F) (up:B→K) (sgn:B→Bool)

/-- Re-marking a surface factor may independently rotate or reverse
its boundary words. The exact coset-separation test survives both
changes and the inclusion of the factor in the old group. -/
theorem remark_stars (injective:Function.Injective ι) (distinct:Function.Injective old)
    (mark:∀j,ι (up j)=r j*signed (sgn j) (rim (old j))*(r j)⁻¹)
    (ground:∀i j x,a.act (f x) (where_ i)=where_ j → i=j ∧ x∈Subgroup.zpowers (rim j))
    (i j:B) (x:K)
    (hit:a.act (f (ι x)) (a.act (f (r i)) (where_ (old i)))=a.act (f (r j)) (where_ (old j))) :
    i=j ∧ x∈Subgroup.zpowers (up j) := by
  have pull:a.act (f ((r j)⁻¹*ι x*r i)) (where_ (old i))=where_ (old j) := by
    simpa only [map_mul,map_inv,←act_mul,mul_assoc,inv_mul_cancel,act_one] using congrArg (a.act (f (r j))⁻¹) hit
  obtain ⟨same,n,hn⟩:=ground _ _ _ pull
  obtain rfl:i=j:=distinct same
  change (rim (old i))^n=(r i)⁻¹*ι x*r i at hn
  have eq:((MulAut.conj (r i)) (rim (old i)))^n=ι x := by rw [←map_zpow,hn,MulAut.conj_apply]; group
  refine ⟨rfl,?_⟩
  cases flag:sgn i with
  | true=>exact ⟨n,injective (by rw [map_zpow,mark,flag]; exact eq)⟩
  | false=>
    refine ⟨-n,injective ?_⟩
    rw [map_zpow,mark,flag]
    change ((MulAut.conj (r i)) (rim (old i))⁻¹)^(-n)=_
    simpa only [map_inv,inv_zpow,zpow_neg,inv_inv] using eq

#print axioms remark_stars
end WellNestedWordProblem.SurfaceGraph.Schreier
