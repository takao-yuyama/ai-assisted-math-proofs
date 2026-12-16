import WNSurfaceGraphCrosscapDouble
import WNSurfaceGraphCoveredStars
namespace WellNestedWordProblem.SurfaceGraph.Crosscap
open WellNestedWordProblem.BassSerre MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
attribute [local instance] WNPlane.projectInstance
variable {H U:Type} [Group H] {t:Rooted U} (r b:ℕ) (f:FreeGroup (Name (r+1) b)→*H) (a:Action H U t) (site:Faces b→U)

/-- The canonical orientation double comes with its actual peripheral
coset test, including the two opposite lifts of every base boundary. -/
theorem oriented_stars (ground:∀i j x,a.act (f x) (site i)=site j → i=j ∧ x∈Subgroup.zpowers (value FreeGroup.of (rims (r+1) b j))) :
    ∃(B:Type) (_:Finite B) (β:FreeGroup B≃*K r b) (W:Ends b→Word B) (s:Ends b→FreeGroup (Name (r+1) b)),
      Function.Bijective (letterAt W) ∧
      (∀j,(β (value FreeGroup.of (W j))).val=s j*signed (j.2==.front) (value FreeGroup.of (rims (r+1) b j.1))*(s j)⁻¹) ∧
      ∀i j x,a.act (f (β x).val) (a.act (f (s i)) (site i.1))=a.act (f (s j)) (site j.1) →
        i=j ∧ x∈Subgroup.zpowers (value FreeGroup.of (W j)) := by
  obtain ⟨B,_,β,W,once,lifts⟩:=orientation_double r b
  choose s coset read using lifts
  refine ⟨B,inferInstance,β,W,s,once,read,?_⟩
  intro i j x eq
  have pull:a.act (f ((s j)⁻¹*(β x).val*s i)) (site i.1)=site j.1 := by
    simpa only [map_mul,map_inv,←act_mul,mul_assoc,inv_mul_cancel,act_one] using congrArg (a.act (f (s j))⁻¹) eq
  obtain ⟨same,n,hn⟩:=ground _ _ _ pull
  let π:=orientation (r+1) b
  have kernel:π (β x).val=1:=(β x).property
  change (value FreeGroup.of (rims (r+1) b j.1))^n=(s j)⁻¹*(β x).val*s i at hn
  have phase:1=(j.2⁻¹)⁻¹*i.2⁻¹ := by
    have match_:=congrArg π hn
    simpa only [map_zpow,map_mul,map_inv,kernel,mul_one,π,even,coset,one_zpow] using match_
  have sides:i.2=j.2:=inv_injective (by exact inv_mul_eq_one.mp phase.symm |>.symm)
  obtain rfl:i=j:=Prod.ext same sides
  have power:((MulAut.conj (s i)) (value FreeGroup.of (rims (r+1) b i.1)))^n=(β x).val := by
    rw [←map_zpow,hn,MulAut.conj_apply]; group
  let val:FreeGroup B→*FreeGroup (Name (r+1) b):=(K r b).subtype.comp β.toMonoidHom
  have inj:Function.Injective val:=Subtype.val_injective.comp β.injective
  refine ⟨rfl,?_⟩
  cases h:i.2==.front with
  | true=>
    refine ⟨n,inj ?_⟩
    change val ((value FreeGroup.of (W i))^n)=_
    rw [map_zpow]; change ((β (value FreeGroup.of (W i))).val)^n=_
    rw [read,h]; exact power
  | false=>
    refine ⟨-n,inj ?_⟩
    change val ((value FreeGroup.of (W i))^(-n))=_
    rw [map_zpow]; change ((β (value FreeGroup.of (W i))).val)^(-n)=_
    rw [read,h]; change ((MulAut.conj (s i)) (value FreeGroup.of (rims (r+1) b i.1))⁻¹)^(-n)=_
    simpa only [map_inv,inv_zpow,zpow_neg,inv_inv,val,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,Subgroup.subtype_apply] using power

#print axioms oriented_stars
end WellNestedWordProblem.SurfaceGraph.Crosscap
