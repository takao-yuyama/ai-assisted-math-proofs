import WellNestedWordProblem.RelativeSurfaceMaps.SignedPeripheralMaps
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Seam
variable {G B Q J:Type} [Group G] [Group B] [Group Q]

def Hom.evenSheets (π:G→*Q) (a:J→G) (even:∀i,π (a i)=1) (rim:J×Q→B)
    (f:B→*π.ker) (inj:Function.Injective f) (s:J×Q→Bool) (t:J×Q→G) (images:∀x,π (t x)=x.2⁻¹)
    (reads:∀x,(f (rim x)).val=t x*signed (s x) (a x.1)*(t x)⁻¹):Hom a rim:=by
  let g:=π.ker.subtype.comp f
  let F:=Hom.signedLabels rim (a∘Prod.fst) g (Subtype.val_injective.comp inj) s t reads
  exact {
    hom:=g,faithful:=F.faithful,port:=Prod.fst,degree:=fun _=>1,positive:=fun _=>by decide,
    sign:=s,turn:=t,reads:=fun x=>by rw [pow_one];exact reads x,
    essential:=by
      intro i j x label mem
      obtain ⟨n,hn⟩:=mem
      change a j.1^n=(t j)⁻¹*g x*t i at hn
      have πg:π (g x)=1:=(f x).property
      have eq:=congrArg π hn
      simp only [map_zpow,map_mul,map_inv,even,one_zpow,πg,images,inv_inv,mul_one] at eq
      have sides:j.2=i.2:=mul_inv_eq_one.mp eq.symm
      obtain rfl:i=j:=Prod.ext label sides.symm
      exact F.essential i i x rfl ⟨n,hn⟩}

theorem sheet_mass [Fintype J] [Fintype Q] (j:J):total (Prod.fst:J×Q→J) (fun _=>1) j=Fintype.card Q:=by
  classical
  let e:Ends (Prod.fst:J×Q→J) j≃Q:=
    ⟨fun x=>x.val.2,fun q=>⟨(j,q),rfl⟩,by rintro ⟨⟨i,q⟩,rfl⟩;rfl,fun _=>rfl⟩
  rw [sum_over];simp [Fintype.card_congr e]
#print axioms Hom.evenSheets
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
