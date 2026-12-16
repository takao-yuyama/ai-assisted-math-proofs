import WellNestedWordProblem.RelativeSurfaceMaps.DegreeComposition
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Seam
variable {K H J:Type} [Group K] [Group H]
def Hom.signedLabels (r:J→K) (a:J→H) (f:K→*H) (inj:Function.Injective f)
    (s:J→Bool) (turn:J→H) (reads:∀j,f (r j)=turn j*signed (s j) (a j)*(turn j)⁻¹):Hom a r where
  hom:=f
  faithful:=inj
  port:=id
  degree _:=1
  positive _:=by decide
  sign:=s
  turn:=turn
  reads j:=by rw [pow_one]; exact reads j
  essential:=by
    intro i j x same mem
    change i=j at same;subst i
    refine ⟨rfl,?_⟩
    obtain ⟨k,hk⟩:=mem
    change a j^k=(turn j)⁻¹*f x*turn j at hk
    let z:=if s j then k else -k
    have ps:(signed (s j) (a j))^z=(a j)^k:=by cases e:s j <;>simp [signed,z,e]
    refine ⟨z,inj ?_⟩
    rw [map_zpow,reads]
    change ((MulAut.conj (turn j)) (signed (s j) (a j)))^z=f x
    rw [←map_zpow,ps,hk,MulAut.conj_apply];group

theorem id_degree [Fintype J] (j:J):total id (fun _:J=>1) j=1:=by
  classical
  rw [sum_over]
  let _ : Unique (Ends (id:J→J) j):={default:=⟨j,rfl⟩,uniq:=fun x=>Subtype.ext x.property}
  simp
#print axioms Hom.signedLabels
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
