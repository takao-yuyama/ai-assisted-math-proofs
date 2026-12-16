import WellNestedWordProblem.RelativeSurfaceMaps.PowerPullback
import WellNestedWordProblem.RelativeSurfaceMaps.DegreeComposition
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph.Seam
variable {G H I J K:Type} [Group G] [Group H] {a:I→H} {r:K→G}
variable (F:Hom a r) (p:J→I) (d:J→ℕ)

def phaseFiber (j:J):Ends (Sigma.fst:Phase F p d→J) j≃Ends F.port (p j)×Fin (d j) where
  toFun | ⟨⟨j',pair⟩,e⟩=>e ▸ pair
  invFun q:=⟨⟨j,q⟩,rfl⟩
  left_inv:=by rintro ⟨⟨j,q⟩,rfl⟩;rfl
  right_inv _:=rfl

attribute [local instance] Classical.propDecidable

theorem phase_mass [Fintype J] [Fintype K] (live:∀i,Function.Injective (fun z:ℤ=>(a i)^z))
    (factor:∀j k,F.port k=p j→d j∣F.degree k) (j:J):
    total (F.phaseMap p d live factor).port (F.phaseMap p d live factor).degree j=total F.port F.degree (p j):=by
  classical
  rw [sum_over,sum_over]
  calc _=∑z:Ends F.port (p j)×Fin (d j),F.degree z.1.val/d j:=by
           apply Fintype.sum_equiv (phaseFiber F p d j)
           rintro ⟨⟨v,j'⟩,rfl⟩;rfl
       _ = _:=by
           rw [Fintype.sum_prod_type];apply Finset.sum_congr rfl;intro k _
           simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
           exact Nat.mul_div_cancel' (factor j k.val k.property)

theorem covered_mass [Fintype K] {Q:Type} [Group Q] [Fintype Q] (π:G→*Q) (onto:Function.Surjective π) (i:I):
    total (F.comp (Cover.map π onto r)).port (F.comp (Cover.map π onto r)).degree i=Fintype.card Q*total F.port F.degree i:=by
  classical
  let U:=Cover.map π onto r
  change total (F.port∘U.port) (fun x=>F.degree (U.port x)*U.degree x) i=_
  rw [total_comp]
  have eq:(fun k=>F.degree k*total U.port U.degree k)=(fun k=>Fintype.card Q*F.degree k):=funext (fun k=>by rw [Cover.sheets,mul_comm])
  rw [eq,sum_over,sum_over,Finset.mul_sum]

#print axioms phase_mass
#print axioms covered_mass
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
