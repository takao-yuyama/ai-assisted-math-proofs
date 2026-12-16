import WellNestedWordProblem.RelativeSurfaceMaps.FamilySubstitution
import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticCoverRank
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph.Seam
variable {L I H:Type} [Fintype L] [Group H] {B J:L→Type} [∀l,Group (B l)] [∀l,Fintype (J l)]
variable {a:I→H} {r:∀l,J l→B l}

theorem QuadraticFamily.pool_defect (P:∀l,QuadraticFamily (r l)) (F:∀l,Hom a (r l))
    (n:ℕ) (pos:0<n) (degree:∀i,total (fun q:(l:L)×J l=>(F q.1).port q.2) (fun q=>(F q.1).degree q.2) i=n)
    (χ:L→ℤ) (ratio:∀l,(P l).defect=((P l).sheets:ℤ)*χ l):
    (pool P F n pos degree).defect=(∏l,((P l).sheets:ℤ))*(∑l,χ l):=by
  classical
  let s (l:L):=(P l).sheets
  change (∑q:Pooled P,((Nat.card ((P q.1).piece q.2.2).X:ℤ)-1))=_
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Fintype.sum_prod_type]
  change (∑_:Fin (copies s l),(P l).defect)=_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,ratio,nsmul_eq_mul,←mul_assoc]
  have multiplier:copies s l*s l=∏v,s v:=Nat.div_mul_cancel (Finset.dvd_prod_of_mem s (Finset.mem_univ l))
  have cast:((copies s l:ℕ):ℤ)*(s l:ℤ)=∏v,(s v:ℤ):=by exact_mod_cast multiplier
  exact congrArg (·*χ l) cast
#print axioms QuadraticFamily.pool_defect
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
