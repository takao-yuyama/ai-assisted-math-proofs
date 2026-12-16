import WellNestedWordProblem.RelativeSurfaceMaps.CoverRank
import WNSurfaceGraphSpineWalks
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon
variable {V E:Type} [Fintype V] [Fintype E] (src dst:E→V)
abbrev Germ (v:V):={d:E×Bool // initialEnd src dst d=v}
noncomputable def degree (v:V):=Nat.card (Germ src dst v)

theorem weighted (weight:V→ℕ):
    ∑v,degree src dst v*weight v=∑e,(weight (src e)+weight (dst e)):=by
  classical
  let initial:=initialEnd src dst
  let re:((v:V)×Germ src dst v)≃E×Bool:=Equiv.sigmaFiberEquiv initial
  calc
    ∑v,degree src dst v*weight v=∑p:((v:V)×Germ src dst v),weight p.1:=by
      rw [Fintype.sum_sigma];simp [degree]
    _=∑d:E×Bool,weight (initial d):=by
      apply Fintype.sum_equiv re
      intro p
      exact congrArg weight p.2.property.symm
    _=∑e,(weight (src e)+weight (dst e)):=by
      rw [Fintype.sum_prod_type];simp [initial,initialEnd]

variable {src dst} (T:Choice src dst)
theorem branches_bound (leafless:∀v,2≤degree src dst v):
    Nat.card {v:V // 3≤degree src dst v}+2≤2*Nat.card (NonTree T):=by
  classical
  let inc (v:V):ℕ:=if 3≤degree src dst v then 1 else 0
  have local_ (v:V):2+inc v≤degree src dst v:=by
    have base:=leafless v
    dsimp [inc];split <;>omega
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun v _=>local_ v)
  have handshake:=weighted src dst (fun _=>1)
  simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at handshake
  have mass:(∑v,inc v)=Nat.card {v:V // 3≤degree src dst v}:=by
    simp [inc,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [Finset.sum_add_distrib,mass] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  have eu:=euler T
  change Nat.card (NonTree T)+Fintype.card V=Fintype.card E+1 at eu
  simp only [Nat.cast_id] at total handshake
  omega

#print axioms branches_bound
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
