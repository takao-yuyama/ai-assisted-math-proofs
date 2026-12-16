import WNSurfaceGraphWreathRank
import WellNestedWordProblem.CubicalGeometry.FreeSeparation
namespace WellNestedWordProblem.SurfaceGraph.Count
variable {P V E B:Type} [Group P] [Finite V] [Finite E] [Finite B]

theorem large_quotient [Group.ResiduallyFinite P] (d:ℕ) (z:E→P) (never:∀e,¬IsOfFinOrder (z e)) :
    ∃(Q:Type) (_:Group Q) (_:Finite Q) (ρ:P→*Q),∀e,d<orderOf (ρ (z e)) := by
  classical
  let test (x:E×Fin d) := z x.1^(x.2.val+1)
  have nonone (x:E×Fin d) : test x≠1 := fun h=>never x.1 (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.succ_pos _,h⟩)
  choose N apart using (fun x:E×Fin d=>Group.exists_finiteIndexNormalSubgroup_notMem (test x) (nonone x))
  let Q:=(x:E×Fin d)→P⧸(N x).toSubgroup
  let ρ:P→*Q := MonoidHom.pi (fun x=>QuotientGroup.mk' (N x).toSubgroup)
  refine ⟨Q,inferInstance,inferInstance,ρ,?_⟩
  intro e
  by_contra! small
  let n:=orderOf (ρ (z e))
  have pos : 0<n := (isOfFinOrder_of_finite _).orderOf_pos
  let x:E×Fin d := (e,⟨n-1,by dsimp [n] at *; omega⟩)
  have eq : x.2.val+1=n := by dsimp [x]; omega
  have no := apart x
  apply no
  apply (QuotientGroup.eq_one_iff _).mp
  have identity : (ρ (z e))^n=1 := pow_orderOf_eq_one _
  have q := congrFun identity x
  change QuotientGroup.mk' (N x).toSubgroup (z e) ^ n=1 at q
  change QuotientGroup.mk' (N x).toSubgroup (z e ^ (x.2.val+1))=1
  rw [eq,map_pow]; exact q

theorem rank_of_free (s:Seams P V E) (f:FreeGroup B≃*P) (live:∀e,¬IsOfFinOrder (s.rim e)) :
    Nat.card B≤Nat.card V := by
  let _ := IsFreeGroup.ofMulEquiv f
  let _ := WellNestedWordProblem.CubicalGeometry.Schreier.free_residually_finite (G:=P)
  obtain ⟨Q,group,finite,ρ,large⟩ := large_quotient (Nat.card E) _ live
  exact rank_bound s ρ f large

#print axioms rank_of_free
end WellNestedWordProblem.SurfaceGraph.Count
