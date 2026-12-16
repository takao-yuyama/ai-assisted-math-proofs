import WellNestedWordProblem.RelativeSurfaceMaps.LocalPowerChange
import WellNestedWordProblem.RelativeSurfaceMaps.SubstitutionRank
import WellNestedWordProblem.RelativeSurfaceMaps.FamilyFiberSums
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph.Seam
variable {H I J:Type} [Group H] [Fintype J] {a:I→H}

/-- Replacing each peripheral label by an arbitrary nonempty finite
list of positive powers preserves the normalized Euler defect of an
essential quadratic family. All cosets of each new cyclic subgroup
are counted. -/
theorem QuadraticFamily.change_powers (P:QuadraticFamily a) (p:J→I) (d:J→ℕ)
    (live:∀i,Function.Injective (fun z:ℤ=>(a i)^z)) (all:Function.Surjective p) (pos:∀j,0<d j):
    ∃Q:QuadraticFamily (Cover.powered a p d),∃c:ℕ,0<c ∧ Q.sheets=c*P.sheets ∧ Q.defect=(c:ℤ)*P.defect:=by
  classical
  let R (v:P.V):Refinement (P.piece v) p d:=Classical.choice (local_change (P.piece v) p d live all pos)
  let idx (v:P.V):=(R v).index
  let D:=∏v,idx v
  have scale (v):copies idx v*idx v=D:=Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  let L:=(v:P.V)×Fin (copies idx v)
  let Q (l:L):=(R l.1).Q
  let f (l:L):=(R l.1).F
  let χ (v:P.V):ℤ:=(Nat.card (P.piece v).X:ℤ)-1
  have mult (j:J):total (fun q:(l:L)×(R l.1).U=>(f q.1).port q.2) (fun q=>(f q.1).degree q.2) j=D*P.sheets:=by
    rw [family_total (fun l=>(f l).port) (fun l=>(f l).degree), Fintype.sum_sigma]
    rw [←P.uniform (p j),family_total (fun v=>(P.piece v).map.port) (fun v=>(P.piece v).map.degree) (p j),Finset.mul_sum]
    apply Finset.sum_congr rfl;intro v _
    change (∑_:Fin (copies idx v),total (R v).F.port (R v).F.degree j)=_
    rw [(R v).mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
    exact congrArg (fun k=>k*total (P.piece v).map.port (P.piece v).map.degree (p j)) (scale v)
  have hpos:0<D*P.sheets:=Nat.mul_pos (Finset.prod_pos (fun v _=>(R v).positive)) P.positive
  let S:=QuadraticFamily.pool Q f (D*P.sheets) hpos mult
  let b:=∏l,(Q l).sheets
  have bpos:0<b:=Finset.prod_pos (fun l _=>(Q l).positive)
  refine ⟨S,D*b,Nat.mul_pos (Finset.prod_pos (fun v _=>(R v).positive)) bpos,?_,?_⟩
  · change (D*P.sheets)*b=(D*b)*P.sheets;ring
  have twice (l:L):(Q l).defect=((Q l).sheets:ℤ)*((idx l.1:ℤ)*χ l.1):=by
    change (R l.1).Q.defect=((R l.1).Q.sheets:ℤ)*_
    rw [(R l.1).defect,(R l.1).two];push_cast;ring
  have calc_:=QuadraticFamily.pool_defect Q f _ hpos mult _ twice
  have su:(∑l:L,(idx l.1:ℤ)*χ l.1)=(D:ℤ)*P.defect:=by
    rw [Fintype.sum_sigma,QuadraticFamily.defect,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro v _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
    have eq:(copies idx v:ℤ)*(idx v:ℤ)=D:=by exact_mod_cast scale v
    rw [eq]
  change (QuadraticFamily.pool Q f _ hpos mult).defect=_
  rw [calc_,su]
  have bcast:(∏l:L,((Q l).sheets:ℤ))=(b:ℤ):=by simp [b]
  rw [bcast];push_cast;ring
#print axioms QuadraticFamily.change_powers
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
