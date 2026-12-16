import WellNestedWordProblem.RelativeSurfaceMaps.PeriodicTracks
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
namespace WellNestedWordProblem.RelativeSurfaceMaps.AxisCore.Cyclic
variable {X:Type} (w:List (X×Bool))
noncomputable def vertex (z:ℤ):FreeGroup X:=(FreeGroup.mk w)^(z/(w.length:ℤ))*FreeGroup.mk (w.take ((z%(w.length:ℤ)).toNat))
noncomputable def track:Track (FreeGroup X) where
  at_:=vertex w
  step k:=(vertex w k)⁻¹*vertex w (k+1)
  move k:=by simp

theorem shift (pos:0<w.length) (z q:ℤ):
    vertex w (z+q*w.length)=(FreeGroup.mk w)^q*vertex w z:=by
  have ne:(w.length:ℤ)≠0:=by exact_mod_cast pos.ne'
  unfold vertex
  rw [Int.add_mul_emod_self_right,Int.add_mul_ediv_right _ _ ne]
  rw [add_comm (z/(w.length:ℤ)) q,zpow_add,mul_assoc]

theorem period (pos:0<w.length):Function.Periodic (track w).step (w.length:ℤ):=by
  intro k
  have a:vertex w (k+w.length)=FreeGroup.mk w*vertex w k:=by simpa only [one_mul,zpow_one] using shift w pos k 1
  have b:vertex w (k+w.length+1)=FreeGroup.mk w*vertex w (k+1):=by
    simpa only [show k+(w.length:ℤ)+1=k+1+w.length by omega,one_mul,zpow_one] using shift w pos (k+1) 1
  change (vertex w (k+w.length))⁻¹*vertex w (k+w.length+1)=(vertex w k)⁻¹*vertex w (k+1)
  rw [a,b];group

theorem length_nonnegative [DecidableEq X] (good:FreeGroup.IsCyclicallyReduced w) (pos:0<w.length) (n:ℕ):
    FreeGroup.norm (vertex w n)=n:=by
  let q:=n/w.length
  let r:=n%w.length
  let u:=(List.replicate q w).flatten
  have reduced:FreeGroup.IsReduced (u++w.take r):=by
    apply (good.flatten_replicate (q+1)).isReduced.infix
    refine ⟨[],w.drop r,?_⟩
    simp [u,List.replicate_succ',List.append_assoc]
  have explicit:vertex w n=FreeGroup.mk (u++w.take r):=by
    change (FreeGroup.mk w)^((n:ℤ)/(w.length:ℤ))*FreeGroup.mk (w.take (((n:ℤ)%(w.length:ℤ)).toNat))=_
    rw [←Int.natCast_ediv,←Int.natCast_mod,Int.toNat_natCast,zpow_natCast,FreeGroup.pow_mk,FreeGroup.mul_mk]
  rw [explicit,FreeGroup.norm,FreeGroup.toWord_mk,reduced.reduce_eq,List.length_append,List.length_take]
  have qr:q*w.length+r=n:=by simpa [q,r,mul_comm,add_comm] using Nat.mod_add_div n w.length
  have lp:u.length=q*w.length:=by simp [u]
  rw [lp,min_eq_left (Nat.mod_lt n pos).le]
  exact qr

theorem simple [DecidableEq X] (good:FreeGroup.IsCyclicallyReduced w) (pos:0<w.length):
    Function.Injective (vertex w):=by
  intro x y eq
  let k:ℤ:=|x|+|y|
  have kpos:0≤k:=by dsimp [k];positivity
  have larger:k≤k*(w.length:ℤ):=by nlinarith [show (1:ℤ)≤w.length by omega]
  have a:0≤x+k*w.length:=by have:=neg_abs_le x;have:=abs_nonneg y;dsimp only [k] at larger ⊢;omega
  have b:0≤y+k*w.length:=by have:=neg_abs_le y;have:=abs_nonneg x;dsimp only [k] at larger ⊢;omega
  have go:vertex w ((x+k*w.length).toNat:ℕ)=vertex w ((y+k*w.length).toNat:ℕ):=by
    rw [Int.toNat_of_nonneg a,Int.toNat_of_nonneg b,shift w pos,shift w pos,eq]
  have lengths:=congrArg FreeGroup.norm go
  rw [length_nonnegative w good pos,length_nonnegative w good pos] at lengths
  omega

#print axioms simple
end WellNestedWordProblem.RelativeSurfaceMaps.AxisCore.Cyclic
