import WNGraphPairExtendedAxes

namespace WellNestedWordProblem.GraphPair.Whitehead.TreeRay
open Function
variable {E T:Type} [DecidableEq E] (next:Equiv.Perm T) (dir:T→Direction E) (imm:LoopCover.Immersed next dir)
local notation "P" => positive next dir imm
local notation "M" => negative next dir imm

private theorem back_first (t:T) (k:ℕ):vertex (M t) (k+1)=
    (letter (dir (next.symm t)))⁻¹*vertex (M (next.symm t)) k:=by
  have shift (i:ℕ):(M t).letterAt (1+i)=(M (next.symm t)).letterAt i:=by
    change opposite (dir (next.symm^[(1+i)+1] t))=opposite (dir (next.symm^[i+1] (next.symm t)))
    rw [Nat.add_comm 1 i,iterate_succ_apply]
  rw [Nat.add_comm,vertex_shift _ _ 1 shift]
  have one:vertex (M t) 1=(letter (dir (next.symm t)))⁻¹:=by
    rw [show (1:Nat)=0+1 from rfl,step]
    change 1*letter (opposite (dir (next.symm t)))=_
    simp
  rw [one]

theorem opposite_segment (t:T) (k:ℕ):
    vertex (M (next^[k] t)) k=(vertex (P t) k)⁻¹:=by
  induction k with
  | zero=>change (1:FreeGroup E)=1⁻¹; simp
  | succ k ih=>
    rw [iterate_succ_apply',back_first,Equiv.symm_apply_apply,ih,step,mul_inv_rev]
    rfl

theorem periodic_powers (t:T) (l:ℕ) (cycle:next^[l] t=t) (j:ℕ):
    vertex (P t) (j*l)=(vertex (P t) l)^j ∧ vertex (M t) (j*l)=(vertex (P t) l)⁻¹^j:=by
  have rev:next.symm^[l] t=t:=by
    rw [←cycle]
    have cancel:LeftInverse (next.symm^[l]) (next^[l]):=next.left_inv.iterate l
    rw [cancel,cycle]
  have plus (k:ℕ):(P t).letterAt (l+k)=(P t).letterAt k:=by
    change dir (next^[l+k] t)=_
    rw [Nat.add_comm,iterate_add_apply,cycle]; rfl
  have minus (k:ℕ):(M t).letterAt (l+k)=(M t).letterAt k:=by
    change opposite (dir (next.symm^[(l+k)+1] t))=_
    rw [show (l+k)+1=(k+1)+l by omega,iterate_add_apply,rev]; rfl
  obtain ⟨p,m⟩:=And.intro (vertex_period (P t) l plus j) (vertex_period (M t) l minus j)
  have inverse:=opposite_segment next dir imm t l
  rw [cycle] at inverse
  exact ⟨p,m.trans (congrArg (fun x:FreeGroup E=>x^j) inverse)⟩

#print axioms opposite_segment
#print axioms periodic_powers
end WellNestedWordProblem.GraphPair.Whitehead.TreeRay
