import WNGraphPairSecondCrossing
import Mathlib.GroupTheory.Perm.Cycle.Basic
namespace WellNestedWordProblem.GraphPair.Whitehead.TreeRay
open Function
variable {T E:Type} [DecidableEq E] (next:Equiv.Perm T) (dir:T→Direction E) (imm:LoopCover.Immersed next dir)

/-- One step along the fully labelled lift of a cyclic multiword. -/
def along:Equiv.Perm (FreeGroup E×T) where
  toFun p:=(p.1*letter (dir p.2),next p.2)
  invFun p:=(p.1*(letter (dir (next.symm p.2)))⁻¹,next.symm p.2)
  left_inv:=by rintro ⟨g,t⟩;simp
  right_inv:=by rintro ⟨g,t⟩;simp

omit [DecidableEq E] in
theorem forward_steps (x:FreeGroup E) (t:T) (n:ℕ):
    (along next dir)^[n] (x,t)=(x*vertex (positive next dir imm t) n,next^[n] t):=by
  induction n with
  | zero=>change (x,t)=(x*1,t);simp
  | succ n ih=>simp only [iterate_succ_apply',ih,step];change (_,_)=(_,_);simp [along,positive,mul_assoc]

omit [DecidableEq E] in
theorem backward_steps (x:FreeGroup E) (t:T) (n:ℕ):
    (along next dir).symm^[n] (x,t)=(x*vertex (negative next dir imm t) n,next.symm^[n] t):=by
  induction n with
  | zero=>change (x,t)=(x*1,t);simp
  | succ n ih=>simp only [iterate_succ_apply',ih,step];simp [along,negative,iterate_succ_apply',mul_assoc]

/-- Two labelled states represent exactly the same indexed peripheral line
when they are related by translating along that lift. -/
abbrev IndexedLine:=Quotient (Equiv.Perm.SameCycle.setoid (along next dir))

def lineOf (x:FreeGroup E) (t:T):IndexedLine next dir:=Quotient.mk'' (x,t)

theorem same_line (x:FreeGroup E) (t u:T):
    lineOf next dir 1 t=lineOf next dir x u ↔ onBaseLine next dir imm t x u:=by
  constructor
  · intro eq
    obtain ⟨j,h⟩:=Quotient.exact eq
    cases j with
    | ofNat n=>
      have read:((along next dir)^n) (1,t)=(vertex (positive next dir imm t) n,next^[n] t):=by
        simpa only [← Equiv.Perm.iterate_eq_pow,one_mul] using forward_steps next dir imm 1 t n
      change ((along next dir)^n) (1,t)=(x,u) at h
      rw [read] at h
      exact Or.inl ⟨n,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
    | negSucc n=>
      have read:((along next dir).symm^(n+1)) (1,t)=(vertex (negative next dir imm t) (n+1),next.symm^[n+1] t):=by
        simpa only [← Equiv.Perm.iterate_eq_pow,one_mul] using backward_steps next dir imm 1 t (n+1)
      have powEq:(along next dir)^Int.negSucc n=(along next dir).symm^(n+1):=by simp [zpow_negSucc,inv_pow];rfl
      rw [powEq,read] at h
      exact Or.inr ⟨n+1,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
  · rintro (⟨n,rfl,rfl⟩|⟨n,rfl,rfl⟩)
    · apply Quotient.sound; refine ⟨(n:ℤ),?_⟩
      simpa only [zpow_natCast,←Equiv.Perm.iterate_eq_pow,one_mul] using forward_steps next dir imm 1 t n
    · apply Quotient.sound; refine ⟨-(n:ℤ),?_⟩
      rw [zpow_neg,zpow_natCast,←inv_pow]
      change ((along next dir).symm^n) (1,t)=_
      simpa only [←Equiv.Perm.iterate_eq_pow,one_mul] using backward_steps next dir imm 1 t n

#print axioms same_line
end WellNestedWordProblem.GraphPair.Whitehead.TreeRay
