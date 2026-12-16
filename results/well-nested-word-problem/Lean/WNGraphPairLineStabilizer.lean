import WNGraphPairIndexedLines
import Mathlib.GroupTheory.GroupAction.Quotient
namespace WellNestedWordProblem.GraphPair.Whitehead.TreeRay
open Function
variable {T E:Type} (next:Equiv.Perm T) (dir:T→Direction E)

def translateLineState (g:FreeGroup E):Equiv.Perm (FreeGroup E×T) where
  toFun p:=(g*p.1,p.2)
  invFun p:=(g⁻¹*p.1,p.2)
  left_inv:=by rintro ⟨x,t⟩;simp
  right_inv:=by rintro ⟨x,t⟩;simp

theorem translate_states (g:FreeGroup E):Commute (translateLineState (T:=T) g) (along next dir):=by
  ext p <;> simp [translateLineState,along,mul_assoc]

def shiftLine (g:FreeGroup E):IndexedLine next dir→IndexedLine next dir:=
  Quotient.map (translateLineState g) (by
    intro p q h
    obtain ⟨j,hj⟩:=h
    refine ⟨j,?_⟩
    rw [←hj]
    exact congrArg (fun z:Equiv.Perm (FreeGroup E×T)=>z p) ((translate_states next dir g).zpow_right j).eq.symm)

instance lineAction:MulAction (FreeGroup E) (IndexedLine next dir) where
  smul:=shiftLine next dir
  one_smul:=by intro q;induction q using Quotient.inductionOn with
            | _ p=>rcases p with ⟨x,t⟩;change lineOf next dir (1*x) t=lineOf next dir x t;rw [one_mul]
  mul_smul:=by intro g h q;induction q using Quotient.inductionOn with
               | _ p=>rcases p with ⟨x,t⟩;change lineOf next dir ((g*h)*x) t=lineOf next dir (g*(h*x)) t;rw [mul_assoc]

@[simp] theorem shift_line (g x:FreeGroup E) (t:T):
    g•lineOf next dir x t=lineOf next dir (g*x) t:=rfl

variable [DecidableEq E] (imm:LoopCover.Immersed next dir)
include imm in
theorem line_stabilizer (t:T):
    MulAction.stabilizer (FreeGroup E) (lineOf next dir 1 t)=
      Subgroup.zpowers (LoopCover.loop next dir FreeGroup.of t):=by
  let l:=LoopCover.period next t
  let a:=LoopCover.loop next dir FreeGroup.of t
  have returns:next^[l] t=t:=iterate_minimalPeriod
  have read:vertex (positive next dir imm t) l=a:=pos_shift ..
  ext x
  change x•lineOf next dir 1 t=lineOf next dir 1 t ↔ x∈Subgroup.zpowers a
  rw [shift_line,mul_one,eq_comm,same_line next dir imm]
  constructor
  · rintro (⟨k,point,ret⟩|⟨k,point,ret⟩)
    · obtain ⟨j,hj⟩:=(show IsPeriodicPt next k t from ret.symm).minimalPeriod_dvd
      have eq:k=j*l:=by simpa [l,Nat.mul_comm] using hj
      obtain ⟨plus,_⟩:=periodic_powers next dir imm t l returns j
      exact ⟨(j:ℤ),by simp only [zpow_natCast];rw [←read,←plus,←eq,←point]⟩
    · have close:next^[k] t=t:=by
        calc next^[k] t=next^[k] (next.symm^[k] t):=congrArg (next^[k]) ret
             _ = t:=(next.right_inv.iterate k) t
      obtain ⟨j,hj⟩:=(show IsPeriodicPt next k t from close).minimalPeriod_dvd
      have eq:k=j*l:=by simpa [l,Nat.mul_comm] using hj
      obtain ⟨_,minus⟩:=periodic_powers next dir imm t l returns j
      exact ⟨-(j:ℤ),by change a^(-(j:ℤ))=x;rw [zpow_neg,zpow_natCast,←inv_pow,←read,←minus,←eq,←point]⟩
  · rintro ⟨j,rfl⟩
    have more (n:ℕ):next^[n*l] t=t:=by
      have h:IsPeriodicPt next (n*l) t:=isPeriodicPt_iff_minimalPeriod_dvd.mpr ⟨n,Nat.mul_comm n l⟩
      exact h
    cases j with
    | ofNat n=>
      obtain ⟨plus,_⟩:=periodic_powers next dir imm t l returns n
      exact Or.inl ⟨n*l,by rw [plus,read];rfl,(more n).symm⟩
    | negSucc n=>
      let k:=(n+1)*l
      obtain ⟨_,minus⟩:=periodic_powers next dir imm t l returns (n+1)
      have backward:t=next.symm^[k] t:=by
        calc t=next.symm^[k] (next^[k] t):=((next.left_inv.iterate k) t).symm
             _ = _:=congrArg (next.symm^[k]) (more (n+1))
      exact Or.inr ⟨k,by change a^(Int.negSucc n)=_;rw [show k=(n+1)*l from rfl,minus,read,zpow_negSucc,inv_pow],backward⟩

#print axioms line_stabilizer
end WellNestedWordProblem.GraphPair.Whitehead.TreeRay
