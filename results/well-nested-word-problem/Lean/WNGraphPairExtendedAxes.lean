import WNGraphPairSchreierCuts
import WNGraphPairCleanElevations

namespace WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {E:Type} [DecidableEq E]

def appendTail (r:TreeRay E) (n:ℕ) (s:TreeRay E) (out:forward r n (s.letterAt 0)):TreeRay E where
  letterAt k:=if k<n then r.letterAt k else s.letterAt (k-n)
  reduced k:=by
    by_cases before:k+1<n
    · simp only [if_pos before,if_pos (show k<n by omega)]; exact r.reduced k
    by_cases inside:k<n
    · have eq:n=k+1:=by omega
      simp only [if_neg before,if_pos inside,show k+1-n=0 by omega]
      exact out k eq
    · simp only [if_neg before,if_neg inside,show k+1-n=(k-n)+1 by omega]
      exact s.reduced _

theorem appended_agree (r:TreeRay E) (n:ℕ) (s:TreeRay E) (out:forward r n (s.letterAt 0)):
    agree n r (appendTail r n s out):=fun i hi=>by simp [appendTail,hi]

theorem appended_letter (r:TreeRay E) (n:ℕ) (s:TreeRay E) (out:forward r n (s.letterAt 0)) (k:ℕ):
    (appendTail r n s out).letterAt (n+k)=s.letterAt k:=by simp [appendTail]

theorem appended_vertex (r:TreeRay E) (n:ℕ) (s:TreeRay E) (out:forward r n (s.letterAt 0)) (k:ℕ):
    vertex (appendTail r n s out) (n+k)=vertex r n*vertex s k:=by
  induction k with
  | zero=>simpa [vertex,prefixWord] using (vertex_eq (appended_agree r n s out)).symm
  | succ k ih=>rw [show n+(k+1)=(n+k)+1 from rfl,step,ih,appended_letter,step,mul_assoc]

variable {T:Type} (next:Equiv.Perm T) (dir:T→Direction E) (imm:LoopCover.Immersed next dir)

def positive (t:T):TreeRay E where
  letterAt k:=dir (next^[k] t)
  reduced k:=by rw [Function.iterate_succ_apply']; exact (imm _).symm

def negative (t:T):TreeRay E where
  letterAt k:=opposite (dir (next.symm^[k+1] t))
  reduced k:=by
    let v:=next.symm^[k+1] t
    have no:=imm (next.symm v)
    rw [Equiv.apply_symm_apply] at no
    intro e
    apply no
    simpa only [Function.iterate_succ_apply',opposite_twice,v] using e

theorem pos_shift (t:T) (n:ℕ):vertex (positive next dir imm t) n=
    LoopCover.prefixProduct next dir FreeGroup.of t n:=by
  induction n with
  | zero=>rfl
  | succ n h=>
    rw [step,h]
    change _*letter (dir (next^[n] t))=_*LoopCover.signed FreeGroup.of (dir (next^[n] t))
    rfl

theorem vertex_shift (r s:TreeRay E) (l:ℕ) (match_:∀k,r.letterAt (l+k)=s.letterAt k) (n:ℕ):
    vertex r (l+n)=vertex r l*vertex s n:=by
  induction n with
  | zero=>simp [vertex,prefixWord]
  | succ n h=>rw [show l+(n+1)=(l+n)+1 from rfl,step,h,match_,step,mul_assoc]

theorem vertex_period (r:TreeRay E) (l:ℕ) (per:∀k,r.letterAt (l+k)=r.letterAt k) (j:ℕ):
    vertex r (j*l)=(vertex r l)^j:=by
  induction j with
  | zero=>rw [Nat.zero_mul,pow_zero]; rfl
  | succ j ih=>rw [Nat.succ_mul,Nat.add_comm,vertex_shift r r l per,ih,pow_succ']

#print axioms appended_vertex
#print axioms vertex_period
end WellNestedWordProblem.GraphPair.Whitehead.TreeRay
