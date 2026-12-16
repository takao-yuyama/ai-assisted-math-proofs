import WNGraphPairLineStabilizer

namespace WellNestedWordProblem.GraphPair.Whitehead.TreeRay
open Function
variable {T E:Type} [Finite T] (next:Equiv.Perm T) (dir:T→Direction E) (imm:LoopCover.Immersed next dir)

noncomputable def basedLineWord (p:FreeGroup E×T):FreeGroup E:=
  p.1*LoopCover.loop next dir FreeGroup.of p.2*p.1⁻¹

include imm in
theorem move_line_word (p:FreeGroup E×T):basedLineWord next dir (along next dir p)=basedLineWord next dir p:=by
  classical
  rcases p with ⟨x,t⟩
  let l:=LoopCover.period next t
  have periodic:t∈periodicPts next:=minimalPeriod_pos_iff_mem_periodicPts.mp (permutation_period_pos next t)
  have length':LoopCover.period next (next t)=l:=minimalPeriod_apply periodic
  have comm:along next dir ((along next dir)^[l] (1,t))=(along next dir)^[l] (along next dir (1,t)):=by
    exact (iterate_succ_apply' (along next dir) l (1,t)).symm.trans (iterate_succ_apply (along next dir) l (1,t))
  change along next dir ((along next dir)^[l] (1,t))=(along next dir)^[l] (1*letter (dir t),next t) at comm
  rw [forward_steps next dir imm,forward_steps next dir imm,show next^[l] t=t from iterate_minimalPeriod] at comm
  have same:=congrArg Prod.fst comm
  have rel:LoopCover.loop next dir FreeGroup.of t*letter (dir t)=letter (dir t)*LoopCover.loop next dir FreeGroup.of (next t):=by
    simpa [along,pos_shift,LoopCover.loop,length',l] using same
  change x*letter (dir t)*LoopCover.loop next dir FreeGroup.of (next t)*(x*letter (dir t))⁻¹=_
  rw [mul_assoc x,←rel]
  simp [basedLineWord,mul_assoc]

include imm in
theorem move_line_iterates (p:FreeGroup E×T) (j:ℤ):
    basedLineWord next dir ((along next dir^j) p)=basedLineWord next dir p:=by
  let a:=along next dir
  let word:=basedLineWord next dir
  have plus (n:ℕ) (q:FreeGroup E×T):word ((a^n) q)=word q:=by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [pow_succ',Equiv.Perm.mul_apply,show word (a ((a^n) q))=word ((a^n) q) from move_line_word next dir imm _,ih]
  cases j with
  | ofNat n=>exact plus n p
  | negSucc n=>
    have eq:=plus (n+1) ((a^(n+1))⁻¹ p)
    change word ((a^Int.negSucc n) p)=word p
    rw [zpow_negSucc]
    simpa using eq.symm

noncomputable def lineElement:IndexedLine next dir→FreeGroup E:=
  Quotient.lift (basedLineWord next dir) (by
    intro p q h
    obtain ⟨j,rfl⟩:=h
    exact (move_line_iterates next dir imm p j).symm)

theorem label_at (x:FreeGroup E) (t:T):
    lineElement next dir imm (lineOf next dir x t)=x*LoopCover.loop next dir FreeGroup.of t*x⁻¹:=rfl

#print axioms move_line_word
#print axioms label_at
end WellNestedWordProblem.GraphPair.Whitehead.TreeRay
