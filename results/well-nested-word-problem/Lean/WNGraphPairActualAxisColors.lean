import WNGraphPairPeriodicAxisEnds

namespace WellNestedWordProblem.GraphPair.Whitehead.TreeRay
open Function
variable {E T:Type} [DecidableEq E] (next:Equiv.Perm T) (dir:T→Direction E) (imm:LoopCover.Immersed next dir)

theorem axis_colors (b:FreeGroup E→Bool) (N:ℕ)
    (stable:∀x,N≤FreeGroup.norm x → ∀d,b (x*letter d)=b x)
    (r:TreeRay E) (n:ℕ) (t:T) (l:ℕ) (lp:0<l) (returns:next^[l] t=t)
    (back:forward r n (opposite (dir (next.symm t)))) (onward:forward r n (dir t))
    (a:FreeGroup E) (read:vertex (positive next dir imm t) l=a)
    (p:ℕ) (pos:0<p) (ends:∃M,∀j,M≤j →
      b (vertex r n*a^(p*j))=b (vertex r n*a⁻¹^(p*j))):
    ∃u v,agree n r u ∧ agree n r v ∧ u.letterAt n=opposite (dir (next.symm t)) ∧
      v.letterAt n=dir t ∧ b (vertex u N)=b (vertex v N):=by
  let u:=appendTail r n (negative next dir imm t) back
  let v:=appendTail r n (positive next dir imm t) onward
  refine ⟨u,v,appended_agree r n (negative next dir imm t) back,appended_agree r n (positive next dir imm t) onward,?_,?_,?_⟩
  · simpa [u,negative] using appended_letter r n (negative next dir imm t) back 0
  · simpa [v,positive] using appended_letter r n (positive next dir imm t) onward 0
  obtain ⟨M,after⟩:=ends
  let j:=max N M
  let k:=(p*j)*l
  have far:N≤n+k:=by
    have one:j≤p*j:=Nat.le_mul_of_pos_left j pos
    have two:p*j≤(p*j)*l:=Nat.le_mul_of_pos_right _ lp
    have large:N≤j:=Nat.le_max_left ..; omega
  obtain ⟨plus,minus⟩:=periodic_powers next dir imm t l returns (p*j)
  have left:vertex u (n+k)=vertex r n*a⁻¹^(p*j):=by
    rw [show vertex u (n+k)=_ from appended_vertex r n (negative next dir imm t) back k]
    rw [show k=p*j*l from rfl,minus,read]
  have right:vertex v (n+k)=vertex r n*a^(p*j):=by
    rw [show vertex v (n+k)=_ from appended_vertex r n (positive next dir imm t) onward k]
    rw [show k=p*j*l from rfl,plus,read]
  have agreement:=after j (Nat.le_max_right ..)
  calc b (vertex u N)=b (vertex u (n+k)):=((eventual_color b N stable).1 u _ far).symm
       _ = b (vertex v (n+k)):=by rw [left,right]; exact agreement.symm
       _ = b (vertex v N):=(eventual_color b N stable).1 v _ far

#print axioms axis_colors
end WellNestedWordProblem.GraphPair.Whitehead.TreeRay
