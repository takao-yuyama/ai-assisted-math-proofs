import WNGraphPairSurvivorObstruction
import Mathlib.Data.ZMod.Basic

namespace WellNestedWordProblem.RelativeSurfaceMaps.CyclicCover
open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
variable {I E:Type} [Fintype I] (w:Multiword I E) (d:ℕ) [NeZero d]

abbrev State:=Tag w×ZMod d

def inc (t:Tag w):ZMod d:=if t.2.val+1=(w t.1).length then 1 else 0

def skew:Equiv.Perm (State w d) where
  toFun p:=((cyclicNext w) p.1,p.2+inc w d p.1)
  invFun p:=((cyclicNext w).symm p.1,p.2-inc w d ((cyclicNext w).symm p.1))
  left_inv p:=by simp
  right_inv p:=by simp

def dir (p:State w d):Direction E:=cyclicDir w p.1

theorem immersion (h:Minimal w):LoopCover.Immersed (skew w d) (dir w d):=
  fun p=>immersed_multicycle h p.1

noncomputable def projection (h:Minimal w):FreeGroup E→*Equiv.Perm (State w d):=
  LoopCover.quotientMap (skew w d) (dir w d) (immersion w d h)

theorem step (h:Minimal w) (t:Tag w) (z:ZMod d):
    (projection w d h (letter (cyclicDir w t)))⁻¹ (t,z)=((cyclicNext w) t,z+inc w d t):=by
  let p:State w d:=(t,z)
  have eq:=LoopCover.quotient_follows (skew w d) (dir w d) (immersion w d h) p
  change (LoopCover.signed (fun e=>projection w d h (FreeGroup.of e)) (cyclicDir w t))⁻¹ (t,z)=_ at eq
  rcases ht:cyclicDir w t with ⟨e,b⟩
  rw [ht] at eq
  cases b <;> simpa [letter,LoopCover.signed,skew,p] using eq

private theorem singleton (v:Direction E):eval [v]=letter v:=by simp [eval]

private theorem next_inside {n:ℕ} (k:Fin n) (small:k.val+1<n):(finRotate n k).val=k.val+1:=by
  cases n with
  | zero=>exact k.elim0
  | succ n=>
    apply coe_finRotate_of_ne_last
    intro eq; subst k; simp at small

private theorem next_end {n:ℕ} (k:Fin n) (atEnd:k.val+1=n):(finRotate n k).val=0:=by
  cases n with
  | zero=>exact k.elim0
  | succ n=>
    have last:k=Fin.last n:=Fin.ext (by simpa using atEnd)
    rw [last,finRotate_last]; rfl

def point (i:I) (k:ℕ) (hk:k<(w i).length) (z:ZMod d):State w d:=(⟨i,⟨k,hk⟩⟩,z)

theorem initial_segment (h:Minimal w) (i:I) (positive:0<(w i).length) (z:ZMod d)
    (k:ℕ) (hk:k<(w i).length):
    (projection w d h (eval ((w i).take k)))⁻¹ (point w d i 0 positive z)=point w d i k hk z:=by
  induction k with
  | zero=>simp [eval]
  | succ n ih=>
    have small:n<(w i).length:=by omega
    rw [List.take_succ_eq_append_getElem small,eval_append,map_mul,mul_inv_rev,Equiv.Perm.mul_apply,ih small]
    rw [singleton]
    change (projection w d h (letter (cyclicDir w ⟨i,⟨n,small⟩⟩)))⁻¹ (⟨i,⟨n,small⟩⟩,z)=_
    rw [step]
    have advance:finRotate _ (⟨n,small⟩:Fin (w i).length)=⟨n+1,hk⟩:=Fin.ext (next_inside _ hk)
    have no:n+1≠(w i).length:=by omega
    simp [point,cyclicNext,inc,advance,no]

theorem lap (h:Minimal w) (i:I) (positive:0<(w i).length) (z:ZMod d):
    (projection w d h (eval (w i)))⁻¹ (point w d i 0 positive z)=point w d i 0 positive (z+1):=by
  let n:=(w i).length-1
  have atEnd:n+1=(w i).length:=by dsimp [n];omega
  have small:n<(w i).length:=by omega
  have full:(w i).take (n+1)=w i:=by rw [atEnd,List.take_length]
  have split:w i=(w i).take n++[(w i)[n]]:=full.symm.trans (List.take_succ_eq_append_getElem small)
  rw [split]
  simp only [eval_append,map_mul,mul_inv_rev,Equiv.Perm.mul_apply]
  rw [initial_segment w d h i positive z n small,singleton]
  change (projection w d h (letter (cyclicDir w ⟨i,⟨n,small⟩⟩)))⁻¹ (⟨i,⟨n,small⟩⟩,z)=_
  rw [step]
  have wrap:finRotate _ (⟨n,small⟩:Fin (w i).length)=⟨0,positive⟩:=Fin.ext (next_end _ atEnd)
  simp [point,cyclicNext,inc,wrap,atEnd]

#print axioms lap
end WellNestedWordProblem.RelativeSurfaceMaps.CyclicCover
