import WNGraphPairCutLineIncidences
import WNSurfaceGraphCyclicRead
namespace WellNestedWordProblem.GraphPair.Whitehead.TreeRay
open Function WellNestedWordProblem.SurfaceGraph.Ribbon
variable {I E:Type} (w:Multiword I E) (live:∀i,0<(w i).length)

def baseTag (i:I):Tag w:=⟨i,⟨0,live i⟩⟩

theorem at_position (i:I) (k:Fin (w i).length):
    (cyclicNext w)^[k.val] (baseTag w live i)=⟨i,k⟩:=by
  let _ : NeZero (w i).length:=k.neZero
  let f:Fin (w i).length→Tag w:=fun s=>⟨i,s⟩
  have co:Semiconj f (finRotate _) (cyclicNext w):=fun _=>rfl
  change (cyclicNext w)^[k.val] (f 0)=_
  rw [←co.iterate_right k.val 0,rotate_iter]
  simp [f]

theorem row_period (t:Tag w):LoopCover.period (cyclicNext w) t=(w t.1).length:=by
  obtain ⟨i,k⟩:=t
  let _ : NeZero (w i).length:=k.neZero
  let f:Fin (w i).length→Tag w:=fun s=>⟨i,s⟩
  have co:Semiconj f (finRotate _) (cyclicNext w):=fun _=>rfl
  have inj:Injective f:=fun _ _ h=>eq_of_heq (Sigma.mk.inj h).2
  have ret (n:ℕ):IsPeriodicPt (cyclicNext w) n (f k) ↔ (w i).length∣n:=by
    change (cyclicNext w)^[n] (f k)=f k ↔ _
    rw [←co.iterate_right n k,inj.eq_iff,rotate_closed]
  exact Nat.dvd_antisymm ((ret _).mpr dvd_rfl).minimalPeriod_dvd ((ret _).mp (isPeriodicPt_minimalPeriod ..))

variable (imm:LoopCover.Immersed (cyclicNext w) (cyclicDir w))

include imm in
theorem base_reads (i:I):elevationWord w (baseTag w live i)=eval (w i):=by
  classical
  let t:=baseTag w live i
  let s:=positive _ _ imm t
  let n:=(w i).length
  have prefixEq:prefixWord s n=w i:=by
    change List.ofFn (fun j:Fin n=>(positive _ _ imm t).letterAt j.val)=_
    rw [←List.ofFn_get (w i)]
    apply congrArg List.ofFn
    funext j
    change cyclicDir w ((cyclicNext w)^[j.val] t)=(w i).get j
    rw [show (cyclicNext w)^[j.val] t=⟨i,j⟩ from at_position w live i j]
    rfl
  have read:=pos_shift _ _ imm t n
  change LoopCover.prefixProduct _ _ _ t _=_
  rw [row_period]
  exact read.symm.trans ((congrArg FreeGroup.mk prefixEq).trans (mk_eval _))

private theorem entire {X Y:Type} (a:Equiv.Perm X) (f:X→Y) (move:∀x,f (a x)=f x) (x:X) (j:ℤ):
    f ((a^j) x)=f x:=by
  have plus (n:ℕ) (p:X):f ((a^n) p)=f p:=by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [pow_succ',Equiv.Perm.mul_apply,move,ih]
  cases j with
  | ofNat n=>exact plus n x
  | negSucc n=>rw [zpow_negSucc];simpa using (plus (n+1) ((a^(n+1))⁻¹ x)).symm

def lineRow:IndexedLine (cyclicNext w) (cyclicDir w)→I:=
  Quotient.lift (fun z:FreeGroup E×Tag w=>z.2.1) (by
    rintro p _ ⟨j,rfl⟩
    exact (entire (along (cyclicNext w) (cyclicDir w)) (fun z=>z.2.1) (fun _=>rfl) p j).symm)

@[simp] theorem row_of (x:FreeGroup E) (t:Tag w):lineRow w (lineOf _ _ x t)=t.1:=rfl

include imm in
theorem line_representative (L:IndexedLine (cyclicNext w) (cyclicDir w)):
    ∃x:FreeGroup E,L=x•lineOf _ _ 1 (baseTag w live (lineRow w L)):=by
  induction L using Quotient.inductionOn with | _ p=>
    obtain ⟨y,⟨i,k⟩⟩:=p
    let t:=baseTag w live i
    let v:=vertex (positive _ _ imm t) k.val
    have eq:lineOf _ _ 1 t=lineOf (cyclicNext w) (cyclicDir w) v ⟨i,k⟩:=by
      apply Quotient.sound
      refine ⟨(k.val:ℤ),?_⟩
      rw [zpow_natCast,←Equiv.Perm.iterate_eq_pow,forward_steps _ _ imm,one_mul]
      exact Prod.ext rfl (at_position w live i k)
    refine ⟨y*v⁻¹,?_⟩
    change lineOf _ _ y ⟨i,k⟩=(y*v⁻¹)•lineOf _ _ 1 t
    rw [eq,shift_line]
    simp

#print axioms base_reads
#print axioms line_representative
end WellNestedWordProblem.GraphPair.Whitehead.TreeRay
