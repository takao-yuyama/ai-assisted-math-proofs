import WellNestedWordProblem.RelativeSurfaceMaps.RelativeComposition
import WNSurfaceGraphFoldedMass

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph.Seam
variable {X J I:Type}
private def factors (f:X→J) (g:J→I) (i:I):
    Ends (g∘f) i≃(j:Ends g i)×Ends f j.val where
  toFun x:=⟨⟨f x.val,x.property⟩,⟨x.val,rfl⟩⟩
  invFun q:=⟨q.2.val,(congrArg g q.2.property).trans q.1.property⟩
  left_inv _:=rfl
  right_inv:=by rintro ⟨⟨j,hj⟩,⟨x,h⟩⟩; change f x=j at h; subst j; rfl

theorem total_comp [Fintype X] [Fintype J] (f:X→J) (g:J→I) (u:X→ℕ) (v:J→ℕ) (i:I):
    total (g∘f) (fun x=>v (f x)*u x) i=total g (fun j=>v j*total f u j) i:=by
  classical
  rw [sum_over,sum_over]
  calc _ = ∑q:((j:Ends g i)×Ends f j.val),v q.1.val*u q.2.val:=by
          apply Fintype.sum_equiv (factors f g i); intro x; rfl
       _ = _:=by
          rw [Fintype.sum_sigma]; apply Finset.sum_congr rfl
          intro j _
          rw [sum_over,Finset.mul_sum]

variable {A B:Type} [Group A] [Group B] {a:I→A} {b:J→B}

noncomputable def Admissible.post [Fintype J] (S:Admissible b) (F:Hom a b) (n:ℕ) (positive:0<n)
    (degree:∀i,total F.port F.degree i=n):Admissible a where
  V:=S.V
  piece j:=(S.piece j).push F
  sheets:=n*S.sheets
  pos:=Nat.mul_pos positive S.pos
  uniform i:=by
    classical
    let X:=(v:S.V)×(S.piece v).J
    let Y:=(v:S.V)×((S.piece v).push F).J
    let base (x:X):=(S.piece x.1).port x.2
    let u (x:X):=(S.piece x.1).degree x.2
    let p (y:Y):=((S.piece y.1).push F).port y.2
    let v (y:Y):=((S.piece y.1).push F).degree y.2
    let e:X≃Y:=Equiv.sigmaCongrRight fun j=>(S.piece j).identify F
    have id (x:X):p (e x)=(F.port∘base) x:=(S.piece x.1).pushed_port F x.2
    have scale (x:X):v (e x)=F.degree (base x)*u x:=(S.piece x.1).pushed_degree F x.2
    let fib:=restrictEquiv e (F.port∘base) p id i
    change total p v i=_
    calc total p v i=total (F.port∘base) (fun x=>F.degree (base x)*u x) i:=by
            rw [sum_over,sum_over]
            exact (Fintype.sum_equiv fib _ _ (fun x=>(scale x.val).symm)).symm
         _ = total F.port (fun j=>F.degree j*S.sheets) i:=by
            rw [total_comp]; congr 1; funext j; rw [show total base u j=S.sheets from S.uniform j]
         _ = n*S.sheets:=by
            rw [←degree i,sum_over,sum_over,Finset.sum_mul]

#print axioms Admissible.post
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
