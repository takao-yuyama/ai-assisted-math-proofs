import WNSurfaceGraphMaximumDegrees
namespace WellNestedWordProblem.SurfaceGraph.Seam
variable {P J:Type} [Fintype J] (tag:J→P×Bool) (wt:J→ℕ)
def unsign (p:P):Ends (fun j=>(tag j).1) p≃(b:Bool)×Ends tag (p,b) where
  toFun j:=⟨(tag j.val).2,⟨j.val,Prod.ext j.property rfl⟩⟩
  invFun j:=⟨j.2.val,congrArg Prod.fst j.2.property⟩
  left_inv _:=rfl
  right_inv:=by rintro ⟨b,⟨j,h⟩⟩; obtain rfl:b=(tag j).2:=(congrArg Prod.snd h).symm; rfl

theorem sum_over {X Y:Type} [Fintype X] (f:X→Y) (weights:X→ℕ) (p:Y) [Fintype (Ends f p)] : total f weights p=∑j:Ends f p,weights j.val:=by
  unfold total
  congr 1
  exact congrArg (fun F:Fintype (Ends f p)=>F.elems) (Subsingleton.elim _ _)

theorem both_mass (p:P) (N:ℕ) (same:∀b,total tag wt (p,b)=N):
    total (fun j=>(tag j).1) wt p=2*N:=by
  classical
  let e:=unsign tag p
  rw [sum_over]
  calc _ = ∑s:((b:Bool)×Ends tag (p,b)),wt s.2.val := Fintype.sum_equiv e _ _ (fun _=>rfl)
       _ = ∑b:Bool,total tag wt (p,b) := by
               rw [Fintype.sum_sigma]
               apply Finset.sum_congr rfl
               intro b _
               exact (sum_over tag wt (p,b)).symm
       _ = 2*N := by simp [same,two_mul]

variable {L:Type} [Fintype L] {Port Face:L→Type} [∀l,Fintype (Face l)]
variable (at_:∀l,Face l→Port l) (degree:∀l,Face l→ℕ) (sheets:L→ℕ) (d:((l:L)×Port l)→ℕ)
abbrev Copies:=(l:L) × Fin (copies sheets l) × Face l
def liftedPort (j:Copies (Face:=Face) sheets):(l:L)×Port l:=⟨j.1,at_ j.1 j.2.2⟩
def liftedDegree (j:Copies (Face:=Face) sheets):ℕ:=d (liftedPort at_ sheets j)*degree j.1 j.2.2

def copyFiber (l:L) (p:Port l): Ends (liftedPort at_ sheets) ⟨l,p⟩≃Fin (copies sheets l) × Ends (at_ l) p where
  toFun:=by
    rintro ⟨⟨u,b,j⟩,eq⟩
    obtain rfl:u=l:=congrArg Sigma.fst eq
    exact ⟨b,⟨j,eq_of_heq (Sigma.mk.inj eq).2⟩⟩
  invFun z:=⟨⟨l,z.1,z.2.val⟩,congrArg (Sigma.mk l) z.2.property⟩
  left_inv:=by rintro ⟨⟨u,b,j⟩,eq⟩; obtain rfl:u=l:=congrArg Sigma.fst eq; rfl
  right_inv _:=rfl

theorem replicated_mass (per:∀l p,total (at_ l) (degree l) p=2*sheets l) (l:L) (p:Port l):
    total (liftedPort at_ sheets) (liftedDegree at_ degree sheets d) ⟨l,p⟩=(2*∏l,sheets l)*d ⟨l,p⟩:=by
  classical
  let e:=copyFiber at_ sheets l p
  rw [sum_over]
  calc _ = ∑s:Fin (copies sheets l) × Ends (at_ l) p,d ⟨l,p⟩*degree l s.2.val := by
               apply Fintype.sum_equiv e
               rintro ⟨⟨u,b,j⟩,eq⟩
               have lu:u=l:=congrArg Sigma.fst eq
               subst u
               change d (liftedPort at_ sheets ⟨l,b,j⟩)*degree l j=_
               rw [eq]; rfl
       _ = copies sheets l*(d ⟨l,p⟩*(2*sheets l)) := by
               rw [Fintype.sum_prod_type]
               simp only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
               rw [←per l p,sum_over (at_ l) (degree l) p]; ac_rfl
       _ = _ := by
               have equality:copies sheets l*sheets l=∏i,sheets i:=Nat.div_mul_cancel (Finset.dvd_prod_of_mem sheets (Finset.mem_univ l))
               rw [←equality]; ac_rfl

#print axioms replicated_mass
end WellNestedWordProblem.SurfaceGraph.Seam
