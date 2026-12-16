import WNGraphPairWhiteheadLength
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E I:Type} [Fintype I]
abbrev Multiword (I E:Type) := I→List (Direction E)

def size (w:Multiword I E) : ℕ := ∑i,(w i).length

def Represents (w v:Multiword I E) := ∃φ:MulAut (FreeGroup E),∀i,∃g:FreeGroup E,eval (v i)=g⁻¹*φ (eval (w i))*g

omit [Fintype I] in
theorem Represents.refl (w:Multiword I E) : Represents w w :=
  ⟨MulEquiv.refl _,fun i=>⟨1,by simp⟩⟩

omit [Fintype I] in
theorem Represents.trans {w v t:Multiword I E} (h:Represents w v) (k:Represents v t) : Represents w t := by
  obtain ⟨φ,row⟩:=h
  obtain ⟨ψ,col⟩:=k
  refine ⟨φ.trans ψ,fun i=>?_⟩
  obtain ⟨b,hb⟩:=row i
  obtain ⟨c,hc⟩:=col i
  exact ⟨ψ b*c,by rw [hc,hb]; simp [mul_assoc]⟩

def Minimal (w:Multiword I E) := ∀v,Represents w v → size w≤size v

theorem minimize (w:Multiword I E) : ∃v,Represents w v ∧ Minimal v := by
  classical
  let P (n:Nat) := ∃v,Represents w v ∧ size v=n
  have ok:∃n,P n := ⟨_,w,.refl w,rfl⟩
  obtain ⟨v,hv,nv⟩:=Nat.find_spec ok
  exact ⟨v,hv,fun u hu=>nv ▸ Nat.find_min' ok ⟨u,hv.trans hu,rfl⟩⟩

variable [DecidableEq E]

/-- At a length-minimizing marking, every oriented Whitehead cut
separating a generator from its inverse has at least as many crossing
turns as the number of occurrences of that generator in the multiword. -/
theorem cut_bound {w:Multiword I E} (min:Minimal w) (s:Direction E→Bool) (a:Direction E)
    (yes:s a=true) (no:s (opposite a)=false) :
    ∑i,multiplicity a (w i)≤∑i,changes s (w i) := by
  let v:Multiword I E:=fun i=>cycled s a (w i)
  have h:=min v ⟨automorphism s a,fun i=>cycled_value s a yes no (w i)⟩
  have count : size v+(∑i,multiplicity a (w i))=size w+(∑i,changes s (w i)) := by
    unfold size; rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>cyclic_length s a (w i))
  omega

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.cut_bound
