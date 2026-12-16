import WNGraphPairStarCharts
import WNGraphPairStarMarking

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open Function
variable {I E B H U:Type} [Group H] [Fintype I] [Nonempty I] [Fintype E] [DecidableEq E] [Nontrivial E]
variable [DecidableEq B] [Finite B] [MulAction H U]

/-- Construct a minimal Whitehead chart from an abstract marked free
vertex. Changing basis and choosing cyclically reduced rows also changes
the incidence representatives by the appropriate conjugators. -/
theorem minimized_star (label:U→FreeGroup B) (u:H≃*FreeGroup E) (a:I→H)
    (nontrivial:∀i,a i≠1) (w:Multiword I E) (word:∀i,eval (w i)=u (a i))
    (irreducible:¬HasFreeSplitting w) (ρ:H→*FreeGroup B) (inj:Injective ρ) (g:FreeGroup B) (o:I→U)
    (stab:∀i,MulAction.stabilizer H (o i)=Subgroup.zpowers (a i))
    (apart:∀i j (x y:H),x•o i=y•o j→i=j) (onto:∀p:U,∃(i:I)(y:H),y•o i=p)
    (reads:∀i (y:H),
      let k:=(g*ρ y)*ρ (a i)*(g*ρ y)⁻¹
      label (y•o i)=k ∨ (label (y•o i))⁻¹=k):FreeStar label:=by
  classical
  obtain ⟨v,rep,min⟩:=minimize w
  have ns:¬HasFreeSplitting v:=fun split=>irreducible (represented_split rep split)
  obtain ⟨φ,row⟩:=rep
  choose d hd using row
  let ψ:=u.trans φ
  let h (i:I):H:=ψ.symm (d i)
  let z (i:I):H:=(h i)⁻¹*a i*h i
  have rowVal (i:I):eval (v i)=ψ (z i):=by
    rw [hd,word]
    simp [z,h,ψ]
  have live (i:I):0<(v i).length:=by
    by_contra! zero
    have empty:v i=[]:=List.length_eq_zero_iff.mp (Nat.le_zero.mp zero)
    have one:ψ (z i)=ψ 1:=by rw [←rowVal,empty];simp [eval]
    have val:z i=1:=ψ.injective one
    have eq:=congrArg (fun k:H=>h i*k*(h i)⁻¹) val
    exact nontrivial i (by simpa [z,mul_assoc] using eq)
  let o' (i:I):U:=(h i)⁻¹•o i
  let inst:=MulAction.compHom U ψ.symm.toMonoidHom
  let f:=ρ.comp ψ.symm.toMonoidHom
  refine ⟨I,E,inferInstance,inferInstance,inferInstance,inferInstance,inst,v,min,ns,live,
    ⟨TreeRay.baseTag v live (Classical.choice ‹Nonempty I›)⟩,f,inj.comp ψ.symm.injective,g,o',?_,?_,?_,?_⟩
  · intro i
    rw [rowVal]
    exact change_act ψ (o' i) (z i) (moving_stabilizer (o i) (a i) (h i) (stab i))
  · intro i j x y eq
    change ψ.symm x•((h i)⁻¹•o i)=ψ.symm y•((h j)⁻¹•o j) at eq
    rw [←mul_smul,←mul_smul] at eq
    exact apart i j _ _ eq
  · intro p
    obtain ⟨i,y,eq⟩:=onto p
    refine ⟨i,ψ (y*h i),?_⟩
    change ψ.symm (ψ (y*h i))•((h i)⁻¹•o i)=p
    simpa [←mul_smul] using eq
  · intro i x
    change label (ψ.symm x•((h i)⁻¹•o i))=_ ∨ (label (ψ.symm x•((h i)⁻¹•o i)))⁻¹=_
    rw [←mul_smul,rowVal]
    simpa [f,z,mul_assoc] using reads i (ψ.symm x*(h i)⁻¹)

#print axioms minimized_star
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
