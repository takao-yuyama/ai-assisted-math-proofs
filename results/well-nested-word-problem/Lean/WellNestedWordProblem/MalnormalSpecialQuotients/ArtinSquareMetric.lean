import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWordMetric

/-! Two descending unit edges in the Artin word metric extend
to a square whose fourth corner is two levels closer to the root. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section
variable {L:Type} (E:L→L→Prop)
def Step (x y:Artin E):Prop:=∃d:L×Bool,y=x*letter E d

theorem optimal_of_length (w:Word L) (len:w.length=size E (eval E w)):Minimal E w:=by
  intro v eq
  rw [len,←eq]
  exact size_le E v

theorem step_symm {x y:Artin E} (h:Step E x y):Step E y x:=by
  obtain ⟨⟨a,s⟩,rfl⟩:=h
  exact ⟨(a,!s),by simp [signed_inv]⟩

theorem reversed_step_word (d:L×Bool) (x o:Artin E) (u:Word L) (ev:eval E u=(x*letter E d)⁻¹*o):
    eval E (d::u)=x⁻¹*o:=by rw [cons_eval,ev,mul_inv_rev];group

theorem neighbor_levels (o x y:Artin E) (xy:Step E x y):
    (wordMetric E).d x o+1=(wordMetric E).d y o ∨ (wordMetric E).d y o+1=(wordMetric E).d x o:=by
  obtain ⟨d,rfl⟩:=xy
  obtain ⟨w,ew,mw,len⟩:=geodesic_word E (x*letter E d) o
  have et:=reversed_step_word E d x o w ew
  rcases prepend_shortest (E:=E) d w mw with m|⟨u,move,mu⟩
  · right
    change _=size E (x⁻¹*o)
    rw [←et,size_eq E _ m,List.length_cons,len]
  · left
    have same:eval E u=x⁻¹*o:=by
      rw [←et,cons_eval,swaps_eval E move,cons_eval,signed_inv,mul_inv_cancel_left]
    change size E (x⁻¹*o)+1=_
    rw [←same,size_eq E _ mu,←len,swaps_length E move,List.length_cons]

theorem lower_corner (o x y z:Artin E) (xy:Step E x y) (xz:Step E x z) (ne:y≠z)
    (hy:(wordMetric E).d y o+1=(wordMetric E).d x o)
    (hz:(wordMetric E).d z o+1=(wordMetric E).d x o):
    ∃k,Step E y k ∧ Step E z k ∧ (wordMetric E).d k o+1=(wordMetric E).d y o:=by
  obtain ⟨⟨a,s⟩,rfl⟩:=xy
  obtain ⟨⟨b,t⟩,rfl⟩:=xz
  obtain ⟨u,eu,mu,lu⟩:=geodesic_word E (x*letter E (a,s)) o
  obtain ⟨v,ev,mv,lv⟩:=geodesic_word E (x*letter E (b,t)) o
  have e₁:=reversed_step_word E (a,s) x o u eu
  have e₂:=reversed_step_word E (b,t) x o v ev
  have l₁:Minimal E ((a,s)::u):=optimal_of_length E _ (by rw [e₁,List.length_cons,lu];exact hy)
  have l₂:Minimal E ((b,t)::v):=optimal_of_length E _ (by rw [e₂,List.length_cons,lv];exact hz)
  rcases initial_diamond E a b s t u v l₁ l₂ (e₁.trans e₂.symm) with equal|⟨_,adj,w,move,_⟩
  · exact (ne (congrArg (fun d=>x*letter E d) equal)).elim
  let k:=x*letter E (a,s)*letter E (b,t)
  have ck:k=x*letter E (b,t)*letter E (a,s):=by dsimp [k];rw [mul_assoc,(commutes E a s t b adj).eq,←mul_assoc]
  refine ⟨k,⟨(b,t),rfl⟩,⟨(a,s),ck⟩,?_⟩
  have m:=swaps_minimal E move l₁
  have ew:eval E ((a,s)::(b,t)::w)=x⁻¹*o:=(swaps_eval E move).symm.trans e₁
  have current:k*eval E w=o:=by
    rw [show k=x*letter E (a,s)*letter E (b,t) from rfl,mul_assoc,mul_assoc]
    exact (congrArg (x*·) ew).trans (mul_inv_cancel_left ..)
  change size E (k⁻¹*o)+1=_
  have remove:k⁻¹*o=eval E w:=by rw [←current,inv_mul_cancel_left]
  rw [remove,size_eq E _ (tail_minimal E (tail_minimal E m)),←lu]
  simpa using (Nat.succ.inj (swaps_length E move)).symm

#print axioms lower_corner
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
