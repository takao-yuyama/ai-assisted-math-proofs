import WNBassOppositePorts
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)
abbrev AllPorts:=(o:Orbit a)×Ports d o
noncomputable def mate (p:AllPorts d):AllPorts d:=⟨far d p.1 p.2,opposite d p.1 p.2⟩
theorem involution (p:AllPorts d):mate d (mate d p)=p:=by
  rcases p with ⟨o,⟨q,h⟩|⟨q,h⟩⟩ <;> subst o <;> rfl

noncomputable def tags : AllPorts d≃EdgeClass a × Bool where
  toFun p:=tag d p.1 p.2
  invFun
    | (q,true)=>⟨orbitOf a (representative d q).src,.inl ⟨q,rfl⟩⟩
    | (q,false)=>⟨orbitOf a (representative d q).dst,.inr ⟨q,rfl⟩⟩
  left_inv:=by rintro ⟨o,⟨q,h⟩|⟨q,h⟩⟩ <;> subst o <;> rfl
  right_inv:=by rintro ⟨q,b⟩; cases b <;> rfl

variable (side:Orbit a→Bool) (alternate:∀o (i:Ports d o),side (far d o i) = !(side o))
abbrev OldEnd:={p:AllPorts d // side p.1=true}
abbrev CircleEnd:={p:AllPorts d // side p.1=false}
noncomputable def crossing : OldEnd d side≃CircleEnd d side where
  toFun p:=⟨mate d p.val,by change side (far d p.val.1 p.val.2)=false; rw [alternate,p.property]; rfl⟩
  invFun p:=⟨mate d p.val,by change side (far d p.val.1 p.val.2)=true; rw [alternate,p.property]; rfl⟩
  left_inv p:=Subtype.ext (involution d p.val)
  right_inv p:=Subtype.ext (involution d p.val)

theorem finite_ends (fin:MullerSchupp.GroupTreeSubdivision.FiniteEdgeOrbits a):Finite (AllPorts d):=by
  let _ := finite_edge_classes fin
  exact Finite.of_injective (tags d) (tags d).injective

#print axioms crossing
#print axioms finite_ends
end WellNestedWordProblem.BassSerre.CyclicVertex
