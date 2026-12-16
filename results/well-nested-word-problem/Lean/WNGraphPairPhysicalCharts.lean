import WNGraphPairIrreduciblePieces

namespace WellNestedWordProblem.GraphPair.LocalPiece
variable {T E:Type} {next:Equiv.Perm T} {dir:T→Direction E}
abbrev Physical := LocalPiece (turnGerm next dir)
variable (P:Physical (next:=next) (dir:=dir))

abbrev endpoint (t:T) (h:t∈P.used) (b:Bool):=P.owner ⟨(t,b),h⟩
def Adjacent (u v:P.V):Prop:=∃t:T,∃h:t∈P.used,P.endpoint t h true=u ∧ P.endpoint t h false=v
abbrev Component:=Quot P.Adjacent
def component (u:P.V):P.Component:=Quot.mk _ u

/-- The usual incidence conditions on the physical split Whitehead
graph. The deletion test is applied separately in each component. -/
structure Uncut : Prop where
  distinct : ∀t h,P.endpoint t h false≠P.endpoint t h true
  degree : ∀v:P.V,∃f g:Active P.used,f≠g ∧ P.owner f=v ∧ P.owner g=v
  delete : ∀(q:P.V) (color:P.V→Bool) (u v:P.V),
    P.component u=P.component q → P.component v=P.component q → u≠q → v≠q → color u≠color v →
    ∃t,∃h:t∈P.used,P.component (P.endpoint t h true)=P.component q ∧
      P.endpoint t h false≠q ∧ P.endpoint t h true≠q ∧ color (P.endpoint t h false)≠color (P.endpoint t h true)

/-- The code has exactly the same set of turn labels. The vertex
identification remembers the two flags of every individual turn. -/
structure Chart where
  labels : Flag T→Flag T
  valid : ValidCode (turnGerm next dir) (P.used,labels)
  coord : P.V≃CodeVertex (P.used,labels)
  commutes : ∀f:Active P.used,coord (P.owner f)=codeOwner valid f

noncomputable def chart:P.Chart:=by
  classical
  let h:=encode_piece _ P
  exact ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.choose,h.choose_spec.choose_spec.choose_spec.1⟩

namespace Chart
variable {P} (C:P.Chart)
abbrev piece : Piece next dir:=⟨(P.used,C.labels),C.valid⟩

theorem endpoints (t:T) (h:t∈P.used) (b:Bool): C.coord (P.endpoint t h b)=C.piece.atTurn t h b:=C.commutes _

noncomputable def components:P.Component≃Piece.Sites C.piece where
  toFun:=Quot.lift (fun v=>Piece.site C.piece (C.coord v)) (by
    rintro u v ⟨t,h,rfl,rfl⟩
    rw [C.endpoints,C.endpoints];exact Piece.turn_site ..)
  invFun:=Quot.lift (fun v=>P.component (C.coord.symm v)) (by
    rintro u v ⟨t,h,rfl,rfl⟩
    change P.component (C.coord.symm (C.piece.atTurn t h true))=P.component (C.coord.symm (C.piece.atTurn t h false))
    rw [←C.endpoints,←C.endpoints,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact Quot.sound ⟨t,h,rfl,rfl⟩)
  left_inv:=by rintro ⟨v⟩;exact congrArg P.component (C.coord.symm_apply_apply v)
  right_inv:=by rintro ⟨v⟩;exact congrArg (Piece.site C.piece) (C.coord.apply_symm_apply v)

theorem irreducible (h:P.Uncut):Piece.Irreducible C.piece:=by
  constructor
  · intro t ht
    rw [←C.endpoints,←C.endpoints]
    exact fun eq=>h.distinct t ht (C.coord.injective eq)
  · intro v
    obtain ⟨f,g,fg,fa,ga⟩:=h.degree (C.coord.symm v)
    exact ⟨f,g,fg,(C.commutes f).symm.trans ((congrArg C.coord fa).trans (C.coord.apply_symm_apply v)),
      (C.commutes g).symm.trans ((congrArg C.coord ga).trans (C.coord.apply_symm_apply v))⟩
  · intro q color u v uq vq un vn uv
    obtain ⟨q,rfl⟩:=C.coord.surjective q
    obtain ⟨u,rfl⟩:=C.coord.surjective u
    obtain ⟨v,rfl⟩:=C.coord.surjective v
    obtain ⟨t,ht,site,l,r,col⟩:=h.delete q (color ∘ C.coord) u v (C.components.injective uq)
      (C.components.injective vq) (fun eq=>un (congrArg C.coord eq)) (fun eq=>vn (congrArg C.coord eq)) uv
    refine ⟨t,ht,?_,?_,?_,?_⟩
    · rw [←C.endpoints];exact congrArg C.components site
    · rw [←C.endpoints];exact fun eq=>l (C.coord.injective eq)
    · rw [←C.endpoints];exact fun eq=>r (C.coord.injective eq)
    · rwa [←C.endpoints,←C.endpoints]

theorem same_owner (f g:Active P.used):block C.piece f.val=block C.piece g.val ↔ P.owner f=P.owner g:=by
  constructor
  · intro h
    apply C.coord.injective
    rw [C.commutes,C.commutes]
    exact Subtype.ext h
  · intro h
    exact congrArg Subtype.val ((C.commutes f).symm.trans ((congrArg C.coord h).trans (C.commutes g)))

end Chart
#print axioms Chart.irreducible
#print axioms Chart.same_owner
end WellNestedWordProblem.GraphPair.LocalPiece
