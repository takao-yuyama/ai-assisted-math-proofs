import WellNestedWordProblem.RelativeSurfaceMaps.CountMiddleGraph

namespace WellNestedWordProblem.GraphPair.Whitehead.Displayed
variable {U S A T E:Type}

noncomputable def indicator (p:U→Prop) [DecidablePred p]:
    (Σu:U,Fin (if p u then 1 else 0))≃{u:U // p u} where
  toFun z:=⟨z.1,by by_contra no;have sz:=z.2.isLt;simp [no] at sz⟩
  invFun z:=⟨z.val,⟨0,by simp [z.property]⟩⟩
  left_inv:=by
    rintro ⟨u,⟨n,h⟩⟩
    by_cases hu:p u
    · have zero:n=0:=by simpa [hu] using h
      subst n;rfl
    · simp [hu] at h
  right_inv:=fun z=>Subtype.ext rfl

def doubleSubtype (p q:U→Prop):{u:U // p u∧q u}≃{u:{u:U //p u}//q u.val} where
  toFun x:=⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x:=⟨x.val.val,x.val.property,x.property⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl

variable (B:Pattern S A E T) (f:U→S)
abbrev SocketAt (e:E) (b:Bool):={u:U // Socket B.used B.next B.dir (B.core (f u)) (e,b)}
abbrev MarkAt (t:T):={u:U // t∈B.used (B.core (f u))}

noncomputable def localPorts (e:E) (b:Bool) (j:A×A):
    (Σu:U,Fin (B.multiplicity b (f u) (e,j)))≃{u:SocketAt B f e b // j=B.pair (f u.val) e b}:=by
  classical
  exact (indicator (fun u=>Socket B.used B.next B.dir (B.core (f u)) (e,b) ∧ j=B.pair (f u) e b)).trans (doubleSubtype _ _)

noncomputable def localTurns (t:T):(Σu:U,Fin (B.table.turns (f u) t))≃MarkAt B f t:=by
  classical
  exact indicator _

theorem matching (across:∀e,SocketAt B f e true≃SocketAt B f e false)
    (same:∀e (u:SocketAt B f e true),B.pair (f u.val) e true=B.pair (f ((across e) u).val) e false):
    ∀i,Nonempty ((Σu:U,Fin (B.table.outgoing (f u) i))≃(Σu:U,Fin (B.table.incoming (f u) i))):=by
  rintro ⟨e,j⟩
  let cut:{u:SocketAt B f e true // j=B.pair (f u.val) e true} ≃
      {u:SocketAt B f e false // j=B.pair (f u.val) e false}:=
    (across e).subtypeEquiv (fun u=>by rw [same e u])
  exact ⟨(localPorts B f e true j).trans (cut.trans (localPorts B f e false j).symm)⟩

variable {I:Type} [Fintype I] [Fintype E] {w:Multiword I E} [Finite U]

/-- Only the two actual end sockets and their recorded neighbouring
piece types are needed. The gluing, multiplicities, and uniformity
equations for the maximum are then constructed. -/
theorem compare_sockets (M:FoldedMaximum w) (star:U→IrredStars w) (d:ℕ) (positive:0<d)
    (across:∀e,SocketAt (system w).ordinary star e true ≃ SocketAt (system w).ordinary star e false)
    (same:∀e (u:SocketAt (system w).ordinary star e true),
      (system w).ordinary.pair (star u.val) e true=(system w).ordinary.pair (star ((across e) u).val) e false)
    (sheets:∀t,Nat.card (MarkAt (system w).ordinary star t)=d):
    ((Nat.card (Σu:U,(system w).PositiveGerms (star u)):ℚ)-Nat.card U)/d≤
      ((Nat.card ((system w).MiddleEdge M.count):ℚ)-Nat.card (Vertices M.count))/M.degree:=
  compare_folded star M d positive (matching _ _ across same) (fun t=>(Nat.card_congr (localTurns _ _ t)).trans (sheets t))

#print axioms compare_sockets
end WellNestedWordProblem.GraphPair.Whitehead.Displayed
