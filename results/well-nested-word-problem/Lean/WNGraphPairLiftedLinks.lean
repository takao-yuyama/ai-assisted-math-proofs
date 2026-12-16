import WNGraphPairActualGerms
namespace WellNestedWordProblem.GraphPair.SplitPattern
variable {S E T:Type} (B:SplitPattern S E T)

def rawTurn {x:S→ℕ} {t:T} (u:B.ordinary.Occupied x t) (side:Bool) : B.Raw x :=
  ⟨u.val,(B.core u.val.1).atTurn t u.property side⟩

noncomputable def turnDart {x:S→ℕ} (g:Gluing B.ordinary.table x) {t:T} (u:B.ordinary.Occupied x t) (side:Bool) :
    B.Edge x ⊕ B.Edge x := (B.rawGerms g).symm (B.rawTurn u side)

theorem turn_at_vertex {x:S→ℕ} (g:Gluing B.ordinary.table x) {t:T} (u:B.ordinary.Occupied x t) (b:Bool) :
    B.incident g (B.turnDart g u b)=B.turnVertex u := by
  rw [←B.raw_incident,turnDart,Equiv.apply_symm_apply]
  cases b
  · exact congrArg (fun q=>(⟨u.val,q⟩:B.V x)) (Piece.turn_site _ t u.property).symm
  · rfl

private theorem across_flag {x:S→ℕ} (g:Gluing B.ordinary.table x) {e:E} (v:B.ordinary.Sockets x e true)
    (f:Flag T) (hf:active (B.core v.val.1) f) (dir:turnGerm B.next B.dir f=(e,true)) :
    ∃h:B.Edge x,h.1=e ∧ B.rawGerms g (.inl h)=⟨v.val,codeOwner (B.core v.val.1).property ⟨f,hf⟩⟩ ∧
      B.rawGerms g (.inr h)=⟨((B.ordinary.across g e) v).val,
        codeOwner (B.core _).property ⟨cross B.next f,((B.rejoin g e v).hits f dir).mp hf⟩⟩ := by
  let m:=B.rejoin g e v
  let k:BlockMatch.Blocks (B.core v.val.1) (e,true):=⟨codeOwner (B.core _).property ⟨f,hf⟩,
    ((B.core _).property f hf).2.2.trans dir⟩
  refine ⟨⟨e,v,k⟩,rfl,rfl,?_⟩
  apply congrArg (fun q=>(⟨((B.ordinary.across g e) v).val,q⟩:B.Raw x))
  exact Subtype.ext (m.blocks_on_flag f hf dir)

/-- The two germs adjacent to successive turns are opposite ends of
the *same* geometric edge, in either orientation. Thus the labelled
Whitehead graph reconstructed at a vertex uses its actual edge germs. -/
theorem consecutive {x:S→ℕ} (g:Gluing B.ordinary.table x) (t:T) (u:B.ordinary.Occupied x t) :
    (B.turnDart g u true).swap=B.turnDart g (B.ordinary.step g t u) false := by
  rcases hd:B.dir t with ⟨e,b⟩
  cases b with
  | true =>
    let v:B.ordinary.Sockets x e true:=⟨u.val,⟨t,Or.inl ⟨u.property,hd⟩⟩⟩
    obtain ⟨h,_,out,inc⟩:=B.across_flag g v (t,true) u.property hd
    have st:B.ordinary.step g t=B.ordinary.positiveStep g t e hd := by
      unfold Pattern.step
      split <;> rename_i j hj <;> have k:=hj.symm.trans hd <;> cases k
      rfl
    rw [st]; unfold turnDart
    rw [←show B.rawGerms g (.inl h)=B.rawTurn u true from out,
        ←show B.rawGerms g (.inr h)=B.rawTurn (B.ordinary.positiveStep g t e hd u) false from inc]
    simp
  | false =>
    let step:=B.ordinary.negativeStep g t e hd
    let u':=step u
    let v:B.ordinary.Sockets x e true:=⟨u'.val,⟨t,Or.inr ⟨u'.property,by change opposite (B.dir t)=(e,true); rw [hd]; rfl⟩⟩⟩
    let f:Flag T:=(B.next t,false)
    have gd:turnGerm B.next B.dir f=(e,true) := by simp [f,turnGerm,hd,opposite]
    obtain ⟨h,_,left,right⟩:=B.across_flag g v f u'.property gd
    have flag:cross B.next f=(t,true) := by simp [f,cross]
    have in':B.rawGerms g (.inl h)=B.rawTurn u' false:=left
    have out:B.rawGerms g (.inr h)=B.rawTurn (step.symm u') true:=by
      refine right.trans ?_
      apply congrArg (fun q=>(⟨((B.ordinary.across g e) v).val,q⟩:B.Raw x))
      exact congrArg (codeOwner _) (Subtype.ext flag)
    change B.rawGerms g (.inr h)=B.rawTurn (step.symm (step u)) true at out
    rw [Equiv.symm_apply_apply] at out
    have st:B.ordinary.step g t=step := by
      unfold Pattern.step
      split <;> rename_i j hj <;> have k:=hj.symm.trans hd <;> cases k
      rfl
    rw [st]; unfold turnDart
    change ((B.rawGerms g).symm (B.rawTurn u true)).swap=(B.rawGerms g).symm (B.rawTurn u' false)
    rw [←out,←in']; simp

end WellNestedWordProblem.GraphPair.SplitPattern
#print axioms WellNestedWordProblem.GraphPair.SplitPattern.consecutive
