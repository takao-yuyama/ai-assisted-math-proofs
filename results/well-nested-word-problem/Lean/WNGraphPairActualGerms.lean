import WNGraphPairIrreduciblePieces
namespace WellNestedWordProblem.GraphPair.SplitPattern
variable {S E T:Type} (B:SplitPattern S E T)

abbrev Raw (x:S→ℕ) := Σv:Vertices x,CodeVertex (B.core v.1).val
def rawLabel {x:S→ℕ} (q:B.Raw x) : Direction E := turnGerm B.next B.dir q.2.val
def rawSite {x:S→ℕ} (q:B.Raw x) : B.V x := ⟨q.1,Piece.site _ q.2⟩
abbrev DartsOver (x:S→ℕ) (b:Bool) := Σe:E,Σv:B.ordinary.Sockets x e b,BlockMatch.Blocks (B.core v.val.1) (e,b)

def signedBlocks (x:S→ℕ) (b:Bool) : B.DartsOver x b ≃ {q:B.Raw x // (B.rawLabel q).2=b} where
  toFun v:=⟨⟨v.2.1.val,v.2.2.val⟩,congrArg Prod.snd v.2.2.property⟩
  invFun q:=by
    let d:=B.rawLabel q.val
    have gd : turnGerm B.next B.dir q.val.2.val=(d.1,b) := Prod.ext rfl q.property
    let blk : BlockMatch.Blocks (B.core q.val.1.1) (d.1,b) := ⟨q.val.2,gd⟩
    exact ⟨d.1,⟨q.val.1,block_socket _ blk⟩,blk⟩
  right_inv := fun _=>rfl
  left_inv := by
    rintro ⟨e,⟨v,hv⟩,⟨q,hq⟩⟩
    change CodeVertex (B.core v.1).val at q
    obtain rfl : (turnGerm B.next B.dir q.val).1=e := congrArg Prod.fst hq
    rfl

noncomputable def reverseGerms {x:S→ℕ} (g:Gluing B.ordinary.table x) : B.Edge x ≃ B.DartsOver x false :=
  Equiv.sigmaCongrRight fun e=>Equiv.sigmaCongr (B.ordinary.across g e) (fun v=>(B.rejoin g e v).blocks)

/-- Both ends of every actual edge upstairs, counted as separate germs.
Their labels and the incident upstairs vertices are retained. -/
noncomputable def rawGerms {x:S→ℕ} (g:Gluing B.ordinary.table x) : B.Edge x ⊕ B.Edge x ≃ B.Raw x := by
  classical
  let p (q:B.Raw x) := (B.rawLabel q).2=true
  let neg : {q:B.Raw x // (B.rawLabel q).2=false} ≃ {q:B.Raw x // ¬p q} :=
    Equiv.subtypeEquivRight (fun _=>Bool.eq_false_iff)
  exact ((B.signedBlocks x true).sumCongr (((B.reverseGerms g).trans (B.signedBlocks x false)).trans neg)).trans (Equiv.sumCompl p)

theorem raw_initial {x:S→ℕ} (g:Gluing B.ordinary.table x) (e:B.Edge x) :
    B.rawSite (B.rawGerms g (.inl e))=B.initial e := by rfl

theorem raw_terminal {x:S→ℕ} (g:Gluing B.ordinary.table x) (e:B.Edge x) :
    B.rawSite (B.rawGerms g (.inr e))=B.terminal g e := by rfl

noncomputable def incident {x:S→ℕ} (g:Gluing B.ordinary.table x) : B.Edge x ⊕ B.Edge x→B.V x := Sum.elim B.initial (B.terminal g)

theorem raw_incident {x:S→ℕ} (g:Gluing B.ordinary.table x) (d:B.Edge x ⊕ B.Edge x) :
    B.rawSite (B.rawGerms g d)=B.incident g d := by cases d <;> rfl

/-- Actual edge germs at the vertex given by one Whitehead component
are exactly the vertices in that component of the chosen local piece. -/
noncomputable def linkGerms {x:S→ℕ} (g:Gluing B.ordinary.table x) (p:B.V x) :
    {d:B.Edge x ⊕ B.Edge x // B.incident g d=p} ≃ {q:B.Raw x // B.rawSite q=p} :=
  (B.rawGerms g).subtypeEquiv (fun d=>by rw [B.raw_incident])

end WellNestedWordProblem.GraphPair.SplitPattern
#print axioms WellNestedWordProblem.GraphPair.SplitPattern.linkGerms
