import WNGraphPairSurvivorObstruction

namespace WellNestedWordProblem.GraphPair.Whitehead
open Function WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {I E:Type} [DecidableEq E]

def beforeAt (w:Multiword I E) (t:Tag w):Direction E:=opposite (cyclicDir w ((cyclicNext w).symm t))

def allTurns (w:Multiword I E) (x y:Direction E):Prop:=
  ∃t:Tag w,(beforeAt w t,cyclicDir w t)=(x,y)

omit [DecidableEq E] in
theorem uncut_all {w:Multiword I E} (good:∀q,ConnectedAfter w q):Splice.Uncut (allTurns w):=by
  intro q c keeps d e dq eq
  have each (p:Direction E) (pq:p≠q):c p=c (opposite q):=by
    by_contra ne
    obtain ⟨i,z,mem,l,r,clash⟩:=good q c ⟨p,pq,ne⟩
    obtain ⟨t,tag⟩:=(tag_flags w z).mp ⟨i,mem⟩
    exact clash (keeps z.1 z.2 l r ⟨t,tag⟩)
  exact (each d dq).trans (each e eq).symm

omit [DecidableEq E] in
theorem connected_without_one [Nontrivial E] {w:Multiword I E} (uncut:Splice.Uncut (allTurns w))
    (miss:Tag w) (c:Direction E→Bool)
    (keeps:∀t:Tag w,t≠miss → c (beforeAt w t)=c (cyclicDir w t)):
    ∀a b,c a=c b:=by
  let l:=beforeAt w miss
  let r:=cyclicDir w miss
  have avoid (q:Direction E) (end_:q=l ∨ q=r):∀a b,a≠q→b≠q→c a=c b:=by
    apply uncut q c
    rintro a b aq bq ⟨t,eq⟩
    obtain ⟨hl,hr⟩:=Prod.mk.inj eq
    subst a;subst b
    by_cases same:t=miss
    · subst t; rcases end_ with rfl|rfl
      · exact (aq rfl).elim
      · exact (bq rfl).elim
    · exact keeps t same
  have lx:=avoid l (Or.inl rfl)
  have rx:=avoid r (Or.inr rfl)
  by_cases lr:l=r
  · apply connected_of_uncut uncut c
    rintro a b ⟨t,h⟩
    obtain ⟨hl,hr⟩:=Prod.mk.inj h
    subst a;subst b
    by_cases eq:t=miss
    · subst t; exact congrArg c lr
    · exact keeps t eq
  obtain ⟨i,ni⟩:=exists_ne l.1
  let o:Direction E:=(i,!r.2)
  have ol:o≠l:=fun h=>ni (congrArg Prod.fst h)
  have or_:o≠r:=by intro h;have bad:=congrArg Prod.snd h;cases k:r.2 <;> simp [o,k] at bad
  have toO (x:Direction E):c x=c o:=by
    by_cases h:x=l
    · subst x;exact rx l o lr or_
    · exact lx x o h ol
  exact fun a b=>(toO a).trans (toO b).symm

namespace TreeRay

theorem agree_of_vertex {r s:TreeRay E} {n k:ℕ} (eq:vertex r n=vertex s k):
    n=k ∧ agree n r s:=by
  have nk:n=k:=by simpa only [radius] using congrArg FreeGroup.norm eq
  subst k
  refine ⟨rfl,?_⟩
  intro i hi
  have words:prefixWord r n=prefixWord s n:=by simpa only [vertex_word] using congrArg FreeGroup.toWord eq
  have letters:=congrArg (fun z:List (Direction E)=>z[i]?) words
  simpa [prefixWord,hi] using letters

variable {T:Type} (next:Equiv.Perm T) (dir:T→Direction E) (imm:LoopCover.Immersed next dir)

def onBaseLine (t:T) (x:FreeGroup E) (u:T):Prop:=
  (∃k,x=vertex (positive next dir imm t) k ∧ u=next^[k] t) ∨
  (∃k,x=vertex (negative next dir imm t) k ∧ u=next.symm^[k] t)

theorem origin_tag (t u:T) (r:TreeRay E) (h:onBaseLine next dir imm t (vertex r 0) u):u=t:=by
  rcases h with ⟨k,p,rfl⟩|⟨k,p,rfl⟩ <;>
    obtain rfl:0=k:=(agree_of_vertex p).1 <;> rfl

/-- With the basepoint on the exceptional axis, at every non-root
vertex at least one of the two exceptional directions points back.
Deleting the whole line therefore deletes no forward turn there. -/
theorem behind (t u:T) (r:TreeRay E) (n:ℕ) (h:onBaseLine next dir imm t (vertex r (n+1)) u)
    (back:forward r (n+1) (opposite (dir (next.symm u)))) (out:forward r (n+1) (dir u)):False:=by
  rcases h with ⟨k,eq,rfl⟩|⟨k,eq,rfl⟩
  · obtain ⟨nk,letters⟩:=agree_of_vertex eq
    subst k
    have last:=letters n (by omega)
    apply back n rfl
    rw [iterate_succ_apply',Equiv.symm_apply_apply,last]
    rfl
  · obtain ⟨nk,letters⟩:=agree_of_vertex eq
    subst k
    have last:=letters n (by omega)
    apply out n rfl
    rw [last]
    exact (opposite_twice _).symm

end TreeRay
#print axioms connected_without_one
#print axioms TreeRay.behind
end WellNestedWordProblem.GraphPair.Whitehead
