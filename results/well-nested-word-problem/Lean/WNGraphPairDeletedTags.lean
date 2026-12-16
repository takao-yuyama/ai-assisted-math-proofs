import WNGraphPairCyclicTags
import WNGraphPairSpliceConnectivity

namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E I:Type}

theorem turn_bijection (w:Multiword I E):
    ∃f:TurnIndex w≃Tag w,∀u,endpoints w u=
      (opposite (cyclicDir w ((cyclicNext w).symm (f u))),cyclicDir w (f u)):=by
  classical
  choose e read using fun i:I=>cyclic_turn_indices (w i)
  let h:TurnIndex w≃Tag w:=Equiv.sigmaCongrRight e
  refine ⟨h.trans (cyclicNext w),?_⟩
  rintro ⟨i,k⟩
  change endpoints w ⟨i,k⟩=(opposite (cyclicDir w ((cyclicNext w).symm (cyclicNext w (h ⟨i,k⟩)))),
    cyclicDir w (cyclicNext w (h ⟨i,k⟩)))
  rw [Equiv.symm_apply_apply]
  exact read i k

def survivingTurns (w:Multiword I E) (deleted:Tag w) (x y:Direction E):Prop:=
    ∃t:Tag w,t≠deleted ∧ (opposite (cyclicDir w ((cyclicNext w).symm t)),cyclicDir w t)=(x,y)

theorem uncut_surviving [Fintype I] [DecidableEq E] [Nontrivial E] {w:Multiword I E}
    (min:Minimal w) (unsplit:¬HasFreeSplitting w) (na:¬RelativeAmalgam w) (nh:¬RelativeHNN w)
    (np:¬PantsRows w) (deleted:Tag w):Splice.Uncut (survivingTurns w deleted):=by
  obtain ⟨f,spec⟩:=turn_bijection w
  intro q c col x y ax ay
  apply uncut_without_turn min unsplit na nh np (f.symm deleted) q c _ x y ax ay
  intro u v uq vq h
  obtain ⟨s,ne,edge⟩:=h
  exact col u v uq vq ⟨f s,fun e=>ne (f.apply_eq_iff_eq_symm_apply.mp e),(spec s).symm.trans edge⟩

theorem connected_of_uncut [Nontrivial E] {R:Direction E→Direction E→Prop} (uncut:Splice.Uncut R)
    (c:Direction E→Bool) (good:∀x y,R x y → c x=c y) (x y:Direction E):c x=c y:=by
  obtain ⟨a,ne⟩:=exists_ne x.1
  let q:Direction E:=(a,!y.2)
  apply uncut q c (fun i j _ _ h=>good i j h) x y
  · exact fun h=>ne (congrArg Prod.fst h).symm
  · intro h
    have e:y.2= !y.2:=congrArg Prod.snd h
    cases k:y.2 <;> simp [k] at e

#print axioms uncut_surviving
end WellNestedWordProblem.GraphPair.Whitehead
