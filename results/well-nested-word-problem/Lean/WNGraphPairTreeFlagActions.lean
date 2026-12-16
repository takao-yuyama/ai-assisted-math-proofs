import WNBassGeometricPorts
import WNGraphPairCrossingForest

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} (a:Action G V t)

noncomputable def edgeAction:MulAction G (Upper t) where
  smul:=moveEdge a
  one_smul:=moveEdge_one a
  mul_smul:=moveEdge_mul a

theorem move_fixed (no:NoInversion a) (e:Upper t) (g:G):
    moveEdge a g e=e ↔ a.act g e.val=e.val ∧ a.act g (t.parent e.val)=t.parent e.val:=by
  constructor
  · intro h
    have q:=moveEdge_spec a g e
    rw [h] at q
    rcases q with ⟨h,k⟩|⟨h,k⟩
    · exact ⟨h.symm,k.symm⟩
    · exact (no g e.val (t.parent e.val) (Or.inl ⟨e.property,rfl⟩) k.symm h.symm).elim
  · rintro ⟨h,k⟩
    have q:=moveEdge_spec a g e
    rw [h,k] at q
    exact ends_unique t q (Or.inl ⟨rfl,rfl⟩)

noncomputable def flagAction (v:V):MulAction (Fix a v) {e:Upper t // incident t e v} where
  smul g e:=⟨moveEdge a (g:G) e.val,by
    have q:=move_incident a (g:G) (e.property.imp Eq.symm Eq.symm)
    rw [show a.act g v=v from g.property] at q
    exact q.imp Eq.symm Eq.symm⟩
  one_smul e:=Subtype.ext (moveEdge_one a e.val)
  mul_smul x y e:=Subtype.ext (moveEdge_mul a (x:G) (y:G) e.val)

theorem flag_stabilizer (no:NoInversion a) (v:V) (e:{e:Upper t // incident t e v}):
    let _:=flagAction a v
    let _:=edgeAction a
    (MulAction.stabilizer (Fix a v) e).map (Fix a v).subtype=MulAction.stabilizer G e.val:=by
  dsimp only
  ext g
  constructor
  · rintro ⟨h,fixed,rfl⟩
    change moveEdge a (h:G) e.val=e.val
    exact congrArg Subtype.val (show (flagAction a v).smul h e=e from fixed)
  · intro fixed
    change moveEdge a g e.val=e.val at fixed
    have ends:=(move_fixed a no _ _).mp fixed
    have point:a.act g v=v:=by rcases e.property with eq|eq;rw [←eq];exact ends.1;rw [←eq];exact ends.2
    exact ⟨⟨g,point⟩,Subtype.ext fixed,rfl⟩

#print axioms move_fixed
#print axioms flag_stabilizer
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
