import WNGraphPairTreeFlagActions
import WNGraphPairOrbitFibers

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane WNPlane.FreeFactors Function
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} (a:Action G V t)
def endOf (e:Upper t) (b:Bool):V:=if b then e.val else t.parent e.val

theorem moved_incidence (e:Upper t) (g:G) (b:Bool):
    incident t (moveEdge a g e) (a.act g (endOf e b)):=by
  have old:endOf e b=e.val ∨ endOf e b=t.parent e.val:=by cases b <;> simp [endOf]
  exact (move_incident a g old).imp Eq.symm Eq.symm

theorem original_end (e:Upper t) (g:G) (v:V) (h:incident t (moveEdge a g e) v):
    ∃b:Bool,a.act g (endOf e b)=v:=by
  rcases moveEdge_spec a g e with ⟨left,right⟩|⟨right,left⟩ <;> rcases h with h|h
  · exact ⟨true,left.symm.trans h⟩
  · exact ⟨false,right.symm.trans h⟩
  · exact ⟨false,right.symm.trans h⟩
  · exact ⟨true,left.symm.trans h⟩

/-- At most two local flag orbits above each global unoriented edge
orbit. No bound on the valence of the actual Bass--Serre tree is needed. -/
theorem finite_tree_star (v:V) (finite:FiniteEdgeOrbits a):
    let _:=flagAction a v
    Finite (MulAction.orbitRel.Quotient (Fix a v) {e:Upper t // incident t e v}):=by
  classical
  let _:=flagAction a v
  obtain ⟨es,all⟩:=finite
  let R (q:Fin es.length×Bool):Prop:=∃g:G,a.act g (endOf (es.get q.1) q.2)=v
  let Ids:={q:Fin es.length×Bool // R q}
  let k (q:Ids):G:=q.property.choose
  have loc (q:Ids):a.act (k q) (endOf (es.get q.val.1) q.val.2)=v:=q.property.choose_spec
  let U:={e:Upper t // incident t e v}
  let o (q:Ids):U:=⟨moveEdge a (k q) (es.get q.val.1),loc q ▸ moved_incidence a _ (k q) q.val.2⟩
  let idx (q:Ids):MulAction.orbitRel.Quotient (Fix a v) U:=Quotient.mk _ (o q)
  apply Finite.of_surjective idx
  intro i
  induction i using Quotient.inductionOn with | _ e=>
    obtain ⟨f,hf,g,hit⟩:=all e.val
    obtain ⟨n,hn⟩:=List.mem_iff_get.mp hf
    obtain ⟨b,hb⟩:=original_end a f g v (hit ▸ e.property)
    let q:Ids:=⟨(n,b),g,by change a.act g (endOf (es.get n) b)=v;rw [hn];exact hb⟩
    let u:=g*(k q)⁻¹
    have fixed:a.act u v=v:=by
      calc
        a.act u v=a.act u (a.act (k q) (endOf (es.get n) b)):=congrArg (a.act u) (loc q).symm
        _=a.act (u*k q) (endOf (es.get n) b):=(a.mul ..).symm
        _=v:=by rw [show u*k q=g by dsimp [u];group,hn];exact hb
    have step:moveEdge a u (o q).val=e.val:=by
      change moveEdge a (g*(k q)⁻¹) (moveEdge a (k q) (es.get n))=_
      rw [←moveEdge_mul]
      change moveEdge a (g*(k q)⁻¹*k q) (es.get n)=_
      rw [show g*(k q)⁻¹*k q=g by group,hn,hit]
    refine ⟨q,Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ?_))⟩
    have eq:(⟨u,fixed⟩:Fix a v)•o q=e:=Subtype.ext step
    exact ⟨(⟨u,fixed⟩:Fix a v)⁻¹,by rw [←eq,inv_smul_smul]⟩

#print axioms finite_tree_star
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
