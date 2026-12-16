import WNSurfaceGraphSchreierTree
import WNSurfaceGraphCoveredSewing
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Spanning SimpleGraph
variable {I E:Type} {J:I→Type} (p:E×Bool ≃ (v:I)×J v)

def seamGraph : SimpleGraph I where
  Adj u v:=u≠v ∧ ∃e:E,(source p e=u ∧ target p e=v) ∨ (source p e=v ∧ target p e=u)
  symm := ⟨fun _ _ ⟨h,e,ok⟩=>⟨h.symm,e,ok.symm⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem together (e:E) : (seamGraph p).connectedComponentMk (source p e)=(seamGraph p).connectedComponentMk (target p e) := by
  by_cases eq:source p e=target p e
  · rw [eq]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (G:=seamGraph p) ⟨eq,e,Or.inl ⟨rfl,rfl⟩⟩

variable (c:(seamGraph p).ConnectedComponent)
abbrev EdgesOn := {e:E // source p e∈c.supp}
def localSrc (e:EdgesOn p c) : c := ⟨source p e.val,e.property⟩
def localDst (e:EdgesOn p c) : c := ⟨target p e.val,(together p e.val).symm.trans e.property⟩

def inside (e:EdgesOn p c) (b:Bool) : (v:c) × J v.val :=
  if b then ⟨localSrc p c e,(p (e.val,true)).snd⟩ else ⟨localDst p c e,(p (e.val,false)).snd⟩

def narrowed : EdgesOn p c×Bool ≃ (v:c) × J v.val where
  toFun u:=inside p c u.1 u.2
  invFun v:=by
    let q:=p.symm ⟨v.1.val,v.2⟩
    have eq:p q=⟨v.1.val,v.2⟩:=p.apply_symm_apply _
    have src:source p q.1∈c.supp := by
      have val: (p q).fst∈c.supp := (congrArg Sigma.fst eq).symm ▸ v.1.property
      rcases h:q with ⟨e,b⟩; rw [h] at val
      cases b with
      | true=>exact val
      | false=>exact (together p e).trans val
    exact (⟨q.1,src⟩,q.2)
  left_inv := by
    rintro ⟨e,b⟩
    apply Prod.ext
    · apply Subtype.ext
      cases b <;> change (p.symm (p _)).1=_ <;> rw [p.symm_apply_apply]
    · cases b <;> change (p.symm (p _)).2=_ <;> rw [p.symm_apply_apply]
  right_inv := by
    rintro ⟨v,j⟩
    let erase : ((v:c)×J v.val) → (i:I)×J i := fun s=>⟨s.1.val,s.2⟩
    have inj:Function.Injective erase := by
      rintro ⟨⟨u,h⟩,a⟩ ⟨⟨v,k⟩,b⟩ eq
      obtain rfl:u=v:=congrArg Sigma.fst eq
      exact congrArg (fun j:J u=>(⟨(⟨u,h⟩:c),j⟩:(v:c)×J v.val)) (eq_of_heq (Sigma.mk.inj eq).2)
    apply inj
    let q:=p.symm ⟨v.val,j⟩
    have stay (e:EdgesOn p c) (b:Bool) : erase (inside p c e b)=p (e.val,b) := by cases b <;> rfl
    rw [stay]
    exact p.apply_symm_apply _

theorem component_tree (root:c) : ∃t:Choice (source (narrowed p c)) (target (narrowed p c)),t.tree.root=root := by
  obtain ⟨T,sub,tree⟩:=c.connected_toSimpleGraph.exists_isTree_le
  let t:=WNPlane.TreeAction.rooted tree root
  have bond (v:c) (no:v≠t.root) : ∃e:EdgesOn p c,
      (localSrc p c e=t.parent v ∧ localDst p c e=v) ∨ (localSrc p c e=v ∧ localDst p c e=t.parent v) := by
    have adj:T.Adj (t.parent v) v := (WNPlane.TreeAction.parent_spec tree root v no).1.symm
    have raw:(seamGraph p).Adj (t.parent v).val v.val := sub adj
    obtain ⟨e,left|right⟩:=raw.2
    · exact ⟨⟨e,left.1.symm ▸ (t.parent v).property⟩,Or.inl ⟨Subtype.ext left.1,Subtype.ext left.2⟩⟩
    · exact ⟨⟨e,right.1.symm ▸ v.property⟩,Or.inr ⟨Subtype.ext right.1,Subtype.ext right.2⟩⟩
  exact ⟨⟨t,fun v h=>(bond v h).choose,fun v h=>(bond v h).choose_spec⟩,rfl⟩

#print axioms component_tree
end WellNestedWordProblem.SurfaceGraph.Sewing
