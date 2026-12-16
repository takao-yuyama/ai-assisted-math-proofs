import WNSurfaceGraphContractSpine
import WNSurfaceGraphSchreierTree
namespace WellNestedWordProblem.SurfaceGraph.Spanning
open SimpleGraph WellNestedWordProblem.SurfaceGraph.Polygon
variable {V E:Type} (src dst:E→V)
def links : SimpleGraph V where
  Adj u v:=u≠v ∧ ∃e,(src e=u ∧ dst e=v) ∨ (src e=v ∧ dst e=u)
  symm:=⟨fun _ _ ⟨ne,e,j⟩=>⟨ne.symm,e,j.symm⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩
abbrev Cluster := (links src dst).ConnectedComponent
def component (v:V) := (links src dst).connectedComponentMk v
def owns (e:E) := component src dst (src e)
abbrev LocalEdges (c:Cluster src dst) := {e:E // owns src dst e=c}
theorem ends_together (e:E) : owns src dst e=component src dst (dst e) := by
  by_cases eq:src e=dst e
  · unfold owns; rw [eq]
  · exact ConnectedComponent.connectedComponentMk_eq_of_adj (G:=links src dst) ⟨eq,e,Or.inl ⟨rfl,rfl⟩⟩

def nearEnd (c:Cluster src dst) (e:LocalEdges src dst c) : c := ⟨src e.val,e.property⟩
def farEnd (c:Cluster src dst) (e:LocalEdges src dst c) : c := ⟨dst e.val,(ends_together src dst _).symm.trans e.property⟩

theorem owns_literal (a:Lit E) : owns src dst a.1=component src dst (initialEnd src dst a) := by
  rcases a with ⟨e,b⟩; cases b; exact ends_together src dst e; rfl

theorem spans (c:Cluster src dst) (root:c) : ∃t:Choice (nearEnd src dst c) (farEnd src dst c),t.tree.root=root := by
  obtain ⟨T,sub,tree⟩:=c.connected_toSimpleGraph.exists_isTree_le
  let r:=WNPlane.TreeAction.rooted tree root
  have bond (v:c) (h:v≠r.root) : ∃e:LocalEdges src dst c,
      (nearEnd src dst c e=r.parent v ∧ farEnd src dst c e=v) ∨ (nearEnd src dst c e=v ∧ farEnd src dst c e=r.parent v) := by
    have a:T.Adj (r.parent v) v:=(WNPlane.TreeAction.parent_spec tree root v h).1.symm
    have raw:(links src dst).Adj (r.parent v).val v.val:=sub a
    obtain ⟨e,one|two⟩:=raw.2
    · exact ⟨⟨e,(congrArg (component src dst) one.1).trans (r.parent v).property⟩,.inl ⟨Subtype.ext one.1,Subtype.ext one.2⟩⟩
    · exact ⟨⟨e,(congrArg (component src dst) two.1).trans v.property⟩,.inr ⟨Subtype.ext two.1,Subtype.ext two.2⟩⟩
  exact ⟨⟨r,fun v h=>(bond v h).choose,fun v h=>(bond v h).choose_spec⟩,rfl⟩

#print axioms spans
end WellNestedWordProblem.SurfaceGraph.Spanning
