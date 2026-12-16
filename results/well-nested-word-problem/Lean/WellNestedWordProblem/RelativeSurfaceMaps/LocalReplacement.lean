import WellNestedWordProblem.RelativeSurfaceMaps.RefinementBridges
namespace WellNestedWordProblem.RelativeSurfaceMaps.LocalReplacement
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.RelativeSurfaceMaps.TreeOfTrees
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} (a:Action G V t)
variable (W:V→Type) (X:∀v,SimpleGraph (W v)) (connectedTree:∀v,(X v).IsTree)
variable (fallback:∀v,W v) (pin:∀e:Edge t,W e.src)
def attached (e:Edge t):Node W:=⟨e.src,pin e⟩
noncomputable def anchor (v:V):W v:=open Classical in
  if h:v=t.root then fallback v else pin (downward (⟨v,h⟩:Upper t))
noncomputable def rooted (v:V):Rooted (W v):=WNPlane.TreeAction.rooted (connectedTree v) (anchor W fallback pin v)
def port (u:Upper t):W (t.parent u.val):=pin (downward u).rev
noncomputable def replacement:=tree t W (rooted W X connectedTree fallback pin) (port W pin)

def Internal (x y:Node W):Prop:=∃v,∃u w:W v,(X v).Adj u w ∧ x=⟨v,u⟩ ∧ y=⟨v,w⟩

theorem adjacency {x y:Node W}:(replacement W X connectedTree fallback pin).Adj x y ↔
    Internal W X x y ∨ ∃e:Edge t,x=attached W pin e ∧ y=attached W pin e.rev:=by
  classical
  let l:=rooted W X connectedTree fallback pin
  have child (e:Upper t):upperEnd t W l e=attached W pin (downward e):=by
    change (⟨e.val,anchor W fallback pin e.val⟩:Node W)=⟨e.val,pin (downward e)⟩
    simp [anchor,e.property]
  have parent (e:Upper t):lowerEnd t W (port W pin) e=attached W pin (downward e).rev:=rfl
  change (tree t W l (port W pin)).Adj x y ↔ _
  rw [joins]
  constructor
  · intro h
    cases h with
    | @within v u w edge=>exact Or.inl ⟨v,u,w,(WNPlane.TreeAction.adjacency ..).mp edge,rfl,rfl⟩
    | down e=>exact Or.inr ⟨downward e,child e,parent e⟩
    | up e=>exact Or.inr ⟨(downward e).rev,parent e,child e⟩
  · rintro (⟨v,u,w,edge,rfl,rfl⟩|⟨e,rfl,rfl⟩)
    · exact .within v ((WNPlane.TreeAction.adjacency ..).mpr edge)
    · have down (u:Upper t):Join t W l (port W pin) (attached W pin (downward u)) (attached W pin (downward u).rev):=by
        rw [←child,←parent];exact .down u
      rcases e.edge with ⟨n,h⟩|⟨n,h⟩
      · have eq:e=downward (⟨e.src,n⟩:Upper t):=Edge.ext rfl h.symm
        rw [eq];exact down _
      · have eq:e=(downward (⟨e.dst,n⟩:Upper t)).rev:=Edge.ext h.symm rfl
        rw [eq,Edge.rev_rev];exact (down _).symm

variable [MulAction G (Node W)]
/-- A compatible fibre action and fixed attaching points give an actual
group action on the tree replacing the vertices of the base tree. -/
noncomputable def action (within:∀(g:G) x y,Internal W X x y→Internal W X (g•x) (g•y))
    (seam:∀(g:G) e,g•attached W pin e=attached W pin (a.onEdge g e)):
    Action G (Node W) (replacement W X connectedTree fallback pin) where
  act g x:=g•x
  unit x:=one_smul G x
  mul g h x:=mul_smul g h x
  edge g x y edge:=by
    apply (adjacency W X connectedTree fallback pin).mpr
    rcases (adjacency W X connectedTree fallback pin).mp edge with same|⟨e,rfl,rfl⟩
    · exact Or.inl (within g x y same)
    · exact Or.inr ⟨a.onEdge g e,seam g e,(seam g e.rev).trans (congrArg (attached W pin) (edge_rev a g e))⟩

#print axioms adjacency
#print axioms action
end WellNestedWordProblem.RelativeSurfaceMaps.LocalReplacement
