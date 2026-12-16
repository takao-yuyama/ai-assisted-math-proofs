import WNBassCylinderTree
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
attribute [local instance] WNPlane.projectInstance
variable {G V C:Type} [Group G] {t:Rooted V} (a:Action G V t) (label:Upper t→C)
def Preserved:=∀(g:G) (e f:Upper t),label e=label f→label (moveEdge a g e)=label (moveEdge a g f)
theorem moved_at (g:G) {e:Upper t} {x:V} (touch:atPoint t e x) : atPoint t (moveEdge a g e) (a.act g x):=by
  have h:=moveEdge_spec a g e
  rcases touch with rfl|rfl <;> rcases h with ⟨f,b⟩|⟨f,b⟩
  · exact Or.inl f.symm
  · exact Or.inr b.symm
  · exact Or.inr b.symm
  · exact Or.inl f.symm

variable (pres:Preserved a label)
include pres in
theorem moved_path (g:G) {e f:Upper t} (p:Reaches t label e f) : Reaches t label (moveEdge a g e) (moveEdge a g f):=by
  induction p with
  | rel e f h=>obtain ⟨eq,v,u,w⟩:=h; exact .rel _ _ ⟨pres g e f eq,_,moved_at a g u,moved_at a g w⟩
  | refl=>exact .refl _
  | symm _ _ _ ih=>exact .symm _ _ ih
  | trans _ _ _ _ _ x y=>exact .trans _ _ _ x y

noncomputable def moveCenter (g:G) (c:Center t label) : Center t label:=cylinder t label (moveEdge a g c.property.choose)
include pres in
theorem moves_cylinder (g:G) (u:Upper t) : moveCenter a label g (cylinder t label u)=cylinder t label (moveEdge a g u):=by
  let c:=cylinder t label u
  have e:cylinder t label c.property.choose=c:=Subtype.ext c.property.choose_spec
  exact unchanged t label (moved_path a label pres g (connected t label e))
include pres in
theorem moves_touch (g:G) {x:V} {c:Center t label} (h:Touches t label x c):Touches t label (a.act g x) (moveCenter a label g c):=by
  obtain ⟨e,rfl,v⟩:=h
  exact ⟨_,(moves_cylinder a label pres _ _).symm,moved_at a g v⟩

noncomputable def action : Action G (Node t label) (tree t label) where
  act g:=Sum.map (a.act g) (moveCenter a label g)
  unit x:=by
    rcases x with v|c
    · exact congrArg Sum.inl (a.unit v)
    · have e:cylinder t label c.property.choose=c:=Subtype.ext c.property.choose_spec
      change Sum.inr (moveCenter a label 1 c)=Sum.inr c
      exact congrArg Sum.inr (by rw [←e,moves_cylinder a label pres,show moveEdge a 1 _=_ from moveEdge_one a _])
  mul g h x:=by
    rcases x with v|c
    · exact congrArg Sum.inl (a.mul g h v)
    · have e:cylinder t label c.property.choose=c:=Subtype.ext c.property.choose_spec
      apply congrArg Sum.inr
      change moveCenter a label (g*h) c=moveCenter a label g (moveCenter a label h c)
      rw [←e,moves_cylinder a label pres,moves_cylinder a label pres,moves_cylinder a label pres]
      exact congrArg (cylinder t label) (moveEdge_mul a g h _)
  edge g _ _ adj:=by
    obtain ⟨v,c,rfl,rfl⟩|⟨v,c,rfl,rfl⟩:=bipartite t label adj
    · exact (mixed t label ..).mpr (moves_touch a label pres g ((mixed t label ..).mp adj))
    · exact ((mixed t label ..).mpr (moves_touch a label pres g ((mixed t label ..).mp adj.symm))).symm

theorem no_flip : NoInversion (action a label pres):=by
  intro g x y edge h _
  obtain ⟨v,c,rfl,rfl⟩|⟨v,c,rfl,rfl⟩:=bipartite t label edge <;> cases h

#print axioms no_flip
end WellNestedWordProblem.BassSerre.Cylinders
