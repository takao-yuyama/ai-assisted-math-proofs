import WNBassGeometricPorts
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
variable {V C:Type} (t:Rooted V) (label:Upper t→C)
noncomputable def top (c:C) (v:V) : V:=by
  classical
  exact if h:v=t.root then v else if label ⟨v,h⟩=c then top c (t.parent v) else v
termination_by t.height v
decreasing_by have:=t.lower v h; omega

theorem top_le (c:C) (v:V) : t.height (top t label c v)≤t.height v:=by
  classical
  rw [top]
  split
  · rfl
  · rename_i h; split
    · exact (top_le c (t.parent v)).trans (by have:=t.lower v h; omega)
    · rfl
termination_by t.height v
decreasing_by have:=t.lower v (by assumption); omega

theorem top_step (v:Upper t) : top t label (label v) v.val=top t label (label v) (t.parent v.val):=by
  rw [top,dite_eq_right v.property,ite_eq_left rfl]

abbrev Center:={p:V×C // ∃u:Upper t,(top t label (label u) (t.parent u.val),label u)=p}
noncomputable def cylinder (u:Upper t) : Center t label:=⟨_,u,rfl⟩
def atPoint (u:Upper t) (x:V):Prop:=x=u.val ∨ x=t.parent u.val
theorem key_at (u:Upper t) {v:V} (hit:atPoint t u v) : (cylinder t label u).val=(top t label (label u) v,label u):=by
  rcases hit with rfl|rfl
  · exact Prod.ext (top_step t label u).symm rfl
  · rfl
theorem same_at (u v:Upper t) {x:V} (ux:atPoint t u x) (vx:atPoint t v x) (eq:label u=label v) :
    cylinder t label u=cylinder t label v:=by apply Subtype.ext; rw [key_at t label u ux,key_at t label v vx,eq]

def Link (u v:Upper t):Prop:= label u=label v ∧ ∃x,atPoint t u x ∧ atPoint t v x
def Reaches (u v:Upper t):Prop:=Relation.EqvGen (Link t label) u v
theorem unchanged {u v:Upper t} (path:Reaches t label u v) : cylinder t label u=cylinder t label v:=by
  induction path with
  | rel u v h=>obtain ⟨eq,x,ux,vx⟩:=h; exact same_at t label u v ux vx eq
  | refl=>rfl
  | symm _ _ _ ih=>exact ih.symm
  | trans _ _ _ _ _ l r=>exact l.trans r

theorem first_at (u:Upper t) (v:V) (touch:atPoint t u v) :
    ∃f:Upper t,Reaches t label u f ∧ atPoint t f (top t label (label u) v) := by
  classical
  by_cases root:v=t.root
  · exact ⟨u,.refl _,by rw [top,dite_eq_left root]; exact touch⟩
  · let e:Upper t:=⟨v,root⟩
    by_cases same:label e=label u
    · have link:Link t label u e:=⟨same.symm,v,touch,Or.inl rfl⟩
      obtain ⟨f,walk,edge⟩:=first_at e (t.parent v) (Or.inr rfl)
      refine ⟨f,.trans _ _ _ (.rel _ _ link) walk,?_⟩
      rw [top,dite_eq_right root,ite_eq_left same,←same]
      exact edge
    · exact ⟨u,.refl _,by rw [top,dite_eq_right root,ite_eq_right same]; exact touch⟩
termination_by t.height v
decreasing_by have:=t.lower v root; omega

theorem connected {u v:Upper t} (same:cylinder t label u=cylinder t label v) : Reaches t label u v:=by
  obtain ⟨b,ub,btop⟩:=first_at t label u (t.parent u.val) (Or.inr rfl)
  obtain ⟨c,vc,ctop⟩:=first_at t label v (t.parent v.val) (Or.inr rfl)
  have cb: cylinder t label b=cylinder t label c:=(unchanged t label ub).symm.trans (same.trans (unchanged t label vc))
  have color:label b=label c:=congrArg (fun x:Center t label=>x.val.2) cb
  have pos:top t label (label u) (t.parent u.val)=top t label (label v) (t.parent v.val):=congrArg (fun x:Center t label=>x.val.1) same
  exact .trans _ _ _ ub (.trans _ _ _ (.rel _ _ ⟨color,_,btop,pos.symm ▸ ctop⟩) (.symm _ _ vc))

#print axioms connected
end WellNestedWordProblem.BassSerre.Cylinders
