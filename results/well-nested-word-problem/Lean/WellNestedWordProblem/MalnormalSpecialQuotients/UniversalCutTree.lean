import WellNestedWordProblem.MalnormalSpecialQuotients.CutIncidenceForest
import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalCutPotential
import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalFaceConnected

/-! The actual incidence graph of the two parts of a lifted
cut is connected and acyclic, even when some of the parts
or their intersection have several components. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open CategoryTheory SimpleGraph WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph
noncomputable section
variable {C:Type} [Preorder C] {o:FreeGroupoid C}
variable (P Q:Site o→Prop) (upP:∀{x y},x≤y→P x→P y) (upQ:∀{x y},x≤y→Q x→Q y)
variable (cover:∀x,P x∨Q x)
abbrev Nodes:=Point (Components P) (Components Q) (Overlap P Q)
abbrev incidence:=graph (leftSide P Q) (rightSide P Q)

include upP upQ cover in
theorem incidence_acyclic : (incidence P Q).IsAcyclic:=by
  classical
  apply CutGraph.forest (K:=Multiplicative ℤ)
  intro u
  let z:Multiplicative ℤ:=Multiplicative.ofAdd 1
  let w (v:Overlap P Q):=if v=u then z else 1
  obtain ⟨l,r,h⟩:=vertex_potentials P Q upP upQ cover w
  refine ⟨l,r,?_,?_⟩
  · intro eq
    have e:z*r (rightSide P Q u)=1*r (rightSide P Q u):=by simpa [w] using (h u).symm.trans eq
    have impossible:z=1:=mul_right_cancel e
    exact (by decide : (1:ℤ)≠0) impossible
  · intro v diff
    simpa [w,diff] using h v

def chooseNode (x:Site o):Nodes P Q:=by
  classical
  exact if p:P x then .left (classOf x p) else .right (classOf x ((cover x).resolve_left p))

theorem to_left (x:Site o) (p:P x):(incidence P Q).Reachable (chooseNode P Q cover x) (.left (classOf x p)):=by
  classical
  simp [chooseNode,p]

theorem to_right (x:Site o) (q:Q x):(incidence P Q).Reachable (chooseNode P Q cover x) (.right (classOf x q)):=by
  classical
  by_cases p:P x
  · let e:Overlap P Q:=classOf x ⟨p,q⟩
    have l:(incidence P Q).Adj (.left (leftSide P Q e)) (.middle e):=.left e
    have r:(incidence P Q).Adj (.middle e) (.right (rightSide P Q e)):=.fromRight e
    exact (to_left P Q cover x p).trans (l.reachable.trans r.reachable)
  · simp [chooseNode,p]

include upP upQ in
theorem meet_joins (x y:Site o) (h:x≤y):(incidence P Q).Reachable (chooseNode P Q cover x) (chooseNode P Q cover y):=by
  rcases cover x with p|q
  · have e:classOf x p=classOf y (upP h p):=Quot.sound h
    exact (to_left P Q cover x p).trans (e ▸ (to_left P Q cover y (upP h p)).symm)
  · have e:classOf x q=classOf y (upQ h q):=Quot.sound h
    exact (to_right P Q cover x q).trans (e ▸ (to_right P Q cover y (upQ h q)).symm)

theorem hit (v:Nodes P Q):∃x:Site o,(incidence P Q).Reachable (chooseNode P Q cover x) v:=by
  cases v with
  | left c=>induction c using Quot.ind with | _ x=>exact ⟨x.val,to_left P Q cover _ x.property⟩
  | right c=>induction c using Quot.ind with | _ x=>exact ⟨x.val,to_right P Q cover _ x.property⟩
  | middle c=>
    induction c using Quot.ind with
    | _ x=>exact ⟨x.val,(to_left P Q cover _ x.property.1).trans
        (show (incidence P Q).Adj _ (.middle (classOf x.val x.property)) from .left _).reachable⟩

include upP upQ cover in
theorem incidence_tree : (incidence P Q).IsTree:=by
  constructor
  · have : Nonempty (Nodes P Q):=⟨chooseNode P Q cover (start (𝟙 o))⟩
    constructor
    intro a b
    obtain ⟨x,ax⟩:=hit P Q cover a
    obtain ⟨y,by_⟩:=hit P Q cover b
    refine ax.symm.trans (Reachable.trans ?_ by_)
    clear ax by_ a b
    have rel:=zig x y
    induction rel with
    | rel u v h=>exact meet_joins P Q upP upQ cover u v h
    | refl=>exact .refl _
    | symm _ _ _ ih=>exact ih.symm
    | trans _ _ _ _ _ ih jh=>exact ih.trans jh
  · exact incidence_acyclic P Q upP upQ cover

#print axioms incidence_tree
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

