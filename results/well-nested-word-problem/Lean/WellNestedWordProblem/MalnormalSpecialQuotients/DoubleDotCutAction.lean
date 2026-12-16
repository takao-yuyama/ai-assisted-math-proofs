import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalCutTree
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRelativeStages

/-! Each binary double-dot cut gives an action of its actual based
group on a tree. The two sides and the intersection have distinct
types, so the action preserves the orientations of its edges. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph
noncomputable section
variable {C:Type} [Preorder C] (o:FreeGroupoid C)

def deck (g:End o) (v:Site o):Site o:=⟨v.face,inv g≫v.route⟩
theorem deck_le (g:End o) {v w:Site o} (h:v≤w):deck o g v≤deck o g w:=by
  obtain ⟨f,e⟩:=h
  exact ⟨f,(Category.assoc (inv g) v.route (FreeGroupoid.homMk (homOfLE f))).trans (congrArg (fun s=>inv g≫s) e)⟩

theorem deck_one (v:Site o):deck o 1 v=v:=by cases v; simp [deck,End.one_def]
theorem deck_mul (g h:End o) (v:Site o):deck o (g*h) v=deck o g (deck o h v):=by
  cases v
  simp [deck,End.mul_def]

theorem deck_between {a b:Site o} (h:a.face=b.face):∃g:End o,deck o g a=b:=by
  obtain ⟨x,p⟩:=a
  obtain ⟨y,q⟩:=b
  change x=y at h; subst y
  exact ⟨p≫inv q,by simp [deck]⟩

def pull (P:C→Prop) (u:Site o):Prop:=P u.face
def movePart (P:C→Prop) (g:End o):Components (pull o P)→Components (pull o P):=
  Quot.lift (fun u:{x//pull o P x}=>classOf (deck o g u.val) u.property) (fun _ _ h=>Quot.sound (deck_le o g h))

theorem part_one (P:C→Prop) (x:Components (pull o P)):movePart o P 1 x=x:=by
  induction x using Quot.ind with
  | _ x=>apply congrArg (Quot.mk _); exact Subtype.ext (deck_one o x.val)

theorem part_mul (P:C→Prop) (g h:End o) (x:Components (pull o P)):
    movePart o P (g*h) x=movePart o P g (movePart o P h x):=by
  induction x using Quot.ind with
  | _ x=>apply congrArg (Quot.mk _); exact Subtype.ext (deck_mul o g h x.val)

variable (P Q:C→Prop)
abbrev Cut:=incidence (pull o P) (pull o Q)
abbrev CutNode:=Nodes (pull o P) (pull o Q)

def move (g:End o):CutNode o P Q→CutNode o P Q
  | .left a=>.left (movePart o P g a)
  | .right b=>.right (movePart o Q g b)
  | .middle e=>.middle (movePart o (fun x=>P x ∧ Q x) g e)

@[instance_reducible] def deckAction:MulAction (End o) (CutNode o P Q) where
  smul:=move o P Q
  one_smul v:=by
    change move o P Q 1 v=v
    cases v <;> simp only [move,part_one]
    exact congrArg Point.middle (part_one o (fun x=>P x ∧ Q x) _)
  mul_smul g h v:=by
    change move o P Q (g*h) v=move o P Q g (move o P Q h v)
    cases v <;> simp only [move,part_mul]
    exact congrArg Point.middle (part_mul o (fun x=>P x ∧ Q x) g h _)

theorem preserves (g:End o) {a b:CutNode o P Q} (h:(Cut o P Q).Adj a b):
    (Cut o P Q).Adj (move o P Q g a) (move o P Q g b):=by
  cases h with
  | left e=>induction e using Quot.ind with | _ x=>exact .left (classOf (deck o g x.val) x.property)
  | right e=>induction e using Quot.ind with | _ x=>exact .right (classOf (deck o g x.val) x.property)
  | fromLeft e=>induction e using Quot.ind with | _ x=>exact .fromLeft (classOf (deck o g x.val) x.property)
  | fromRight e=>induction e using Quot.ind with | _ x=>exact .fromRight (classOf (deck o g x.val) x.property)

theorem no_flip (g:End o) {a b:CutNode o P Q} (h:(Cut o P Q).Adj a b):move o P Q g a≠b:=by
  cases h <;> intro eq <;> cases eq

#print axioms deckAction
#print axioms preserves
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section
variable {L V I:Type} {E:L→L→Prop} {X:Local E V} (Z:I→Peripheral X)
variable {D:Finset (Hyperplane X)} {t:Mask X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotCutAction : DecidableEq (Hyperplane X):=Classical.decEq _

theorem cutting_tree (o:FreeGroupoid (Stage Z D t)) (a:Hyperplane X):
    (Cut o (side Z a 0) (side Z a 1)).IsTree:=by
  apply incidence_tree
  · intro u v h p; exact Cell.ascends Z h.choose p
  · intro u v h q; exact Cell.ascends Z h.choose q
  · exact fun x=>Cell.intermediate_union Z a x.face.val x.face.property

#print axioms cutting_tree
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

