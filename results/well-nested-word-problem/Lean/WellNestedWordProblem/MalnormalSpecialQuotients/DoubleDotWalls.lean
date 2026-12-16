import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalCover
import Mathlib.Data.ZMod.Basic

/-! Hyperplanes of a finite labelled cubical local map are the
classes of original edges under the relation of lying on opposite
sides of a commuting square. Signed traversal uses the same class
in both directions. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V:Type} {E:L→L→Prop} (X:Local E V)

abbrev Original := {p:L×V×V // X.edge p.1 p.2.1 p.2.2}

def opposite (p q:Original X) : Prop := p.val.1=q.val.1 ∧ ∃b,(E p.val.1 b ∨ E b p.val.1) ∧
  ((X.edge b p.val.2.1 q.val.2.1 ∧ X.edge b p.val.2.2 q.val.2.2) ∨
   (X.edge b q.val.2.1 p.val.2.1 ∧ X.edge b q.val.2.2 p.val.2.2))

abbrev Hyperplane := Quot (opposite X)
def wall (a:L) {x y:V} (h:X.edge a x y) : Hyperplane X:=Quot.mk _ ⟨(a,x,y),h⟩

def step (s:Bool) (a:L) (x y:V) : Prop:=if s then X.edge a x y else X.edge a y x

def crossed (s:Bool) (a:L) (x y:V) (e:step X s a x y) : Hyperplane X:=
  match s with
  | true=>wall X a (x:=x) (y:=y) e
  | false=>wall X a (x:=y) (y:=x) e

theorem parallel (s t:Bool) (a b:L) (comm:E a b ∨ E b a) {x y z w:V}
    (xy:step X s a x y) (xz:step X t b x z) (yw:step X t b y w) (zw:step X s a z w) :
    crossed X s a x y xy=crossed X s a z w zw := by
  cases s <;> cases t <;> apply Quot.sound
  · exact ⟨rfl,b,comm,.inr ⟨yw,xz⟩⟩
  · exact ⟨rfl,b,comm,.inl ⟨yw,xz⟩⟩
  · exact ⟨rfl,b,comm,.inr ⟨xz,yw⟩⟩
  · exact ⟨rfl,b,comm,.inl ⟨xz,yw⟩⟩

abbrev Mask := Hyperplane X→ZMod 2

noncomputable def unit (h:Hyperplane X) : Mask X:=fun k=>by classical exact if k=h then 1 else 0

theorem unit_twice (h:Hyperplane X) : unit X h+unit X h=0:=by
  classical
  ext k
  by_cases eq:k=h
  · simpa [unit,eq] using (show (1:ZMod 2)+1=0 by decide)
  · simp [unit,eq]

theorem toggle_inverse {u v:Mask X} {h:Hyperplane X} : u=v+unit X h ↔ v=u+unit X h:=by
  constructor <;> intro eq <;> rw [eq,add_assoc,unit_twice,add_zero]

theorem signed_corners (s t:Bool) (a b:L) (e:E a b) :
    Corners (step X s a) (step X t b) := by
  cases s <;> cases t
  · exact (X.corners a b e).nn
  · exact (X.corners a b e).np
  · exact (X.corners a b e).pn
  · exact (X.corners a b e).pp

#print axioms parallel
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

