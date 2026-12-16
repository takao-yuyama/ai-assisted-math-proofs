import WNBranchCircularMap
import WNBranchLinear

/-! A blue edge reads each parent gap exactly once. The positions of all
child slots and every terminal in a selected rule are retained. -/
namespace WellNestedWordProblem.OrderedBranch.Circular
variable {T I J : Type}

def liftLetter : T⊕J→(T⊕I)⊕J
  | .inl t => .inl (.inl t)
  | .inr j => .inr j

def templateWord (children : I→List (T⊕J)) (slots : List I) : List ((T⊕I)⊕J) :=
  slots.flatMap (fun i => (children i).map liftLetter ++ [.inl (.inr i)])

theorem lift_parents (w : List (T⊕J)) :
    ((w.map (liftLetter (I:=I))).filterMap Sum.getLeft?).filterMap Sum.getRight? = [] := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> exact ih

theorem lift_children (w : List (T⊕J)) :
    (w.map (liftLetter (I:=I))).filterMap Sum.getRight? = w.filterMap Sum.getRight? := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s with
    | inl t => exact ih
    | inr j => exact congrArg (j::·) ih

theorem parent_variables (children : I→List (T⊕J)) (slots : List I) :
    ((templateWord children slots).filterMap Sum.getLeft?).filterMap Sum.getRight?=slots := by
  induction slots with
  | nil => rfl
  | cons i l ih =>
    change (((_++[_])++templateWord children l).filterMap Sum.getLeft?).filterMap Sum.getRight?=_
    simp only [List.filterMap_append,lift_parents,List.nil_append,ih]
    rfl

theorem child_variables (children : I→List (T⊕J)) (slots : List I) :
    (templateWord children slots).filterMap Sum.getRight?=slots.flatMap (fun i => (children i).filterMap Sum.getRight?) := by
  induction slots with
  | nil => rfl
  | cons i l ih =>
    change ((_++[_])++templateWord children l).filterMap Sum.getRight?=_
    simp only [List.filterMap_append,lift_children,ih,List.flatMap_cons]
    change (_++[])++_= _
    rw [List.append_nil]

def blueRows (children : I→List (T⊕J)) (slots : List I) : List (List (T⊕I)) :=
  (circle (templateWord children slots)).map Prod.snd

theorem blue_linear (children : I→List (T⊕J)) (slots : List I) (nd : slots.Nodup) :
    ((blueRows children slots).flatten.filterMap Sum.getRight?).Nodup := by
  let w := templateWord children slots
  by_cases no : (parse w).afters=[]
  · change ((((trailing (parse w).front (parse w).afters).map Prod.snd).flatten).filterMap _).Nodup
    rw [no]; exact List.nodup_nil
  · have perm := (circle_material no).filterMap Sum.getRight?
    rw [parent_variables children slots] at perm
    exact perm.nodup_iff.mpr nd

theorem blue_order (children : I→List (T⊕J)) (slots : List I) :
    (circle (templateWord children slots)).map Prod.fst=slots.flatMap (fun i => (children i).filterMap Sum.getRight?) :=
  (circle_keys _).trans (child_variables children slots)

def substitution {G : Type} [Group G] (ev : T→G) (k : ℕ) (children : ℕ→List (T⊕J))
    (slots : List ℕ) (nd : slots.Nodup) : WellNestedWordProblem.PathCoefficients.Linear G (Fin k) :=
  WellNestedWordProblem.PathCoefficients.Branch.compile ev k (blueRows children slots) (blue_linear children slots nd)

#print axioms blue_linear
#print axioms blue_order
end WellNestedWordProblem.OrderedBranch.Circular
