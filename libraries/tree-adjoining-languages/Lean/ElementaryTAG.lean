import Std

/-! Elementary tree-adjoining grammar with selective, null and obligatory
adjunction. Ordered sibling sequences use binary concatenation; the index
tracks the unique foot and its category in each auxiliary elementary tree.
Derivations produce trees; adjunction literally grafts the excised subtree
at the foot. Terminal languages are obtained by reading their leaves. -/
namespace TreeAdjoiningLanguages.ElementaryTAG

variable {C I T : Type}

structure Site (C I : Type) where
  cat : C
  allow : I → Prop
  obligatory : Bool

/-- An ordered forest. `before` appends a closed forest on the left and
`after` appends a closed forest to the right of a forest bearing a foot. -/
inductive Forest (C I T : Type) : Option C → Type where
  | leaf (a : Option T) : Forest C I T none
  | foot (s : Site C I) : Forest C I T (some s.cat)
  | before (l : Forest C I T none) (r : Forest C I T f) : Forest C I T f
  | after (l : Forest C I T (some c)) (r : Forest C I T none) : Forest C I T (some c)
  | node (s : Site C I) (children : Forest C I T f) : Forest C I T f

structure Initial (C I T : Type) where
  root : Site C I
  children : Forest C I T none

structure Auxiliary (C I T : Type) where
  root : Site C I
  children : Forest C I T (some root.cat)

structure Grammar (C I T : Type) where
  start : C
  initial : List (Initial C I T)
  auxiliary : I → Auxiliary C I T

/-- Internal node labels are retained in the derived tree. `beside` only
represents ordered siblings and does not introduce a labeled internal node. -/
inductive Raw (C T : Type) where
  | leaf (a : Option T)
  | hole (c : C)
  | beside (l r : Raw C T)
  | node (c : C) (kids : Raw C T)

def Raw.graft (host : Raw C T) : Raw C T → Raw C T
  | .leaf a => .leaf a
  | .hole _ => host
  | .beside l r => .beside (Raw.graft host l) (Raw.graft host r)
  | .node c f => .node c (Raw.graft host f)

def Raw.front (gap : List T) : Raw C T → List T
  | .leaf a => a.toList
  | .hole _ => gap
  | .beside l r => l.front gap ++ r.front gap
  | .node _ f => f.front gap

theorem Raw.graft_front (aux host : Raw C T) (gap : List T) :
    (Raw.graft host aux).front gap = aux.front (host.front gap) := by
  induction aux with
  | leaf => rfl
  | hole => rfl
  | beside _ _ ih jh => simp only [Raw.graft,Raw.front,ih,jh]
  | node _ _ ih => exact ih

def Grammar.admits (g : Grammar C I T) (s : Site C I) (i : I) :=
  s.allow i ∧ (g.auxiliary i).root.cat = s.cat

/-- Only an auxiliary tree that matches the site and belongs to its
selective-adjunction set can be used there. Omitting adjunction is allowed
exactly when the original site carries no obligatory-adjunction flag. -/
inductive Derived (g : Grammar C I T) : {f : Option C} → Forest C I T f → Raw C T → Prop where
  | leaf : Derived g (.leaf a) (.leaf a)
  | before (dl : Derived g l x) (dr : Derived g r y) : Derived g (.before l r) (.beside x y)
  | after (dl : Derived g l x) (dr : Derived g r y) : Derived g (.after l r) (.beside x y)
  | foot (ok : s.obligatory=false) : Derived g (.foot s) (.hole s.cat)
  | footAdj (can : g.admits s i)
      (aux : Derived g (.node (g.auxiliary i).root (g.auxiliary i).children) a) :
      Derived g (.foot s) (Raw.graft (.hole s.cat) a)
  | node (ok : s.obligatory=false) (body : Derived g f t) : Derived g (.node s f) (.node s.cat t)
  | nodeAdj (can : g.admits s i) (body : Derived g f t)
      (aux : Derived g (.node (g.auxiliary i).root (g.auxiliary i).children) a) :
      Derived g (.node s f) (Raw.graft (.node s.cat t) a)

def Language (g : Grammar C I T) (w : List T) := ∃ tree ∈ g.initial,
  tree.root.cat = g.start ∧ ∃ derived, Derived g (.node tree.root tree.children) derived ∧ derived.front []=w

/-- Finite category and auxiliary-tree sets. The terminal type is the
alphabet of the language in the enclosing statement. -/
def IsTAL (L : List T → Prop) :=
  ∃ (c i : Nat) (g : Grammar (Fin c) (Fin i) T), ∀ w, Language g w ↔ L w

end TreeAdjoiningLanguages.ElementaryTAG
