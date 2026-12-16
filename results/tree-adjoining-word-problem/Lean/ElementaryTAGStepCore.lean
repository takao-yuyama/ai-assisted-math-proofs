import ElementaryTAG

/-! Sequential adjunction at any site of the current tree. Site decorations
are distinct from output node labels: at an adjunction the former host site
disappears, and the incoming root and foot retain their own decorations. -/
namespace TreeAdjoiningWordProblem.ElementaryTAGSteps
open TreeAdjoiningLanguages.ElementaryTAG
variable {C I T : Type}

inductive Live (C I T : Type) where
  | leaf (a : Option T)
  | hole (c : C)
  | beside (l r : Live C I T)
  | node (c : C) (body : Live C I T)
  | site (s : Site C I) (body : Live C I T)

def encode : {f : Option C} → Forest C I T f → Live C I T
  | _,.leaf a => .leaf a
  | _,.foot s => .site s (.hole s.cat)
  | _,.before l r | _,.after l r => .beside (encode l) (encode r)
  | _,.node s body => .site s (.node s.cat (encode body))

def plug (host : Live C I T) : Live C I T → Live C I T
  | .leaf a => .leaf a
  | .hole _ => host
  | .beside l r => .beside (plug host l) (plug host r)
  | .node c z => .node c (plug host z)
  | .site s z => .site s (plug host z)

def aux (g : Grammar C I T) (i : I) : Forest C I T (some (g.auxiliary i).root.cat) :=
  .node (g.auxiliary i).root (g.auxiliary i).children

inductive Step (g : Grammar C I T) : Live C I T → Live C I T → Prop where
  | adjoin (can : g.admits s i) : Step g (.site s host) (plug host (encode (aux g i)))
  | left (d : Step g x y) : Step g (.beside x z) (.beside y z)
  | right (d : Step g x y) : Step g (.beside z x) (.beside z y)
  | node (d : Step g x y) : Step g (.node c x) (.node c y)
  | site (d : Step g x y) : Step g (.site s x) (.site s y)

inductive Steps (g : Grammar C I T) : Live C I T → Live C I T → Prop where
  | refl : Steps g x x
  | next (head : Step g x y) (tail : Steps g y z) : Steps g x z

/-- A final tree may leave a site unused precisely when it is optional.
Erasing the remaining site decorations gives the observable labeled tree. -/
inductive Finished : Live C I T → Raw C T → Prop where
  | leaf : Finished (.leaf a) (.leaf a)
  | hole : Finished (.hole c) (.hole c)
  | beside (l : Finished x a) (r : Finished y b) : Finished (.beside x y) (.beside a b)
  | node (d : Finished x a) : Finished (.node c x) (.node c a)
  | site (optional : s.obligatory=false) (d : Finished x a) : Finished (.site s x) a

theorem graft_assoc (x y z : Raw C T) : Raw.graft x (Raw.graft y z) = Raw.graft (Raw.graft x y) z := by
  induction z with
  | leaf | hole => rfl
  | beside _ _ ih jh => simp only [Raw.graft,ih,jh]
  | node _ _ ih => simp only [Raw.graft,ih]

private theorem closed_graft_aux {g : Grammar C I T} {f : Option C} {e : Forest C I T f} {r}
    (d : Derived g e r) (h : Raw C T) : f=none → Raw.graft h r=r := by
  induction d with
  | leaf => intro _; rfl
  | before _ _ ih jh => intro eq; simp only [Raw.graft,ih rfl,jh eq]
  | after | foot | footAdj => intro eq; cases eq
  | node _ _ ih => intro eq; simp only [Raw.graft,ih eq]
  | nodeAdj _ _ _ ih _ => intro eq; rw [graft_assoc]; simp only [Raw.graft,ih eq]

theorem closed_graft {g : Grammar C I T} {e : Forest C I T none} {r}
    (d : Derived g e r) (h : Raw C T) : Raw.graft h r=r := closed_graft_aux d h rfl

end TreeAdjoiningWordProblem.ElementaryTAGSteps
