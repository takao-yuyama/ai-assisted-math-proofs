import GrammarDifferences
import MarkedSubstitution

namespace TreeAdjoiningLanguages.InterchangeOccurrences
open MullerSchupp.GrammarDifferences MullerSchupp.HeadSimulation TreeAdjoiningLanguages.MarkedSubstitution
variable {N T P : Type}

def preimage (h : HeadRules N T) (f : P → T) : HeadRules N P where
  terminal A a b := h.terminal A (a.map f) (b.map f)
  left := h.left
  right := h.right
  wrap := h.wrap

theorem project_head {h : HeadRules N T} {f : P → T} {A : N} {u v : List P}
    (d : Head (preimage h f) A u v) : Head h A (u.map f) (v.map f) := by
  induction d with
  | terminal rule => simpa [← Option.toList_map] using (Head.terminal (h := h) rule)
  | left rule _ _ l r => simpa using Head.left (h := h) rule l r
  | right rule _ _ l r => simpa using Head.right (h := h) rule l r
  | wrap rule _ _ l r => simpa using Head.wrap (h := h) rule l r

private theorem lift_terminal (f : P → T) (w : List P) (a : Option T) (same : w.map f = a.toList) :
    ∃ b : Option P, b.toList = w ∧ b.map f = a := by
  cases a with
  | none =>
    have hw : w = [] := by simpa using same
    exact ⟨none,hw.symm,rfl⟩
  | some t =>
    cases w with
    | nil => simp at same
    | cons x xs =>
      simp at same; obtain ⟨rfl,rfl⟩ := same
      exact ⟨some x,rfl,rfl⟩

theorem lift_head {h : HeadRules N T} (f : P → T) {A : N} {u v : List T} (d : Head h A u v)
    {x y : List P} (hx : x.map f = u) (hy : y.map f = v) : Head (preimage h f) A x y := by
  induction d generalizing x y with
  | terminal rule =>
    obtain ⟨a,rfl,ha⟩ := lift_terminal f x _ hx
    obtain ⟨b,rfl,hb⟩ := lift_terminal f y _ hy
    exact .terminal (by simpa [preimage,ha,hb] using rule)
  | left rule _ _ ih jh =>
    obtain ⟨xy,z,rfl,hxy,hz⟩ := List.map_eq_append_iff.mp hx
    obtain ⟨u,v,rfl,hu,hv⟩ := List.map_eq_append_iff.mp hxy
    exact .left rule (ih hu hv) (jh hz hy)
  | right rule _ _ ih jh =>
    obtain ⟨v,xy,rfl,hv,hxy⟩ := List.map_eq_append_iff.mp hy
    obtain ⟨u,w,rfl,hu,hw⟩ := List.map_eq_append_iff.mp hxy
    exact .right rule (ih hx hv) (jh hu hw)
  | wrap rule _ _ ih jh =>
    obtain ⟨u,x,rfl,hu,hx⟩ := List.map_eq_append_iff.mp hx
    obtain ⟨y,v,rfl,hy,hv⟩ := List.map_eq_append_iff.mp hy
    exact .wrap rule (ih hu hv) (jh hx hy)

theorem project_context {h : HeadRules N T} {f : P → T} {start A : N} {p t s : List P}
    (ctx : Context (preimage h f) start A p t s) :
    Context h start A (p.map f) (t.map f) (s.map f) := by
  induction ctx with
  | root => exact .root
  | leftB _ rule sib ih => simpa using Context.leftB ih rule (project_head sib)
  | leftC _ rule sib ih => simpa using Context.leftC ih rule (project_head sib)
  | rightB _ rule sib ih => simpa using Context.rightB ih rule (project_head sib)
  | rightC _ rule sib ih => simpa using Context.rightC ih rule (project_head sib)
  | wrapB _ rule sib ih => simpa using Context.wrapB ih rule (project_head sib)
  | wrapC _ rule sib ih => simpa using Context.wrapC ih rule (project_head sib)

structure Occurrence (h : HeadRules N P) (start : N) (w : List P) where
  name : N
  pre : List P
  u : List P
  gap : List P
  v : List P
  post : List P
  span : pre ++ u ++ gap ++ v ++ post = w
  context : Context h start name pre gap post
  subtree : Head h name u v

def mass (mark : P → Bool) (u v : List P) := u.countP mark + v.countP mark

private theorem relocate {h : HeadRules N P} {A : N} {w w' : List P} {mark : P → Bool} {k : Nat}
    (found : ∃ o : Occurrence h A w, mass mark o.u o.v = k) (eq : w = w') :
    ∃ o : Occurrence h A w', mass mark o.u o.v = k := eq ▸ found

private theorem mark_tree {h : HeadRules N P} {A start : N} {u v : List P} (mark : P → Bool)
    (d : Head h A u v) :
    ∃ tree, weight tree = mass mark u v ∧ ∀ p t s, Context h start A p t s → ∀ sub, Below tree sub →
      ∃ occ : Occurrence h start (p ++ u ++ t ++ v ++ s), mass mark occ.u occ.v = weight sub := by
  induction d with
  | @terminal A a b r =>
    have limit (o : Option P) : o.toList.countP mark ≤ 1 := by
      have h := List.countP_le_length (p := mark) (l := o.toList)
      cases o <;> simp_all
    let k : Fin 3 := ⟨mass mark a.toList b.toList,by have := limit a; have := limit b; unfold mass; omega⟩
    refine ⟨.leaf k,rfl,?_⟩
    intro p t s ctx sub below
    cases below
    exact ⟨⟨A,p,_,t,_,s,rfl,ctx,.terminal r⟩,rfl⟩
  | @left A B C u v x y rule b c ih jh =>
    obtain ⟨l,ml,il⟩ := ih; obtain ⟨r,mr,ir⟩ := jh
    have size : weight (.fork l r) = mass mark (u ++ v ++ x) y := by simp [weight,ml,mr,mass]; omega
    refine ⟨.fork l r,size,?_⟩
    intro p t s ctx sub below
    cases below with
    | self => exact ⟨⟨A,p,_,t,_,s,rfl,ctx,.left rule b c⟩,size.symm⟩
    | left below => exact relocate (il _ _ _ (.leftB ctx rule c) _ below) (by simp [List.append_assoc])
    | right below => exact relocate (ir _ _ _ (.leftC ctx rule b) _ below) (by simp [List.append_assoc])
  | @right A B C u v x y rule b c ih jh =>
    obtain ⟨l,ml,il⟩ := ih; obtain ⟨r,mr,ir⟩ := jh
    have size : weight (.fork l r) = mass mark u (v ++ (x ++ y)) := by simp [weight,ml,mr,mass]; omega
    refine ⟨.fork l r,size,?_⟩
    intro p t s ctx sub below
    cases below with
    | self => exact ⟨⟨A,p,_,t,_,s,rfl,ctx,.right rule b c⟩,size.symm⟩
    | left below => exact relocate (il _ _ _ (.rightB ctx rule c) _ below) (by simp [List.append_assoc])
    | right below => exact relocate (ir _ _ _ (.rightC ctx rule b) _ below) (by simp [List.append_assoc])
  | @wrap A B C u v x y rule b c ih jh =>
    obtain ⟨l,ml,il⟩ := ih; obtain ⟨r,mr,ir⟩ := jh
    have size : weight (.fork l r) = mass mark (u ++ x) (y ++ v) := by simp [weight,ml,mr,mass]; omega
    refine ⟨.fork l r,size,?_⟩
    intro p t s ctx sub below
    cases below with
    | self => exact ⟨⟨A,p,_,t,_,s,rfl,ctx,.wrap rule b c⟩,size.symm⟩
    | left below => exact relocate (il _ _ _ (.wrapB ctx rule c) _ below) (by simp [List.append_assoc])
    | right below => exact relocate (ir _ _ _ (.wrapC ctx rule b) _ below) (by simp [List.append_assoc])

theorem balanced {h : HeadRules N T} {start : N} (f : P → T) (mark : P → Bool) (w : List P)
    (closed : ∃ u v, Head h start u v ∧ u ++ v = w.map f) (large : 4 < w.countP mark) :
    ∃ occ : Occurrence (preimage h f) start w,
      2 * mass mark occ.u occ.v ≤ w.countP mark ∧ w.countP mark < 4 * mass mark occ.u occ.v := by
  obtain ⟨u,v,der,eq⟩ := closed
  obtain ⟨l,r,rfl,hl,hr⟩ := List.map_eq_append_iff.mp eq.symm
  obtain ⟨tree,size,any⟩ := mark_tree (start := start) mark (lift_head f der hl hr)
  have total : (l ++ r).countP mark = weight tree := by simp [size,mass]
  obtain ⟨sub,below,lo,hi⟩ := pick_below_half tree _ large (by omega)
  have found := any [] [] [] .root sub below
  obtain ⟨occ,wt⟩ := relocate (w' := l ++ r) found (by simp)
  exact ⟨occ,by omega⟩

end TreeAdjoiningLanguages.InterchangeOccurrences
