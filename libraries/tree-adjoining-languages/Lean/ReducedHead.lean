import GrammarDifferences

/-! Removing useless nonterminals without changing the language at the root. -/
namespace TreeAdjoiningLanguages.ReducedHead
open MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences MullerSchupp.GroupComparisons
variable {N T G : Type} {h : HeadRules N T} {start : N}

def Useful (h : HeadRules N T) (start A : N) : Prop :=
  (∃ u v, Head h A u v) ∧ (∃ p t s, Context h start A p t s)

private theorem useful_of {A : N} {p t s u v : Word T} (d : Head h A u v)
    (ctx : Context h start A p t s) : Useful h start A :=
  ⟨⟨_,_,d⟩, ⟨_,_,_,ctx⟩⟩

abbrev Node (h : HeadRules N T) (start : N) := {A // Useful h start A}

def rules (h : HeadRules N T) (start : N) : HeadRules (Node h start) T where
  terminal A a b := h.terminal A.val a b
  left A B C := h.left A.val B.val C.val
  right A B C := h.right A.val B.val C.val
  wrap A B C := h.wrap A.val B.val C.val

theorem erase {A : Node h start} {u v : Word T} (tree : Head (rules h start) A u v) :
    Head h A.val u v := by
  induction tree with
  | terminal r => exact .terminal r
  | left r _ _ ih jh => exact .left r ih jh
  | right r _ _ ih jh => exact .right r ih jh
  | wrap r _ _ ih jh => exact .wrap r ih jh

theorem lift_tree {A : N} {u v : Word T} (tree : Head h A u v) :
    ∀ ok : Useful h start A, Head (rules h start) ⟨A,ok⟩ u v := by
  induction tree with
  | terminal r => intro ok; exact .terminal r
  | @left A B C _ _ _ _ r db dc ih jh =>
    intro ok
    obtain ⟨p,t,s,ctx⟩ := ok.2
    let hb := useful_of db (ctx.leftB r dc)
    let hc := useful_of dc (ctx.leftC r db)
    exact .left (h := rules h start) (B := ⟨B,hb⟩) (C := ⟨C,hc⟩) r (ih hb) (jh hc)
  | @right A B C _ _ _ _ r db dc ih jh =>
    intro ok
    obtain ⟨p,t,s,ctx⟩ := ok.2
    let hb := useful_of db (ctx.rightB r dc)
    let hc := useful_of dc (ctx.rightC r db)
    exact .right (h := rules h start) (B := ⟨B,hb⟩) (C := ⟨C,hc⟩) r (ih hb) (jh hc)
  | @wrap A B C _ _ _ _ r db dc ih jh =>
    intro ok
    obtain ⟨p,t,s,ctx⟩ := ok.2
    let hb := useful_of db (ctx.wrapB r dc)
    let hc := useful_of dc (ctx.wrapC r db)
    exact .wrap (h := rules h start) (B := ⟨B,hb⟩) (C := ⟨C,hc⟩) r (ih hb) (jh hc)

theorem lift_context (rootOk : Useful h start start) {A : N} {p t s : Word T}
    (ctx : Context h start A p t s) :
    ∀ ok : Useful h start A, Context (rules h start) ⟨start,rootOk⟩ ⟨A,ok⟩ p t s := by
  induction ctx with
  | root => intro _; exact .root
  | @leftB A p t s B C x y ctx r dc ih =>
    intro b
    obtain ⟨u,v,db⟩ := b.1
    let a := useful_of (Head.left r db dc) ctx
    let c := useful_of dc (ctx.leftC r db)
    exact Context.leftB (h := rules h start) (C := ⟨C,c⟩) (ih a) r (lift_tree dc c)
  | @leftC A p t s B C u v ctx r db ih =>
    intro c
    obtain ⟨x,y,dc⟩ := c.1
    let a := useful_of (Head.left r db dc) ctx
    let b := useful_of db (ctx.leftB r dc)
    exact Context.leftC (h := rules h start) (B := ⟨B,b⟩) (ih a) r (lift_tree db b)
  | @rightB A p t s B C x y ctx r dc ih =>
    intro b
    obtain ⟨u,v,db⟩ := b.1
    let a := useful_of (Head.right r db dc) ctx
    let c := useful_of dc (ctx.rightC r db)
    exact Context.rightB (h := rules h start) (C := ⟨C,c⟩) (ih a) r (lift_tree dc c)
  | @rightC A p t s B C u v ctx r db ih =>
    intro c
    obtain ⟨x,y,dc⟩ := c.1
    let a := useful_of (Head.right r db dc) ctx
    let b := useful_of db (ctx.rightB r dc)
    exact Context.rightC (h := rules h start) (B := ⟨B,b⟩) (ih a) r (lift_tree db b)
  | @wrapB A p t s B C x y ctx r dc ih =>
    intro b
    obtain ⟨u,v,db⟩ := b.1
    let a := useful_of (Head.wrap r db dc) ctx
    let c := useful_of dc (ctx.wrapC r db)
    exact Context.wrapB (h := rules h start) (C := ⟨C,c⟩) (ih a) r (lift_tree dc c)
  | @wrapC A p t s B C u v ctx r db ih =>
    intro c
    obtain ⟨x,y,dc⟩ := c.1
    let a := useful_of (Head.wrap r db dc) ctx
    let b := useful_of db (ctx.wrapB r dc)
    exact Context.wrapC (h := rules h start) (B := ⟨B,b⟩) (ih a) r (lift_tree db b)

noncomputable def chooseBases (allUseful : ∀ A, Useful h start A) : Bases h start where
  fst A := (allUseful A).1.choose
  snd A := (allUseful A).1.choose_spec.choose
  tree A := (allUseful A).1.choose_spec.choose_spec
  pre A := (allUseful A).2.choose
  gap A := (allUseful A).2.choose_spec.choose
  post A := (allUseful A).2.choose_spec.choose_spec.choose
  ctx A := (allUseful A).2.choose_spec.choose_spec.choose_spec

theorem useful_after_reduction (rootOk : Useful h start start) (A : Node h start) :
    Useful (rules h start) ⟨start,rootOk⟩ A := by
  obtain ⟨⟨u,v,d⟩,⟨p,t,s,ctx⟩⟩ := A.property
  exact ⟨⟨u,v,lift_tree d A.property⟩, ⟨p,t,s,lift_context rootOk ctx A.property⟩⟩

noncomputable def bases (rootOk : Useful h start start) : Bases (rules h start) ⟨start,rootOk⟩ :=
  chooseBases (useful_after_reduction rootOk)

theorem root_useful [GroupLaw G] {ev : T → G} (wp : WordProblem ev h start) : Useful h start start := by
  obtain ⟨u,v,d,_⟩ := (wp []).mpr rfl
  exact useful_of d Context.root

theorem preserves_word_problem [GroupLaw G] {ev : T → G} (wp : WordProblem ev h start) :
    WordProblem ev (rules h start) ⟨start,root_useful wp⟩ := by
  intro w
  constructor
  · rintro ⟨u,v,d,eq⟩
    exact (wp w).mp ⟨u,v,erase d,eq⟩
  · intro unit
    obtain ⟨u,v,d,eq⟩ := (wp w).mpr unit
    exact ⟨u,v,lift_tree d (root_useful wp),eq⟩

private noncomputable def node? (h : HeadRules N T) (start A : N) : Option (Node h start) := by
  classical
  exact if good : Useful h start A then some ⟨A,good⟩ else none

private theorem node_some (v : Node h start) : node? h start v.val = some v := by
  classical
  simp [node?, v.property]

private theorem node_value {a : N} {v : Node h start} (mem : node? h start a = some v) : a = v.val := by
  classical
  by_cases good : Useful h start a
  · simpa [node?, good] using congrArg (Option.map Subtype.val) mem
  · simp [node?, good] at mem

noncomputable def vertices (vs : List N) : List (Node h start) := vs.filterMap (node? h start)

theorem cover_vertices (vs : List N) (covers : ∀ a, a ∈ vs) (v : Node h start) :
    v ∈ vertices vs := List.mem_filterMap.mpr ⟨v.val, covers _, node_some v⟩

def forgetProduction : Production (Node h start) T → Production N T
  | .term A a b => .term A.val a b
  | .left A B C => .left A.val B.val C.val
  | .right A B C => .right A.val B.val C.val
  | .wrap A B C => .wrap A.val B.val C.val

private noncomputable def trimProduction (h : HeadRules N T) (start : N) :
    Production N T → Option (Production (Node h start) T)
  | .term A a b => return .term (← node? h start A) a b
  | .left A B C => return .left (← node? h start A) (← node? h start B) (← node? h start C)
  | .right A B C => return .right (← node? h start A) (← node? h start B) (← node? h start C)
  | .wrap A B C => return .wrap (← node? h start A) (← node? h start B) (← node? h start C)

private theorem trim_forget (r : Production (Node h start) T) :
    trimProduction h start (forgetProduction r) = some r := by
  cases r <;> simp [trimProduction, forgetProduction, node_some]

private theorem forget_trim {r : Production N T} {s : Production (Node h start) T}
    (eq : trimProduction h start r = some s) : r = forgetProduction s := by
  cases r with
  | term A a b =>
    cases e : node? h start A with
    | none => simp [trimProduction, e] at eq
    | some v =>
      simp [trimProduction, e] at eq; subst s; rw [node_value e]; rfl
  | left A B C | right A B C | wrap A B C =>
    cases ha : node? h start A <;> cases hb : node? h start B <;> cases hc : node? h start C <;>
      simp [trimProduction, ha, hb, hc] at eq
    subst s; rw [node_value ha, node_value hb, node_value hc]; rfl

noncomputable def book (original : FiniteRules h) : FiniteRules (rules h start) where
  all := original.all.filterMap (trimProduction h start)
  member_iff r := by
    have valid : (forgetProduction r).Valid h ↔ r.Valid (rules h start) := by cases r <;> rfl
    constructor
    · intro mem
      obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp mem
      rw [forget_trim eq] at hp
      exact valid.mp ((original.member_iff _).mp hp)
    · intro hr
      exact List.mem_filterMap.mpr ⟨_, (original.member_iff _).mpr (valid.mpr hr), trim_forget r⟩

end TreeAdjoiningLanguages.ReducedHead
