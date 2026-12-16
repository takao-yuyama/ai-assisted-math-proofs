import DifferenceRecipes
import HeadSimulation

/-! Realized first components and successful middle words of a head grammar. -/
namespace MullerSchupp.GrammarDifferences
open MullerSchupp.GroupComparisons MullerSchupp.PathGrowth MullerSchupp.DifferenceRecipes MullerSchupp.HeadSimulation
variable {N T G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

def read (ev : T → G) : Word T → G
  | [] => 𝟙
  | a :: w => ev a ⋆ read ev w

@[simp] theorem read_nil (ev : T → G) : read ev [] = 𝟙 := rfl

@[simp] theorem read_append (ev : T → G) (u v : Word T) :
    read ev (u ++ v) = read ev u ⋆ read ev v := by
  induction u with
  | nil => simp [read]
  | cons a u ih => simp [read, ih, GroupLaw.assoc]

def evaluation (ev : T → G) : Evaluation T G :=
  ⟨𝟙, GroupLaw.mul, read ev, rfl, read_append ev⟩

/-- A path from the root to the hole. Each rule stores a fully realized sibling.
A completion has the yield prefix ++ first ++ middle ++ second ++ suffix. -/
inductive Context (h : HeadRules N T) (start : N) : N → Word T → Word T → Word T → Prop where
  | root : Context h start start [] [] []
  | leftB : Context h start A p t s → h.left A B C → Head h C x y →
      Context h start B p [] (x ++ t ++ y ++ s)
  | leftC : Context h start A p t s → h.left A B C → Head h B u v →
      Context h start C (p ++ u ++ v) t s
  | rightB : Context h start A p t s → h.right A B C → Head h C x y →
      Context h start B p t (x ++ y ++ s)
  | rightC : Context h start A p t s → h.right A B C → Head h B u v →
      Context h start C (p ++ u ++ t ++ v) [] s
  | wrapB : Context h start A p t s → h.wrap A B C → Head h C x y →
      Context h start B p (x ++ t ++ y) s
  | wrapC : Context h start A p t s → h.wrap A B C → Head h B u v →
      Context h start C (p ++ u) t (v ++ s)

theorem Context.plug {h : HeadRules N T} {start A : N} {p t s u v : Word T}
    (ctx : Context h start A p t s) (tree : Head h A u v) :
    ∃ l r, Head h start l r ∧ l ++ r = p ++ u ++ t ++ v ++ s := by
  induction ctx generalizing u v with
  | root => exact ⟨u, v, tree, by simp⟩
  | leftB _ rule sib ih =>
    obtain ⟨l,r,d,e⟩ := ih (Head.left rule tree sib)
    exact ⟨l,r,d, by simpa [List.append_assoc] using e⟩
  | leftC _ rule sib ih =>
    obtain ⟨l,r,d,e⟩ := ih (Head.left rule sib tree)
    exact ⟨l,r,d, by simpa [List.append_assoc] using e⟩
  | rightB _ rule sib ih =>
    obtain ⟨l,r,d,e⟩ := ih (Head.right rule tree sib)
    exact ⟨l,r,d, by simpa [List.append_assoc] using e⟩
  | rightC _ rule sib ih =>
    obtain ⟨l,r,d,e⟩ := ih (Head.right rule sib tree)
    exact ⟨l,r,d, by simpa [List.append_assoc] using e⟩
  | wrapB _ rule sib ih =>
    obtain ⟨l,r,d,e⟩ := ih (Head.wrap rule tree sib)
    exact ⟨l,r,d, by simpa [List.append_assoc] using e⟩
  | wrapC _ rule sib ih =>
    obtain ⟨l,r,d,e⟩ := ih (Head.wrap rule sib tree)
    exact ⟨l,r,d, by simpa [List.append_assoc] using e⟩

/-- A reduced grammar has a realization and a successful context for each symbol. -/
structure Bases (h : HeadRules N T) (start : N) where
  fst : N → Word T
  snd : N → Word T
  tree : ∀ A, Head h A (fst A) (snd A)
  pre : N → Word T
  gap : N → Word T
  post : N → Word T
  ctx : ∀ A, Context h start A (pre A) (gap A) (post A)

variable {h : HeadRules N T} {start : N}

def RootSound (ev : T → G) (h : HeadRules N T) (start : N) :=
  ∀ u v, Head h start u v → read ev (u ++ v) = 𝟙

def WordProblem (ev : T → G) (h : HeadRules N T) (start : N) :=
  ∀ w : Word T, (∃ u v, Head h start u v ∧ u ++ v = w) ↔ read ev w = 𝟙

theorem WordProblem.sound {ev : T → G} (exact : WordProblem ev h start) : RootSound ev h start :=
  fun u v d => (exact _).mp ⟨u,v,d,rfl⟩

variable (ev : T → G) (base : Bases h start)

abbrev U (A : N) := read ev (base.fst A)
abbrev V (A : N) := read ev (base.snd A)
abbrev T₀ (A : N) := read ev (base.gap A)

def firstDiff (A : N) (u : Word T) := ι (U ev base A) ⋆ read ev u
def gapDiff (A : N) (t : Word T) := read ev t ⋆ ι (T₀ ev base A)

def First (A : N) (z : G) := ∃ u v, Head h A u v ∧ firstDiff ev base A u = z
def Middle (A : N) (z : G) := ∃ p t s, Context h start A p t s ∧ gapDiff ev base A t = z
def H (A : N) := Generated (First ev base A)
def K (A : N) := Generated (Middle ev base A)

theorem first_one (A : N) : First ev base A 𝟙 :=
  ⟨_,_,base.tree A, by simp [firstDiff, U]⟩

theorem middle_one (A : N) : Middle ev base A 𝟙 :=
  ⟨_,_,_,base.ctx A, by simp [gapDiff, T₀]⟩

private theorem context_word {A : N} {p t s u v : Word T} (sound : RootSound ev h start)
    (ctx : Context h start A p t s) (tree : Head h A u v) :
    read ev (p ++ u ++ t ++ v ++ s) = 𝟙 := by
  obtain ⟨l,r,d,e⟩ := ctx.plug tree
  rw [← e]
  exact sound l r d

theorem sandwich {A : N} {p t s u v : Word T} (sound : RootSound ev h start)
    (ctx : Context h start A p t s) (tree : Head h A u v) :
    read ev u ⋆ (read ev t ⋆ read ev v) = U ev base A ⋆ (read ev t ⋆ V ev base A) := by
  have e := (context_word ev sound ctx tree).trans (context_word ev sound ctx (base.tree A)).symm
  have cut := congrArg (fun z => ι (read ev p) ⋆ (z ⋆ ι (read ev s))) e
  simpa [U, V, GroupLaw.assoc, inv_left, inv_left'] using cut

private theorem normalized {A : N} {p t s u v : Word T} (sound : RootSound ev h start)
    (ctx : Context h start A p t s) (tree : Head h A u v) :
    ι (read ev t) ⋆ (firstDiff ev base A u ⋆ read ev t) =
      V ev base A ⋆ ι (read ev v) := by
  have e := sandwich ev base sound ctx tree
  have cut := congrArg (fun z => ι (read ev t) ⋆ (ι (U ev base A) ⋆ (z ⋆ ι (read ev v)))) e
  simpa [firstDiff, GroupLaw.assoc, inv_left, inv_left'] using cut

theorem commutes_realized {A : N} {p t s u v : Word T} (sound : RootSound ev h start)
    (ctx : Context h start A p t s) (tree : Head h A u v) :
    firstDiff ev base A u ⋆ gapDiff ev base A t = gapDiff ev base A t ⋆ firstDiff ev base A u := by
  have e := (normalized ev base sound ctx tree).trans (normalized ev base sound (base.ctx A) tree).symm
  have cut := congrArg (fun z => read ev t ⋆ (z ⋆ ι (T₀ ev base A))) e
  simpa [gapDiff, T₀, GroupLaw.assoc, inv_left, inv_left'] using cut

private theorem centralizer (a : G) : SubgroupPredicate (fun x => x ⋆ a = a ⋆ x) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x y hx hy
    change x ⋆ y ⋆ a = a ⋆ (x ⋆ y)
    rw [GroupLaw.assoc, hy, ← GroupLaw.assoc, hx, GroupLaw.assoc]
  · intro x hx
    have e := congrArg (fun z => ι x ⋆ (z ⋆ ι x)) hx
    symm
    simpa [GroupLaw.assoc, inv_left] using e

theorem difference_groups_commute {A : N} (sound : RootSound ev h start) {s q : G}
    (hs : H ev base A s) (hq : K ev base A q) : s ⋆ q = q ⋆ s := by
  apply hs (fun z => z ⋆ q = q ⋆ z) (centralizer q)
  rintro z ⟨u,v,d,rfl⟩
  apply Eq.symm
  apply hq _ (centralizer (firstDiff ev base A u))
  rintro z ⟨p,t,r,ctx,rfl⟩
  exact (commutes_realized ev base sound ctx d).symm

inductive Production (N T : Type) where
  | term (A : N) (a b : Option T)
  | left (A B C : N)
  | right (A B C : N)
  | wrap (A B C : N)

def Production.Valid (h : HeadRules N T) : Production N T → Prop
  | .term A a b => h.terminal A a b
  | .left A B C => h.left A B C
  | .right A B C => h.right A B C
  | .wrap A B C => h.wrap A B C

structure FiniteRules (h : HeadRules N T) where
  all : List (Production N T)
  member_iff : ∀ r, r ∈ all ↔ r.Valid h

def productionRules (rs : List (Production N T)) : HeadRules N T :=
  ⟨fun a x y => .term a x y ∈ rs, fun a b c => .left a b c ∈ rs,
   fun a b c => .right a b c ∈ rs, fun a b c => .wrap a b c ∈ rs⟩

def finiteProductionRules (rs : List (Production N T)) : FiniteRules (productionRules rs) :=
  ⟨rs, fun r => by cases r <;> rfl⟩

private theorem inv_one : ι (𝟙 : G) = 𝟙 := (inv_unique (GroupLaw.one_mul (𝟙 : G))).symm

private theorem left_flat {A B C : N} {u v : Word T} (sound : RootSound ev h start)
    (rule : h.left A B C) (tree : Head h B u v) : read ev u ⋆ read ev v = U ev base B ⋆ V ev base B := by
  have ctx := Context.leftB (base.ctx A) rule (base.tree C)
  simpa using sandwich ev base sound ctx tree

/-- The constant d of a left concatenation, right concatenation, or wrapping rule. -/
def ld (A B C : N) := ι (U ev base A) ⋆ ((U ev base B ⋆ V ev base B) ⋆ U ev base C)
def rd (A B : N) := ι (U ev base A) ⋆ U ev base B
def wd (A B C : N) := ι (U ev base A) ⋆ (U ev base B ⋆ U ev base C)

def firstRecipe : Production N T → Recipe N G
  | .term A a _ => .atom A (firstDiff ev base A a.toList)
  | .left A B C => .first A C (ld ev base A B C) 𝟙
  | .right A B _ => .first A B (rd ev base A B) 𝟙
  | .wrap A B C => .pair A B C (wd ev base A B C) (ι (U ev base C)) 𝟙

private theorem first_left {A B C : N} {u v : Word T} (x : Word T) (sound : RootSound ev h start)
    (rule : h.left A B C) (tree : Head h B u v) :
    firstDiff ev base A ((u ++ v) ++ x) = ld ev base A B C ⋆ conj 𝟙 (firstDiff ev base C x) := by
  rw [firstDiff, read_append, read_append, left_flat ev base sound rule tree]
  simp [ld, firstDiff, conj, inv_one, GroupLaw.assoc, inv_left']

private theorem first_right (A B : N) (u : Word T) :
    firstDiff ev base A u = rd ev base A B ⋆ conj 𝟙 (firstDiff ev base B u) := by
  simp [firstDiff, rd, conj, inv_one, GroupLaw.assoc, inv_left']

private theorem first_wrap (A B C : N) (u x : Word T) :
    firstDiff ev base A (u ++ x) = wd ev base A B C ⋆
      conj (ι (U ev base C)) (firstDiff ev base B u) ⋆ conj 𝟙 (firstDiff ev base C x) := by
  simp [firstDiff, wd, conj, inv_one, inv_invol, GroupLaw.assoc, inv_left']

def HGraph [DecidableEq N] (book : FiniteRules h) :=
  graph (book.all.map (firstRecipe ev base))

private theorem first_rule_realized (sound : RootSound ev h start) (r : Production N T)
    (rule : r.Valid h) : (firstRecipe ev base r).Closed (First ev base) := by
  cases r with
  | term A a b => exact ⟨_, _, .terminal rule, rfl⟩
  | left A B C =>
    rintro _ ⟨x,y,dc,rfl⟩
    exact ⟨_,_,.left rule (base.tree B) dc, first_left ev base x sound rule (base.tree B)⟩
  | right A B C =>
    rintro _ ⟨u,v,db,rfl⟩
    exact ⟨_,_,.right rule db (base.tree C), first_right ev base A B u⟩
  | wrap A B C =>
    rintro _ _ ⟨u,v,db,rfl⟩ ⟨x,y,dc,rfl⟩
    exact ⟨_,_,.wrap rule db dc, first_wrap ev base A B C u x⟩

theorem h_eq_pathGroup [DecidableEq N] (book : FiniteRules h) (sound : RootSound ev h start) :
    ∀ A, H ev base A = PathGroup (HGraph ev base book) A := by
  apply generated_eq_graph _ _ (first_one ev base)
  · intro r mem
    obtain ⟨prod, hp, rfl⟩ := List.mem_map.mp mem
    exact first_rule_realized ev base sound prod ((book.member_iff prod).mp hp)
  · rintro A _ ⟨u,v,tree,rfl⟩
    have useRule (r : Production N T) (ok : r.Valid h) :
        (firstRecipe ev base r).Closed (PathGroup (HGraph ev base book)) :=
      graph_closed (List.mem_map.mpr ⟨r, (book.member_iff r).mpr ok, rfl⟩)
    induction tree with
    | @terminal A a b rule => exact useRule (.term A a b) rule
    | @left A B C u v x y rule db dc ihB ihC =>
      rw [first_left ev base x sound rule db]
      exact useRule (.left A B C) rule _ ihC
    | @right A B C u v x y rule db dc ihB ihC =>
      rw [first_right ev base A B u]
      exact useRule (.right A B C) rule _ ihB
    | @wrap A B C u v x y rule db dc ihB ihC =>
      rw [first_wrap ev base A B C u x]
      exact useRule (.wrap A B C) rule _ _ ihB ihC

/-- Transport from the parent gap t to the child gap l t r; the right
translation is calculated relative to the actual chosen successful base gaps. -/
def carry (A B : N) (l r : G) : Recipe N G :=
  .last B A ((l ⋆ T₀ ev base A ⋆ r) ⋆ ι (T₀ ev base B)) l

def reset (A : N) : Recipe N G := .atom A (gapDiff ev base A [])

def gapRecipes : Production N T → List (Recipe N G)
  | .term .. => []
  | .left A B C => [reset ev base B, carry ev base A C 𝟙 𝟙]
  | .right A B C => [carry ev base A B 𝟙 𝟙, reset ev base C]
  | .wrap A B C => [carry ev base A B (U ev base C) (V ev base C), carry ev base A C 𝟙 𝟙]

def contextProgram (book : FiniteRules h) :=
  reset ev base start :: book.all.flatMap (gapRecipes ev base)

def KGraph [DecidableEq N] (book : FiniteRules h) := graph (contextProgram ev base book)

private theorem carry_value (A B : N) (t w : Word T) (l r : G)
    (update : read ev w = l ⋆ read ev t ⋆ r) :
    gapDiff ev base B w = conj l (gapDiff ev base A t) ⋆ ((l ⋆ T₀ ev base A ⋆ r) ⋆ ι (T₀ ev base B)) := by
  simp [gapDiff, update, conj, GroupLaw.assoc, inv_left]

private theorem carry_realized {A B : N} {l r : G}
    (update : ∀ p t s, Context h start A p t s → ∃ p' w s', Context h start B p' w s' ∧
      read ev w = l ⋆ read ev t ⋆ r) :
    (carry ev base A B l r).Closed (Middle ev base) := by
  rintro _ ⟨p,t,s,parent,rfl⟩
  obtain ⟨p',w,s',child,eq⟩ := update p t s parent
  exact ⟨_,_,_,child,carry_value ev base A B t w l r eq⟩

private theorem gap_rule_realized (prod : Production N T) (rule : prod.Valid h) (r : Recipe N G)
    (hr : r ∈ gapRecipes ev base prod) : r.Closed (Middle ev base) := by
  cases prod with
  | term => simp [gapRecipes] at hr
  | left A B C =>
    rcases (show r = reset ev base B ∨ r = carry ev base A C 𝟙 𝟙 by simpa [gapRecipes] using hr) with e | e
    · subst r; exact ⟨_,_,_, (base.ctx A).leftB rule (base.tree C), rfl⟩
    · subst r
      apply carry_realized
      intro p t s ctx
      exact ⟨_,_,_, ctx.leftC rule (base.tree B), by simp⟩
  | right A B C =>
    rcases (show r = carry ev base A B 𝟙 𝟙 ∨ r = reset ev base C by simpa [gapRecipes] using hr) with e | e
    · subst r
      apply carry_realized
      intro p t s ctx
      exact ⟨_,_,_, ctx.rightB rule (base.tree C), by simp⟩
    · subst r; exact ⟨_,_,_, (base.ctx A).rightC rule (base.tree B), rfl⟩
  | wrap A B C =>
    rcases (show r = carry ev base A B (U ev base C) (V ev base C) ∨
        r = carry ev base A C 𝟙 𝟙 by simpa [gapRecipes] using hr) with e | e
    · subst r
      apply carry_realized
      intro p t s ctx
      exact ⟨_,_,_, ctx.wrapB rule (base.tree C), by simp [U, V, GroupLaw.assoc]⟩
    · subst r
      apply carry_realized
      intro p t s ctx
      exact ⟨_,_,_, ctx.wrapC rule (base.tree B), by simp⟩

theorem k_eq_pathGroup [DecidableEq N] (book : FiniteRules h) (sound : RootSound ev h start) :
    ∀ A, K ev base A = PathGroup (KGraph ev base book) A := by
  apply generated_eq_graph _ _ (middle_one ev base)
  · intro r hr
    rcases List.mem_cons.mp hr with root | fromRule
    · subst r; exact ⟨[],[],[],.root,rfl⟩
    · obtain ⟨prod, hp, mem⟩ := List.mem_flatMap.mp fromRule
      exact gap_rule_realized ev base prod ((book.member_iff prod).mp hp) _ mem
  · rintro A _ ⟨p,t,s,ctx,rfl⟩
    have useRule (prod : Production N T) (valid : prod.Valid h) (r : Recipe N G)
        (inRule : r ∈ gapRecipes ev base prod) : r.Closed (PathGroup (KGraph ev base book)) :=
      graph_closed (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨prod, (book.member_iff _).mpr valid, inRule⟩))
    have pass (A B : N) (w : Word T)
        (rule : (carry ev base A B 𝟙 𝟙).Closed (PathGroup (KGraph ev base book)))
        (mem : PathGroup (KGraph ev base book) A (gapDiff ev base A w)) :
        PathGroup (KGraph ev base book) B (gapDiff ev base B w) := by
      rw [carry_value ev base A B w w 𝟙 𝟙 (by simp)]
      exact rule _ mem
    induction ctx with
    | root =>
      exact graph_closed (rs := contextProgram ev base book)
        (r := reset ev base start) (List.mem_cons_self ..)
    | @leftB A p t s B C x y parent rule sib ih =>
      exact useRule (.left A B C) rule (reset ev base B) (by simp [gapRecipes])
    | @leftC A p t s B C u v parent rule sib ih =>
      exact pass A C t (useRule (.left A B C) rule _ (by simp [gapRecipes])) ih
    | @rightB A p t s B C x y parent rule sib ih =>
      exact pass A B t (useRule (.right A B C) rule _ (by simp [gapRecipes])) ih
    | @rightC A p t s B C u v parent rule sib ih =>
      exact useRule (.right A B C) rule (reset ev base C) (by simp [gapRecipes])
    | @wrapB A p t s B C x y parent rule sib ih =>
      have actual : read ev (x ++ t ++ y) = U ev base C ⋆ read ev t ⋆ V ev base C := by
        simpa [GroupLaw.assoc] using sandwich ev base sound (parent.wrapC rule (base.tree B)) sib
      rw [carry_value ev base A B t _ _ _ actual]
      exact useRule (.wrap A B C) rule (carry ev base A B (U ev base C) (V ev base C))
        (by simp [gapRecipes]) _ ih
    | @wrapC A p t s B C u v parent rule sib ih =>
      exact pass A C t (useRule (.wrap A B C) rule _ (by simp [gapRecipes])) ih

/-- A child straddling both parent components. These are actual word placements
and actual root contexts, including placements with an empty component. -/
structure Crossing (h : HeadRules N T) (start A B : N) (L R L' R' : Word T) : Prop where
  trees : ∀ u v, Head h B u v → Head h A (L ++ u ++ R) (L' ++ v ++ R')
  contexts : ∀ p t s, Context h start A p t s →
    Context h start B (p ++ L) (R ++ t ++ L') (R' ++ s)

theorem crossing_left {A B C : N} {u v : Word T} (rule : h.left A B C) (b : Head h B u v) :
    Crossing h start A C (u ++ v) [] [] [] := by
  refine ⟨?_, ?_⟩
  · intro x y c; simpa using Head.left rule b c
  · intro p t s ctx; simpa [List.append_assoc] using ctx.leftC rule b

theorem crossing_right {A B C : N} {x y : Word T} (rule : h.right A B C) (c : Head h C x y) :
    Crossing h start A B [] [] [] (x ++ y) := by
  refine ⟨?_, ?_⟩
  · intro u v b; simpa using Head.right rule b c
  · intro p t s ctx; simpa [List.append_assoc] using ctx.rightB rule c

theorem crossing_wrap_outer {A B C : N} {x y : Word T} (rule : h.wrap A B C) (c : Head h C x y) :
    Crossing h start A B [] x y [] := by
  refine ⟨?_, ?_⟩
  · intro u v b; simpa using Head.wrap rule b c
  · intro p t s ctx; simpa using ctx.wrapB rule c

theorem crossing_wrap_inner {A B C : N} {u v : Word T} (rule : h.wrap A B C) (b : Head h B u v) :
    Crossing h start A C u [] [] v := by
  refine ⟨?_, ?_⟩
  · intro x y c; simpa using Head.wrap rule b c
  · intro p t s ctx; simpa using ctx.wrapC rule b

theorem Crossing.first_subgroup {A B : N} {L R L' R' : Word T}
    (cross : Crossing h start A B L R L' R') {x : G} (mem : H ev base B x) :
    H ev base A (conj (ι (read ev R)) x) := by
  apply Generated.conjugate _ _ mem
  rintro _ ⟨u,v,d,rfl⟩
  have baseline : H ev base A (firstDiff ev base A (L ++ base.fst B ++ R)) :=
    Generated.of ⟨_,_,cross.trees _ _ (base.tree B),rfl⟩
  have actual : H ev base A (firstDiff ev base A (L ++ u ++ R)) := Generated.of ⟨_,_,cross.trees _ _ d,rfl⟩
  have closed := Generated.closed (First ev base A)
  simpa [firstDiff, conj, U, inv_product, inv_invol, GroupLaw.assoc, inv_left, inv_left'] using
    closed.mult (closed.inverse baseline) actual

theorem Crossing.middle_subgroup {A B : N} {L R L' R' : Word T}
    (cross : Crossing h start A B L R L' R') {q : G} (mem : K ev base A q) :
    K ev base B (conj (read ev R) q) := by
  apply Generated.conjugate _ _ mem
  rintro _ ⟨p,t,s,ctx,rfl⟩
  have baseline : K ev base B (gapDiff ev base B (R ++ base.gap A ++ L')) :=
    Generated.of ⟨_,_,_,cross.contexts _ _ _ (base.ctx A),rfl⟩
  have actual : K ev base B (gapDiff ev base B (R ++ t ++ L')) :=
    Generated.of ⟨_,_,_,cross.contexts _ _ _ ctx,rfl⟩
  have closed := Generated.closed (Middle ev base B)
  simpa [gapDiff, conj, T₀, inv_product, inv_invol, GroupLaw.assoc, inv_left, inv_left'] using
    closed.mult actual (closed.inverse baseline)

theorem Crossing.base_gap {A B : N} {L R L' R' : Word T}
    (cross : Crossing h start A B L R L' R') :
    Middle ev base B ((read ev R ⋆ T₀ ev base A ⋆ read ev L') ⋆ ι (T₀ ev base B)) := by
  refine ⟨_,_,_,cross.contexts _ _ _ (base.ctx A), ?_⟩
  simp [gapDiff, T₀, GroupLaw.assoc]

theorem second_from_first {A : N} {u v : Word T} (sound : RootSound ev h start)
    (tree : Head h A u v) : read ev v =
      ι (T₀ ev base A) ⋆ (ι (firstDiff ev base A u) ⋆ (T₀ ev base A ⋆ V ev base A)) := by
  have e := sandwich ev base sound (base.ctx A) tree
  have cut := congrArg (fun z => ι (T₀ ev base A) ⋆ (ι (read ev u) ⋆ z)) e
  simpa [T₀, firstDiff, inv_product, inv_invol, GroupLaw.assoc, inv_left] using cut

/-- The all-radius alternative specialized to the actual two grammar subgroups. -/
theorem difference_growth [DecidableEq N] (book : FiniteRules h) (sound : RootSound ev h start)
    (vertices : List N) (covers : ∀ v, v ∈ vertices)
    (A : List G) (symmetric : ∀ a ∈ A, ι a ∈ A) (generates : ∀ x, ∃ n, Represents A x n)
    (v : N) (D : G → Prop) (which : D = H ev base v ∨ D = K ev base v)
    (nf : ¬ FinitelyGenerated D) :
    ∃ C > 0, ∀ R ≥ C, ∃ xs : List G, xs.Nodup ∧ 2 ^ (Nat.sqrt (R/C)-1) ≤ xs.length ∧
      ∀ x ∈ xs, D x ∧ (WordLength.ofAlphabet A symmetric generates).len x ≤ R := by
  rcases which with eq | eq
  · rw [eq, h_eq_pathGroup ev base book sound v] at nf ⊢
    exact finite_graph_word_growth _ vertices covers A symmetric generates v nf
  · rw [eq, k_eq_pathGroup ev base book sound v] at nf ⊢
    exact finite_graph_word_growth _ vertices covers A symmetric generates v nf

end MullerSchupp.GrammarDifferences
