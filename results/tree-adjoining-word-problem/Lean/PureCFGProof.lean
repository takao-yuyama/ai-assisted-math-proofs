import PureCFGCore
import PureCFGInput
namespace TreeAdjoiningWordProblem.PureCFGProof
open TreeAdjoiningLanguages.ElementaryTAG TreeAdjoiningWordProblem.ElementaryTAGSteps TreeAdjoiningLanguages.HeadFiniteFibers TreeAdjoiningWordProblem.PureCFGCore
variable {C I T : Type}

def FreeSite (s : Site C I) : Prop := s.obligatory = false ∧ ∀ i, s.allow i

def FreeForest : {c : Option C} → Forest C I T c → Prop
  | _,.leaf _ => True
  | _,.foot s => FreeSite s
  | _,.before l r | _,.after l r => FreeForest l ∧ FreeForest r
  | _,.node s b => FreeSite s ∧ FreeForest b

def Pure (g : Grammar C I T) : Prop :=
  (∀ t ∈ g.initial, FreeSite t.root ∧ FreeForest t.children) ∧
  (∀ i, FreeSite (g.auxiliary i).root ∧ FreeForest (g.auxiliary i).children)

def _root_.TreeAdjoiningWordProblem.IsPureTAL (L : List T → Prop) : Prop :=
  ∃ (c i : Nat) (g : Grammar (Fin c) (Fin i) T), Pure g ∧ (∀ t ∈ g.initial, t.root.cat=g.start) ∧ ∀ w, TreeAdjoiningLanguages.ElementaryTAG.Language g w ↔ L w

theorem isTAL_of_isPureTAL (h : IsPureTAL L) : IsTAL L := by
  obtain ⟨c,i,g,_,_,exact⟩ := h
  exact ⟨c,i,g,exact⟩

def rooted [DecidableEq C] (g : Grammar C I T) : Grammar C I T :=
  {g with initial := g.initial.filter fun t => decide (t.root.cat=g.start)}

theorem rooted_initial [DecidableEq C] (g : Grammar C I T) :
    ∀ t ∈ (rooted g).initial, t.root.cat=(rooted g).start :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

theorem rooted_pure [DecidableEq C] {g : Grammar C I T} (h : Pure g) : Pure (rooted g) :=
  ⟨fun t ht => h.1 t (List.mem_filter.mp ht).1,h.2⟩

private theorem transport {g g' : Grammar C I T} (equal : g.auxiliary=g'.auxiliary)
    {f e r} (d : @Derived C I T g f e r) : Derived g' e r := by
  cases g with
  | mk s initial aux =>
    cases g' with
    | mk s' initial' aux' =>
      change aux=aux' at equal
      subst aux'
      induction d with
      | leaf => exact .leaf
      | before _ _ ih jh => exact .before ih jh
      | after _ _ ih jh => exact .after ih jh
      | foot ok => exact .foot ok
      | node ok _ ih => exact .node ok ih
      | footAdj can _ ih => exact .footAdj can ih
      | nodeAdj can _ _ ih jh => exact .nodeAdj can ih jh

theorem rooted_language [DecidableEq C] (g : Grammar C I T) (w : List T) :
    TreeAdjoiningLanguages.ElementaryTAG.Language (rooted g) w ↔ TreeAdjoiningLanguages.ElementaryTAG.Language g w := by
  constructor
  · rintro ⟨t,ht,rt,r,der,fr⟩
    exact ⟨t,(List.mem_filter.mp ht).1,rt,r,transport (g := rooted g) (g' := g) rfl der,fr⟩
  · rintro ⟨t,ht,rt,r,der,fr⟩
    exact ⟨t,List.mem_filter.mpr ⟨ht,by simpa using rt⟩,rt,r,transport (g := g) (g' := rooted g) rfl der,fr⟩

private theorem free_site (c : C) : FreeSite (site c : Site C I) := ⟨rfl,fun _ => trivial⟩

private theorem free_full (α : List T) (t : Tree C) : FreeForest (full (I := I) α t) := by
  induction t with
  | leaf => exact ⟨free_site _,trivial⟩
  | fork n l r ih jh => exact ⟨free_site _,ih,jh⟩

private theorem free_branch (α : List T) (f : Frame C) {k : Forest C I T (some c)} (ok : FreeForest k) :
    FreeForest (branch α f k) := by
  cases f with
  | left n r => exact ⟨ok,free_full _ _⟩
  | right n l => exact ⟨free_full _ _,ok⟩

private theorem free_context (α : List T) (c : C) (fs : List (Frame C)) :
    FreeForest (context (I := I) α c fs) := by
  induction fs with
  | nil => exact free_site c
  | cons f fs ih => exact ⟨free_site _,free_branch _ _ ih⟩

theorem grammar_pure (α : List T) (s : C) (init : List (Tree C)) (book : List (Code C)) :
    Pure (grammar α s init book) := by
  constructor
  · intro t ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    have h := free_full (I := Fin book.length) α p
    rw [full_eq] at h
    exact h
  · intro i
    exact ⟨free_site _,free_branch _ _ (free_context _ _ _)⟩

private def output (α : List T) : Tree C → Raw C T
  | .leaf n a _ => .node n (.leaf (terminal α a))
  | .fork n l r => .node n (.beside (output α l) (output α r))

private theorem finished (α : List T) (t : Tree C) : Finished (live (I := I) α t) (output α t) := by
  induction t with
  | leaf => exact .site rfl (.node .leaf)
  | fork n l r ih jh => exact .site rfl (.node (.beside ih jh))

private theorem output_front (α : List T) (t : Tree C) :
    (output α t).front [] = TreeAdjoiningWordProblem.CFGrammarInput.yield α t := by
  induction t with
  | leaf n a b => simp only [output,Raw.front,TreeAdjoiningWordProblem.CFGrammarInput.yield,terminal]; split <;> rfl
  | fork n l r ih jh => simp [output,Raw.front,TreeAdjoiningWordProblem.CFGrammarInput.yield,ih,jh]

private theorem unique_finished {x : Live C I T} (h : Finished x r) (h' : Finished x s) : r=s := by
  induction h generalizing s with
  | leaf | hole => cases h'; rfl
  | beside _ _ ih jh => cases h' with | beside l r => rw [ih l,jh r]
  | node _ ih => cases h' with | node go => rw [ih go]
  | site _ _ ih => cases h' with | site _ go => exact ih go

private theorem steps_preserve {α : List T} {start : C} {init : List (Tree C)}
    {book : List (Code C)} {h : Rules C} (good : ∀ q ∈ book, Good h q)
    {x z} (p : Steps (grammar α start init book) x z) (t : Tree C) (ok : Valid h t) (e : x=live α t) :
    ∃ u, Valid h u ∧ tag u = tag t ∧ z=live α u := by
  induction p generalizing t with
  | refl => exact ⟨t,ok,rfl,e⟩
  | next edge _ ih =>
    rw [e] at edge
    obtain ⟨u,vu,tu,ey⟩ := live_step good t ok edge
    obtain ⟨v,vv,tv,ez⟩ := ih u vu ey
    exact ⟨v,vv,tv.trans tu,ez⟩

private theorem sound {α : List T} {start : C} {init : List (Tree C)} {book : List (Code C)}
    {h : Rules C} (initial : ∀ t ∈ init, Valid h t) (good : ∀ q ∈ book, Good h q)
    (yes : TreeAdjoiningLanguages.ElementaryTAG.Language (grammar α start init book) w) :
    ∃ t, tag t = start ∧ Valid h t ∧ TreeAdjoiningWordProblem.CFGrammarInput.yield α t = w := by
  obtain ⟨e,mem,root,raw,derived,front⟩ := yes
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  obtain ⟨z,path,finish⟩ := TreeAdjoiningWordProblem.ElementaryTAGSteps.complete derived
  have eq : encode (.node (initTree α t).root (initTree α t).children) =
      (live α t : Live C (Fin book.length) T) := by rw [live,full_eq]; rfl
  obtain ⟨u,vu,tu,rfl⟩ := steps_preserve good path t (initial t ht) eq
  have out := unique_finished (finished α u) finish
  exact ⟨u,tu.trans root,vu,(output_front α u).symm.trans ((congrArg (Raw.front []) out).trans front)⟩

def CoversBook (h : Rules C) (init : List (Tree C)) (book : List (Code C)) : Prop :=
  ∀ t, Valid h t → t ∈ init ∨
    ∃ pre q s, q ∈ book ∧ t=fill pre (fill (frames q) s) ∧ q.1.label=tag s ∧
      Valid h (fill pre s) ∧ nodes (fill pre s)<nodes t

private theorem chain {g : Grammar C I T} (p : Steps g x y) (q : Steps g y z) : Steps g x z := by
  induction p with
  | refl => exact q
  | next h _ ih => exact .next h (ih q)

private theorem generate_path {α : List T} {start : C} {init : List (Tree C)} {book : List (Code C)}
    {h : Rules C} (covers : CoversBook h init book) (t : Tree C) (valid : Valid h t) :
    ∃ old ∈ init, tag old=tag t ∧
      Steps (grammar α start init book) (live α old) (live α t) := by
  rcases covers t valid with mem | ⟨pre,q,s,hq,form,same,shortValid,short⟩
  · exact ⟨t,mem,rfl,.refl⟩
  · obtain ⟨old,hold,tagOld,path⟩ := generate_path (α := α) (start := start) covers _ shortValid
    have eq : tag (fill (frames q) s) = tag s := (tag_put q.1 _).trans same
    refine ⟨old,hold,?_,?_⟩
    · rw [form]
      exact tagOld.trans (replace_tag eq.symm pre)
    · rw [form]
      apply chain path
      exact .next (lift_step α pre (adjoin_at α start init book q hq s same)) .refl
termination_by nodes t

private theorem complete {α : List T} {start : C} {init : List (Tree C)} {book : List (Code C)}
    {h : Rules C} (covers : CoversBook h init book) (t : Tree C) (root : tag t=start) (valid : Valid h t) :
    TreeAdjoiningLanguages.ElementaryTAG.Language (grammar α start init book) (TreeAdjoiningWordProblem.CFGrammarInput.yield α t) := by
  obtain ⟨old,mem,tagOld,path⟩ := generate_path (α := α) (start := start) covers t valid
  refine ⟨initTree α old,List.mem_map.mpr ⟨old,mem,rfl⟩,tagOld.trans root,output α t,?_,output_front _ _⟩
  apply TreeAdjoiningWordProblem.ElementaryTAGSteps.sound _ (finished α t)
  simpa only [live,full_eq,initTree] using path

theorem language_iff {α : List T} {start : C} {init : List (Tree C)} {book : List (Code C)}
    {h : Rules C} (initial : ∀ t ∈ init, Valid h t) (good : ∀ q ∈ book, Good h q)
    (covers : CoversBook h init book) (w : List T) :
    TreeAdjoiningLanguages.ElementaryTAG.Language (grammar α start init book) w ↔
      ∃ t, tag t=start ∧ Valid h t ∧ TreeAdjoiningWordProblem.CFGrammarInput.yield α t=w := by
  constructor
  · exact sound initial good
  · rintro ⟨t,root,valid,rfl⟩; exact complete covers t root valid

end TreeAdjoiningWordProblem.PureCFGProof
