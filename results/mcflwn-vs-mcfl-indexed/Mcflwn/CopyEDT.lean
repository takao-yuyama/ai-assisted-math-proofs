import Mcflwn.Linear
import Mathlib.Data.Set.Finite.Basic
import Edt0lWordProblem.Definitions

/-! The two halves always receive the same table. A wrong choice produces
a permanent nonterminal, and finished words are fixed by every table. -/
namespace Mcflwn.CopyEDT

open Letter Block Edt0lWordProblem

abbrev N := Option (Option (Letter ⊕ Linear.State))
abbrev Form := List (Letter ⊕ N)
abbrev Production := {r : Linear.Rule // r ∈ Linear.rules}

inductive Table
  | tree | error | grow | output
  | rule (r : Production)

instance : Finite Production := Linear.rules.finite_toSet.to_subtype

instance : Finite Table := Finite.of_surjective
  (fun x : Fin 4 ⊕ Production => match x with
    | .inl 0 => .tree
    | .inl 1 => .error
    | .inl 2 => .grow
    | .inl _ => .output
    | .inr r => .rule r)
  (by
    intro x
    cases x with
    | tree => exact ⟨.inl 0,rfl⟩
    | error => exact ⟨.inl 1,rfl⟩
    | grow => exact ⟨.inl 2,rfl⟩
    | output => exact ⟨.inl 3,rfl⟩
    | rule r => exact ⟨.inr r,rfl⟩)

def start : Letter ⊕ N := .inr (some none)
def fail : Letter ⊕ N := .inr none
def work (l : Letter) : Letter ⊕ N := .inr (some (some (.inl l)))
def active (s : Linear.State) : Letter ⊕ N := .inr (some (some (.inr s)))
def lit (w : Word) : Form := w.map Sum.inl
def pair (w : Form) : Form := w ++ [.inl sep] ++ w
def ctx (u : Word) (s : Linear.State) (v : Word) : Form := lit u ++ [active s] ++ lit v

def grow : Letter → Word
  | o => [o,a]
  | c => [c,a]
  | e => [o,a,b,e,e,c,a,b]
  | l => [l]

def body (r : Linear.Rule) : Form :=
  lit r.lhs ++ (r.next.toList.map active) ++ lit r.rhs

def image : Table → Letter ⊕ N → Form
  | _, .inl l => [.inl l]
  | .tree, .inr (some none) => pair [work e]
  | .error, .inr (some none) => pair [active .root]
  | .grow, .inr (some (some (.inl l))) => (grow l).map work
  | .output, .inr (some (some (.inl l))) => [.inl l]
  | .rule r, .inr (some (some (.inr s))) => if s = r.val.src then body r.val else [fail]
  | _, _ => [fail]

def applyTable (t : Table) (w : Form) : Form := w.flatMap (image t)

@[simp] theorem applyTable_append (t : Table) (x y : Form) :
    applyTable t (x ++ y) = applyTable t x ++ applyTable t y := List.flatMap_append

@[simp] theorem applyTable_lit (t : Table) (w : Word) : applyTable t (lit w) = lit w := by
  simp [applyTable,lit,List.flatMap_map,image]
  induction w <;> simp_all

@[simp] theorem applyTable_pair (t : Table) (w : Form) : applyTable t (pair w) = pair (applyTable t w) := by
  simp only [pair,applyTable_append]
  rfl

theorem fail_mem_applyTable (t : Table) {w : Form} (hw : fail ∈ w) : fail ∈ applyTable t w :=
  List.mem_flatMap.mpr ⟨fail,hw,by cases t <;> simp [fail,image]⟩

theorem flatMap_grow_code (x : Block) :
    (code x).flatMap grow = code (match x with
      | opening i => opening (i+1)
      | closing i => closing (i+1)
      | leaf => opening 1) ++ (if x = leaf then [e,e] ++ code (closing 1) else []) := by
  have h (i : ℕ) : (run i).flatMap grow = run i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [run,List.replicate_succ,List.flatMap_cons,grow,List.singleton_append] at ih ⊢
                   rw [ih]
  cases x <;> simp [code,List.flatMap_append,h,grow]
  all_goals simp [run,List.replicate_succ]

theorem flatMap_grow_perfectWord (n : ℕ) : (perfectWord n).flatMap grow = perfectWord (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [perfectWord_succ, perfectWord_succ (n+1), List.flatMap_append, List.flatMap_append, List.flatMap_append,
      ih, flatMap_grow_code, flatMap_grow_code]
    simp

theorem applyTable_grow (n : ℕ) : applyTable .grow ((perfectWord n).map work) = (perfectWord (n+1)).map work := by
  rw [← flatMap_grow_perfectWord, List.map_flatMap]
  simp [applyTable,List.flatMap_map,work,image]

theorem applyTable_output (w : Word) : applyTable .output (w.map work) = lit w := by
  simp [applyTable,List.flatMap_map,work,image,lit]
  induction w <;> simp_all

theorem applyTable_rule (r : Production) :
    applyTable (.rule r) [active r.val.src] = body r.val := by simp [applyTable, active, image]

def execute (ts : List Table) (w : Form) : Form := ts.foldl (fun v t => applyTable t v) w

theorem execute_pair (ts : List Table) (w : Form) :
    execute ts (pair w) = pair (execute ts w) := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih =>
    change execute ts (applyTable t (pair w)) = pair (execute ts (applyTable t w))
    rw [applyTable_pair, ih]

theorem execute_ctx (ts : List Table) (u v : Word) (w : Form) :
    execute ts (lit u ++ w ++ lit v) = lit u ++ execute ts w ++ lit v := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih =>
    change execute ts (applyTable t (lit u ++ w ++ lit v)) = lit u ++ execute ts (applyTable t w) ++ lit v
    rw [applyTable_append,applyTable_append,applyTable_lit,applyTable_lit,ih]

theorem exists_execute_eq_lit_of_builds {s : Linear.State} {w : Word} (h : Linear.Builds s w) :
    ∃ ts, execute ts [active s] = lit w := by
  induction h with
  | stop r hr he =>
    refine ⟨[.rule ⟨r,hr⟩], ?_⟩
    change applyTable (.rule ⟨r,hr⟩) [active r.src] = _
    rw [applyTable_rule ⟨r,hr⟩]
    simp [body,he,lit]
  | step r hr he _ ih =>
    obtain ⟨ts,ht⟩ := ih
    refine ⟨.rule ⟨r,hr⟩ :: ts, ?_⟩
    change execute ts (applyTable (.rule ⟨r,hr⟩) [active r.src]) = _
    rw [applyTable_rule ⟨r,hr⟩]
    simp only [body,he,Option.toList_some,List.map_cons,List.map_nil,execute_ctx,ht]
    simp [lit]

theorem exists_execute_eq_lit_perfectWord (n : ℕ) : ∃ ts, execute ts [work e] = lit (perfectWord n) := by
  have h (k : ℕ) : ∃ ts, execute ts [work e] = (perfectWord k).map work := by
    induction k with
    | zero => exact ⟨[],rfl⟩
    | succ k ih =>
      obtain ⟨ts,ht⟩ := ih
      exact ⟨ts ++ [.grow], by
        rw [execute,List.foldl_append]
        change applyTable .grow (execute ts _) = _
        rw [ht,applyTable_grow]⟩
  obtain ⟨ts,ht⟩ := h n
  refine ⟨ts ++ [.output], ?_⟩
  rw [execute,List.foldl_append]
  change applyTable .output (execute ts _) = _
  rw [ht,applyTable_output]
inductive Invariant : Form → Prop
  | initial : Invariant [start]
  | failed {w} : fail ∈ w → Invariant w
  | tree (n : ℕ) : Invariant (pair ((perfectWord n).map work))
  | linear (u : Word) (s : Linear.State) (v : Word)
      (h : ∀ w, Linear.Builds s w → u ++ w ++ v ∈ errorLanguage) : Invariant (pair (ctx u s v))
  | terminal (w : Word) (h : w ∈ baseLanguage) : Invariant (pair (lit w))

theorem fail_pair {w : Form} (h : fail ∈ w) : Invariant (pair w) :=
  .failed (by simp [pair,h])

theorem Invariant.applyTable {w : Form} (h : Invariant w) (d : Table) : Invariant (applyTable d w) := by
  cases h with
  | initial =>
    cases d with
    | tree => exact .tree 0
    | error => exact .linear [] .root [] (fun w h => by simpa using (Linear.builds_root_iff _).mp h)
    | grow | output | rule => exact .failed (by simp [CopyEDT.applyTable,start,image])
  | failed h => exact .failed (fail_mem_applyTable _ h)
  | tree n =>
    rw [applyTable_pair]
    cases d with
    | grow => rw [applyTable_grow]; exact .tree _
    | output => rw [applyTable_output]; exact .terminal _ (.inl ⟨_,tree_perfect n,rfl⟩)
    | tree | error | rule =>
      apply fail_pair
      apply List.mem_flatMap.mpr
      have h : (perfectWord n).map work ≠ [] := by
        cases n <;> simp [perfectWord,perfect,code]
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨_,hx,by simp [work,image]⟩
  | terminal w h =>
    rw [applyTable_pair,applyTable_lit]
    exact .terminal w h
  | linear u s v h =>
    rw [applyTable_pair, ctx, applyTable_append, applyTable_append, applyTable_lit, applyTable_lit]
    cases d with
    | rule r =>
      by_cases he : s = r.val.src
      · subst s
        rw [applyTable_rule]
        cases hn : r.val.next with
        | none =>
          have h' := h _ (.stop r.val r.property hn)
          have ht := Invariant.terminal _ (Or.inr h' : u ++ (r.val.lhs ++ r.val.rhs) ++ v ∈ baseLanguage)
          simpa [body,hn,lit] using ht
        | some q =>
          have ht := Invariant.linear (u ++ r.val.lhs) q (r.val.rhs ++ v) (fun x hx => by
            simpa [List.append_assoc] using h _ (.step r.val r.property hn hx))
          simpa [body,hn,ctx,lit] using ht
      · exact fail_pair (by simp [CopyEDT.applyTable,image,active,he])
    | tree | error | grow | output => exact fail_pair (by simp [CopyEDT.applyTable,image,active])

theorem inv_execute_start (ts : List Table) : Invariant (execute ts [start]) := by
  induction ts using List.reverseRecOn with
  | nil => exact .initial
  | append_singleton ts d ih =>
    rw [execute,List.foldl_append]
    exact Invariant.applyTable ih d

theorem mem_copyLanguage_of_inv_lit {w : Word} (h : Invariant (lit w)) : w ∈ copyLanguage := by
  generalize he : lit w = v at h
  cases h with
  | initial => simp [lit,start] at he
  | failed h => rw [← he] at h; simp [fail,lit] at h
  | tree n =>
    have hm : work e ∈ pair ((perfectWord n).map work) := by
      have h : e ∈ perfectWord n := List.count_pos_iff.mp (by change 0 < leaves (perfectWord n); rw [leaves_perfectWord]; exact Nat.pow_pos (by decide))
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))
    rw [← he] at hm
    simp [work,lit] at hm
  | linear u s v _ =>
    have hm : active s ∈ pair (ctx u s v) := by simp [pair,ctx]
    rw [← he] at hm
    simp [active,lit] at hm
  | terminal v hv =>
    have he' : lit w = lit (double v) := by simpa [lit,pair,double] using he
    have eq := List.map_injective_iff.mpr Sum.inl_injective he'
    exact ⟨v,hv,eq.symm⟩

theorem exists_execute_eq_lit {w : Word} (h : w ∈ copyLanguage) : ∃ ts, execute ts [start] = lit w := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [baseLanguage_eq_perfectLanguage_union_errorLanguage] at hv
  have h : ∃ d ts, execute ts (applyTable d [start]) = pair (lit v) := by
    rcases hv with ⟨n,rfl⟩ | h
    · obtain ⟨ts,ht⟩ := exists_execute_eq_lit_perfectWord n
      exact ⟨.tree,ts,by change execute ts (pair [work e]) = _; rw [execute_pair,ht]⟩
    · obtain ⟨ts,ht⟩ := exists_execute_eq_lit_of_builds (Linear.builds_of_mem_errorLanguage h)
      exact ⟨.error,ts,by change execute ts (pair [active .root]) = _; rw [execute_pair,ht]⟩
  obtain ⟨d,ts,ht⟩ := h
  refine ⟨d::ts, ?_⟩
  change execute ts (applyTable d [start]) = _
  simpa [lit,pair,double] using ht

abbrev system : System Letter where
  Nonterminal := N
  Table := Table
  finiteNonterminal := inferInstance
  finiteTable := inferInstance
  start := some none
  table t := FreeMonoid.lift (fun x => FreeMonoid.ofList (image t x))
  fix_terminal _ _ := rfl

theorem toList_table_ofList (t : Table) (w : Form) :
    (system.table t (FreeMonoid.ofList w)).toList = applyTable t w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [FreeMonoid.ofList_cons,map_mul,FreeMonoid.toList_mul,ih]
    rfl

theorem toList_derive (ts : List Table) :
    (system.derive ts).toList = execute ts [start] := by
  induction ts using List.reverseRecOn with
  | nil => rfl
  | append_singleton ts d ih =>
    rw [System.derive_append_singleton, execute, List.foldl_append]
    change (system.table d (system.derive ts)).toList = applyTable d (execute ts _)
    rw [← ih, ← toList_table_ofList, FreeMonoid.ofList_toList]

theorem mem_language_iff : ∀ w, w ∈ system.language ↔ w ∈ copyLanguage := by
  intro w
  rw [System.mem_language]
  constructor
  · rintro ⟨ts,h⟩
    have ht := inv_execute_start ts
    rw [← toList_derive,h,FreeMonoid.toList_map,FreeMonoid.toList_ofList] at ht
    exact mem_copyLanguage_of_inv_lit ht
  · intro h
    obtain ⟨ts,ht⟩ := exists_execute_eq_lit h
    exact ⟨ts,FreeMonoid.toList.injective (by rw [toList_derive,ht,FreeMonoid.toList_map,FreeMonoid.toList_ofList]; rfl)⟩

end Mcflwn.CopyEDT
