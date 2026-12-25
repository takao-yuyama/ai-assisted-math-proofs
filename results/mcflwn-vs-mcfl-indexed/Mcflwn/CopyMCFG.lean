import Mcflwn.Linear
import WellNestedMCFG.Grammar

/-! Lift each rule of the tree and error grammars to two synchronized components. -/
namespace Mcflwn.CopyMCFG

open Letter Block WellNestedMCFG
abbrev Words := Tuple Letter

abbrev N := Option (Bool ⊕ Linear.State)
def tree : N := some (.inl false)
def inside : N := some (.inl true)
def lin (x : Linear.State) : N := some (.inr x)
def arity : N → ℕ
  | none => 1
  | some _ => 2

def startRule (x : N) : Rule Letter N :=
  ⟨none,[x],[[.inr (0,0),.inl sep,.inr (0,1)]]⟩

def basics : List (Rule Letter N) :=
  [startRule tree, startRule (lin .root),
   ⟨tree,[],[[.inl e],[.inl e]]⟩,
   ⟨tree,[inside],[[.inl o,.inr (0,0),.inl b],[.inl o,.inr (0,1),.inl b]]⟩,
   ⟨inside,[inside],[[.inl a,.inr (0,0),.inl a],[.inl a,.inr (0,1),.inl a]]⟩,
   ⟨inside,[tree,tree],[[.inl b,.inr (0,0),.inr (1,0),.inl c],
                         [.inl b,.inr (0,1),.inr (1,1),.inl c]]⟩]

def liftRule (r : Linear.Rule) : Rule Letter N :=
  let part (j : ℕ) : Term Letter := r.lhs.map Sum.inl ++
    (match r.next with | none => [] | some _ => [.inr (0,j)]) ++ r.rhs.map Sum.inl
  ⟨lin r.src, r.next.toList.map lin, [part 0, part 1]⟩

theorem liftRule_valid (r : Linear.Rule) : (liftRule r).Valid arity := by
  obtain ⟨p,u,q,v⟩ := r
  cases q <;> simp [liftRule, Rule.Valid, arity, lin, vars, bodyVariables,
    List.filterMap_map, List.zipIdx_cons]
  exact List.Perm.subperm (List.Perm.refl _)

def grammar : Grammar Letter N where
  arity := arity
  arity_pos := by intro x; cases x <;> simp [arity]
  start := none
  start_arity := rfl
  rules := {r | r ∈ basics ∨ r ∈ Linear.rules.map liftRule}
  rules_finite := (basics.finite_toSet.union (Linear.rules.map liftRule).finite_toSet)
  valid := by
    intro r hr
    rcases hr with hb | hl
    · simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨rfl, List.Perm.subperm ?_⟩
      all_goals first | exact List.Perm.refl _ | exact .cons _ (.swap _ _ _)
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp hl
      exact liftRule_valid s

def Spec : N → Words → Prop
  | none, ws => ∃ w ∈ baseLanguage, ws = [double w]
  | some (.inl false), ws => ∃ w ∈ treeLanguage, ws = [w,w]
  | some (.inl true), ws => ∃ i u v, u ∈ treeLanguage ∧ v ∈ treeLanguage ∧
      ws = [run i ++ [b] ++ u ++ v ++ [c] ++ run i, run i ++ [b] ++ u ++ v ++ [c] ++ run i]
  | some (.inr p), ws => ∃ w, Linear.Builds p w ∧ ws = [w,w]

theorem flatMap_evalSymbol_map_inl (u : Word) (args : List Words) :
    (u.map Sum.inl).flatMap (evalSymbol args) = u := by
  simp [List.flatMap_map, evalSymbol]

theorem evalTerms_liftRule_of_next_eq_none (r : Linear.Rule) (h : r.next = none) :
    evalTerms [] (liftRule r).terms = [r.lhs ++ r.rhs, r.lhs ++ r.rhs] := by
  simp [evalTerms,liftRule,h,flatMap_evalSymbol_map_inl]

theorem evalTerms_liftRule_of_next_eq_some (r : Linear.Rule) {p : Linear.State} (h : r.next = some p) (w : Word) :
    evalTerms [[w,w]] (liftRule r).terms =
      [r.lhs ++ w ++ r.rhs, r.lhs ++ w ++ r.rhs] := by
  simp [evalTerms,liftRule,h,flatMap_evalSymbol_map_inl,evalSymbol]

theorem spec_of_mem_basics {r : Rule Letter N} (hr : r ∈ basics) {args : List Words}
    (ha : List.Forall₂ Spec r.body args) : Spec r.head (evalTerms args r.terms) := by
  simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · cases ha with
    | cons h hs =>
      cases hs
      obtain ⟨w,hw,rfl⟩ := h
      exact ⟨w,.inl hw,by simp [startRule,evalTerms,evalSymbol,double]⟩
  · cases ha with
    | cons h hs =>
      cases hs
      obtain ⟨w,hw,rfl⟩ := h
      exact ⟨w,.inr (Linear.spec_of_builds hw),by simp [startRule,evalTerms,evalSymbol,double]⟩
  · cases ha
    exact ⟨[e],⟨[leaf],.leaf,rfl⟩,rfl⟩
  · cases ha with
    | cons h hs =>
      cases hs
      obtain ⟨i,u,v,⟨xs,hx,rfl⟩,⟨ys,hy,rfl⟩,rfl⟩ := h
      refine ⟨_,⟨_,Tree.node i hx hy,rfl⟩,?_⟩
      simp [evalTerms,evalSymbol,code]
  · cases ha with
    | cons h hs =>
      cases hs
      obtain ⟨i,u,v,hu,hv,rfl⟩ := h
      refine ⟨i+1,u,v,hu,hv,?_⟩
      simp only [evalTerms,List.map_cons,List.map_nil, List.flatMap_cons, List.flatMap_nil,
        evalSymbol, List.getD_cons_zero, List.getD_cons_succ]
      simp only [run,List.replicate_succ (n := i),List.append_assoc,
        List.cons_append,List.nil_append,List.append_nil]
      rw [← List.replicate_succ' (n := i), List.replicate_succ]
  · cases ha with
    | cons h hs =>
      cases hs with
      | cons k hs =>
        cases hs
        obtain ⟨u,hu,rfl⟩ := h
        obtain ⟨v,hv,rfl⟩ := k
        refine ⟨0,u,v,hu,hv,?_⟩
        simp [evalTerms,evalSymbol,run]

theorem spec_of_derives {A : N} {ws : Words} (h : grammar.Derives A ws) : Spec A ws := by
  apply Grammar.Derives.rec (motive_1 := fun A ws _ => Spec A ws)
    (motive_2 := fun body args _ => List.Forall₂ Spec body args) _ .nil
    (fun _ _ h k => .cons h k) h
  intro r hr args _ ha
  rcases hr with hb|hl
  · exact spec_of_mem_basics hb ha
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    cases hn : p.next with
    | none =>
      have he : (liftRule p).body = [] := by simp [liftRule,hn]
      rw [he] at ha
      cases ha
      rw [evalTerms_liftRule_of_next_eq_none _ hn]
      exact ⟨_,.stop p hp hn,rfl⟩
    | some s =>
      have he : (liftRule p).body = [lin s] := by simp [liftRule,hn]
      rw [he] at ha
      cases ha with
      | cons h hs =>
        cases hs
        obtain ⟨w,hw,rfl⟩ := h
        rw [evalTerms_liftRule_of_next_eq_some _ hn]
        exact ⟨_,.step p hp hn hw,rfl⟩
theorem derives_lin {p : Linear.State} {w : Word} (h : Linear.Builds p w) :
    grammar.Derives (lin p) [w,w] := by
  induction h with
  | stop r hr h =>
    rw [← evalTerms_liftRule_of_next_eq_none r h]
    apply Grammar.Derives.step (G := grammar) (liftRule r) (.inr (List.mem_map_of_mem hr))
    simp [liftRule,h]
  | @step r hr t w h _ ih =>
    rw [← evalTerms_liftRule_of_next_eq_some r h]
    apply Grammar.Derives.step (G := grammar) (liftRule r) (.inr (List.mem_map_of_mem hr))
    rw [show (liftRule r).body = [lin t] by simp [liftRule,h]]
    exact .cons ih .nil

theorem derives_inside {u v : Word} (hu : grammar.Derives tree [u,u])
    (hv : grammar.Derives tree [v,v]) (i : ℕ) :
    grammar.Derives inside [run i ++ [b] ++ u ++ v ++ [c] ++ run i,
      run i ++ [b] ++ u ++ v ++ [c] ++ run i] := by
  induction i with
  | zero =>
    have h := Grammar.Derives.step (G := grammar)
      ⟨inside,[tree,tree],[[.inl b,.inr (0,0),.inr (1,0),.inl c],
                         [.inl b,.inr (0,1),.inr (1,1),.inl c]]⟩
      (.inl (by simp [basics])) _ (.cons hu (.cons hv .nil))
    simpa [evalTerms,evalSymbol,run] using h
  | succ i ih =>
    have h := Grammar.Derives.step (G := grammar)
      ⟨inside,[inside],[[.inl a,.inr (0,0),.inl a],[.inl a,.inr (0,1),.inl a]]⟩
      (.inl (by simp [basics])) _ (.cons ih .nil)
    simp only [evalTerms,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      evalSymbol,List.getD_cons_zero,List.getD_cons_succ,run,List.replicate_succ (n := i),
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at h ⊢
    rw [← List.replicate_succ' (n := i), List.replicate_succ] at h
    exact h

theorem derives_tree {xs : List Block} (h : Tree xs) :
    grammar.Derives tree [encode xs,encode xs] := by
  induction h with
  | leaf => exact Grammar.Derives.step (G := grammar) ⟨tree,[],[[.inl e],[.inl e]]⟩ (.inl (by simp [basics])) [] .nil
  | node i _ _ hu hv =>
    have h := Grammar.Derives.step (G := grammar)
      ⟨tree,[inside],[[.inl o,.inr (0,0),.inl b],[.inl o,.inr (0,1),.inl b]]⟩
      (.inl (by simp [basics])) _ (.cons (derives_inside hu hv i) .nil)
    simpa [evalTerms,evalSymbol,code] using h

theorem language_eq_copyLanguage : grammar.language = copyLanguage := by
  ext w
  constructor
  · intro h
    obtain ⟨v,hv,h⟩ := spec_of_derives (A := none) (ws := [w]) h
    exact ⟨v,hv,(List.singleton_inj.mp h).symm⟩
  · rintro ⟨v,hv,rfl⟩
    have h : ∃ q, startRule q ∈ basics ∧ grammar.Derives q [v,v] := by
      rcases hv with ⟨xs,h,rfl⟩ | h
      · exact ⟨tree,by simp [basics],derives_tree h⟩
      · exact ⟨lin .root,by simp [basics],derives_lin (Linear.builds_of_mem_errorLanguage h)⟩
    obtain ⟨q,hq,hd⟩ := h
    have h' := Grammar.Derives.step (G := grammar) (startRule q) (.inl hq) _ (.cons hd .nil)
    change grammar.Derives none [double v]
    simpa [startRule,evalTerms,evalSymbol,double] using h'

end Mcflwn.CopyMCFG

namespace Mcflwn
open WellNestedMCFG

variable {N M : Type}

def reindexRule (f : N → M) (r : Rule Letter N) : Rule Letter M :=
  ⟨f r.head, r.body.map f, r.terms⟩

def reindex (G : Grammar Letter N) (f : N ≃ M) : Grammar Letter M where
  arity := G.arity ∘ f.symm
  arity_pos a := G.arity_pos _
  start := f G.start
  start_arity := by simp [G.start_arity]
  rules := reindexRule f '' G.rules
  rules_finite := G.rules_finite.image _
  valid := by
    rintro _ ⟨r,hr,rfl⟩
    have h := G.valid _ hr
    simpa [Rule.Valid,reindexRule,bodyVariables,List.zipIdx_map,List.flatMap_map,Function.comp_def] using h

theorem derives_reindex (G : Grammar Letter N) (f : N ≃ M) {A : N} {ws : Tuple Letter}
    (h : G.Derives A ws) : (reindex G f).Derives (f A) ws := by
  apply Grammar.Derives.rec (motive_1 := fun A ws _ => (reindex G f).Derives (f A) ws)
    (motive_2 := fun body args _ => List.Forall₂ (reindex G f).Derives (body.map f) args)
    _ .nil (fun _ _ h k => .cons h k) h
  intro r hr args _ ha
  exact Grammar.Derives.step (G := reindex G f) (reindexRule f r) ⟨r,hr,rfl⟩ args ha

theorem derives_of_reindex (G : Grammar Letter N) (f : N ≃ M) {A : M} {ws : Tuple Letter}
    (h : (reindex G f).Derives A ws) : G.Derives (f.symm A) ws := by
  apply Grammar.Derives.rec (motive_1 := fun A ws _ => G.Derives (f.symm A) ws)
    (motive_2 := fun body args _ => List.Forall₂ G.Derives (body.map f.symm) args)
    _ .nil (fun _ _ h k => .cons h k) h
  rintro _ ⟨r,hr,rfl⟩ args _ ha
  simp [reindexRule, List.map_map, Function.comp_def] at ha ⊢
  exact .step r hr args ha

theorem language_reindex (G : Grammar Letter N) (f : N ≃ M) : (reindex G f).language = G.language := by
  ext w
  constructor
  · intro h
    have h' := derives_of_reindex G f h
    simpa [reindex,Grammar.language] using h'
  · intro h
    exact derives_reindex G f h

end Mcflwn
