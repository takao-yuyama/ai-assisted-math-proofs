import KanazawaSalvati.UniversalGrammar

/-! Relating the finite grammar to the independent combinatorial semantics. -/

namespace WellNestedWordProblem.MCFG

theorem eval_variableTuple {α : Type*} (args : List (WellNestedMCFG.Tuple α)) (r i : ℕ)
    (h : (args.getD i []).length = r) :
    WellNestedMCFG.evalTerms args (variableTuple r i) = args.getD i [] := by
  apply List.ext_getElem
  · simpa only [WellNestedMCFG.evalTerms, variableTuple, List.length_map, List.length_range] using h.symm
  · intro j hj hj'
    simpa only [WellNestedMCFG.evalTerms, variableTuple, List.getElem_map, List.getElem_range,
      List.flatMap_singleton, WellNestedMCFG.evalSymbol] using
      (List.getElem_eq_getD (l := args.getD i []) (i := j) (h := hj') []).symm

theorem eval_surround {α : Type*} (args : List (WellNestedMCFG.Tuple α))
    (sides : Sides α) (ts : List (WellNestedMCFG.Term α)) :
    WellNestedMCFG.evalTerms args (surround (terminalSides sides) ts) =
      surround sides (WellNestedMCFG.evalTerms args ts) := by
  induction sides generalizing ts with
  | nil => rfl
  | cons p sides ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases p with
      | mk a b =>
        simp only [WellNestedMCFG.evalTerms, terminalSides] at ih
        cases a <;> cases b <;>
          simp [WellNestedMCFG.evalTerms, surround, terminalSides, WellNestedMCFG.evalSymbol, List.flatMap_append,
            ih]

theorem eval_insertTuple {α : Type*} (args : List (WellNestedMCFG.Tuple α))
    (u v : List (WellNestedMCFG.Term α)) (i : ℕ) :
    WellNestedMCFG.evalTerms args (insertTuple u v i) =
      insertTuple (WellNestedMCFG.evalTerms args u) (WellNestedMCFG.evalTerms args v) i := by
  simp [WellNestedMCFG.evalTerms, insertTuple, List.map_take, List.map_drop]

theorem UniversalTuples.arity {α : Type*} {M : WellNestedMCFG.Language α} {r : ℕ} {ws : WellNestedMCFG.Tuple α}
    (h : UniversalTuples M r ws) : ws.length = r := by
  induction h with
  | empty => simp
  | letter sides hw hs hm ih => exact (surround_length (hs.trans ih.symm)).trans ih
  | regroup hw hreg hout ih => exact hout
  | binary i hu hv hi hreg hout ihu ihv => exact hout

theorem tuple_to_grammar {α β : Type*} [Finite α] [AddCommMonoid β]
    (weight : α → β) {r : ℕ} (hr : 0 < r) {ws : WellNestedMCFG.Tuple α}
    (h : UniversalTuples (minimalNeutral weight) r ws) :
    (universalGrammar weight r hr).Derives 0 ws := by
  induction h with
  | empty =>
    simpa [WellNestedMCFG.evalTerms] using (WellNestedMCFG.Grammar.Derives.step
      (G := universalGrammar weight r hr)
      ⟨0, [], List.replicate r []⟩ UniversalRule.empty [] .nil)
  | @letter ws sides hw hs hm ih =>
    have he : WellNestedMCFG.evalTerms [ws] (variableTuple r 0) = ws := by
      simpa using eval_variableTuple [ws] r 0 (by simpa using hw.arity)
    simpa [eval_surround, he] using (WellNestedMCFG.Grammar.Derives.step
      (G := universalGrammar weight r hr)
      ⟨0, [0], surround (terminalSides sides) (variableTuple r 0)⟩
      (UniversalRule.letter sides hs hm) [ws] (.cons ih .nil))
  | @regroup ws out hw hreg hout ih =>
    have he : WellNestedMCFG.evalTerms [ws] (variableTuple r 0) = ws := by
      simpa using eval_variableTuple [ws] r 0 (by simpa using hw.arity)
    have hreg' : Regroup (WellNestedMCFG.evalTerms [ws] (variableTuple r 0)) out := by
      rw [he]
      exact hreg
    obtain ⟨ts, hts, heval⟩ := hreg'.lift (WellNestedMCFG.evalSymbol [ws])
    have ht : ts.length = r := by simpa [WellNestedMCFG.evalTerms, ← heval] using hout
    exact heval ▸ WellNestedMCFG.Grammar.Derives.step (G := universalGrammar weight r hr) ⟨0, [0], ts⟩
      (UniversalRule.regroup ts ht hts) [ws] (.cons ih .nil)
  | @binary u v out i hu hv hi hreg hout ihu ihv =>
    have he0 : WellNestedMCFG.evalTerms [u, v] (variableTuple r 0) = u := by
      simpa using eval_variableTuple [u, v] r 0 (by simpa using hu.arity)
    have he1 : WellNestedMCFG.evalTerms [u, v] (variableTuple r 1) = v := by
      simpa using eval_variableTuple [u, v] r 1 (by simpa using hv.arity)
    have he : WellNestedMCFG.evalTerms [u, v] (insertTuple (variableTuple r 0) (variableTuple r 1) i) =
        insertTuple u v i := by rw [eval_insertTuple, he0, he1]
    have hreg' : Regroup
        (WellNestedMCFG.evalTerms [u, v] (insertTuple (variableTuple r 0) (variableTuple r 1) i)) out :=
      by rw [he]; exact hreg
    obtain ⟨ts, hts, heval⟩ := hreg'.lift (WellNestedMCFG.evalSymbol [u, v])
    have ht : ts.length = r := by simpa [WellNestedMCFG.evalTerms, ← heval] using hout
    exact heval ▸ WellNestedMCFG.Grammar.Derives.step (G := universalGrammar weight r hr) ⟨0, [0, 0], ts⟩
      (UniversalRule.binary i hi ts ht hts) [u, v] (.cons ihu (.cons ihv .nil))

def UniversalJudgment {α : Type*} (M : WellNestedMCFG.Language α) (r : ℕ)
    (A : Fin 2) (ws : WellNestedMCFG.Tuple α) : Prop :=
  (A = 0 → UniversalTuples M r ws) ∧
  (A = 1 → ∃ us, UniversalTuples M r us ∧ ws = [us.flatten])

theorem eval_start {α : Type*} {r : ℕ} {ws : WellNestedMCFG.Tuple α} (hw : ws.length = r) :
    WellNestedMCFG.evalTerms [ws] [(variableTuple r 0).flatten] = [ws.flatten] := by
  have he : WellNestedMCFG.evalTerms [ws] (variableTuple r 0) = ws := by
    simpa using eval_variableTuple [ws] r 0 (by simpa using hw)
  have hf : (variableTuple r 0).flatten.flatMap (WellNestedMCFG.evalSymbol [ws]) = ws.flatten := by
    rw [← Regroup.flatten_map_flatMap]
    exact congrArg List.flatten he
  exact congrArg (fun w => [w]) hf

theorem grammar_to_judgment {α β : Type*} [Finite α] [AddCommMonoid β]
    (weight : α → β) {r : ℕ} (hr : 0 < r) {A : Fin 2} {ws : WellNestedMCFG.Tuple α}
    (h : (universalGrammar weight r hr).Derives A ws) :
    UniversalJudgment (minimalNeutral weight) r A ws := by
  refine WellNestedMCFG.Grammar.Derives.rec
    (motive_1 := fun A ws _ => UniversalJudgment (minimalNeutral weight) r A ws)
    (motive_2 := fun As args _ =>
      List.Forall₂ (UniversalJudgment (minimalNeutral weight) r) As args) ?_ .nil ?_ h
  · intro p hp args hargs ih
    change UniversalRule (minimalNeutral weight) r p at hp
    cases hp with
    | empty =>
      cases ih
      refine ⟨?_, ?_⟩
      · intro _
        simpa [WellNestedMCFG.evalTerms] using (UniversalTuples.empty (M := minimalNeutral weight) (r := r))
      · intro bad; simp at bad
    | letter sides hs hm =>
      cases ih with
      | @cons _ us _ rest hus hrest =>
        cases hrest
        have hu := hus.1 rfl
        have he : WellNestedMCFG.evalTerms [us] (variableTuple r 0) = us := by
          simpa using eval_variableTuple [us] r 0 (by simpa using hu.arity)
        refine ⟨?_, ?_⟩
        · intro _
          rw [eval_surround, he]
          exact .letter sides hu hs hm
        · intro bad; simp at bad
    | regroup ts ht hreg =>
      cases ih with
      | @cons _ us _ rest hus hrest =>
        cases hrest
        have hu := hus.1 rfl
        have he : WellNestedMCFG.evalTerms [us] (variableTuple r 0) = us := by
          simpa using eval_variableTuple [us] r 0 (by simpa using hu.arity)
        have hh := hreg.map_flatMap (WellNestedMCFG.evalSymbol [us])
        change Regroup (WellNestedMCFG.evalTerms [us] (variableTuple r 0)) (WellNestedMCFG.evalTerms [us] ts) at hh
        rw [he] at hh
        refine ⟨fun _ => .regroup hu hh (by simpa [WellNestedMCFG.evalTerms] using ht), ?_⟩
        intro bad; simp at bad
    | binary i hi ts ht hreg =>
      cases ih with
      | @cons _ us _ rest hus hrest =>
        cases hrest with
        | @cons _ vs _ rest hvs hrest =>
          cases hrest
          have hu := hus.1 rfl
          have hv := hvs.1 rfl
          have he0 : WellNestedMCFG.evalTerms [us, vs] (variableTuple r 0) = us := by
            simpa using eval_variableTuple [us, vs] r 0 (by simpa using hu.arity)
          have he1 : WellNestedMCFG.evalTerms [us, vs] (variableTuple r 1) = vs := by
            simpa using eval_variableTuple [us, vs] r 1 (by simpa using hv.arity)
          have hh := hreg.map_flatMap (WellNestedMCFG.evalSymbol [us, vs])
          change Regroup
            (WellNestedMCFG.evalTerms [us, vs] (insertTuple (variableTuple r 0) (variableTuple r 1) i))
            (WellNestedMCFG.evalTerms [us, vs] ts) at hh
          rw [eval_insertTuple, he0, he1] at hh
          refine ⟨fun _ => .binary i hu hv hi hh (by simpa [WellNestedMCFG.evalTerms] using ht), ?_⟩
          intro bad; simp at bad
    | start =>
      cases ih with
      | @cons _ us _ rest hus hrest =>
        cases hrest
        have hu := hus.1 rfl
        refine ⟨?_, fun _ => ⟨us, hu, eval_start hu.arity⟩⟩
        intro bad; simp at bad
  · intro A us As args hA hargs ihA ihargs
    exact .cons ihA ihargs

theorem universalGrammar_tuples {α β : Type*} [Finite α] [AddCommMonoid β]
    (weight : α → β) {r : ℕ} (hr : 0 < r) (ws : WellNestedMCFG.Tuple α) :
    (universalGrammar weight r hr).Derives 0 ws ↔
      UniversalTuples (minimalNeutral weight) r ws :=
  ⟨fun h => (grammar_to_judgment weight hr h).1 rfl, tuple_to_grammar weight hr⟩

theorem universalGrammar_language {α β : Type*} [Finite α] [AddCommMonoid β]
    (weight : α → β) {r : ℕ} (hr : 0 < r) :
    (universalGrammar weight r hr).language = universalLanguage weight r := by
  ext w
  constructor
  · intro h
    obtain ⟨us, hu, he⟩ := (grammar_to_judgment weight hr h).2 rfl
    exact ⟨us, hu, (List.singleton_inj.mp he).symm⟩
  · rintro ⟨us, hu, rfl⟩
    have hd := tuple_to_grammar weight hr hu
    have hstep := WellNestedMCFG.Grammar.Derives.step (G := universalGrammar weight r hr)
      ⟨1, [0], [(variableTuple r 0).flatten]⟩ UniversalRule.start [us] (.cons hd .nil)
    change (universalGrammar weight r hr).Derives 1 [us.flatten]
    simpa only [eval_start hu.arity] using hstep

end WellNestedWordProblem.MCFG
