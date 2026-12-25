import Marsh.ReturnReplay
import Marsh.WellNested.CompileRule

/-! An indexed stack holds call sites. A call pushes its site and chooses a
production. At a parameter, the machine pops that site and resumes in the
corresponding argument expression. Concatenation copies the stack. -/

namespace Marsh.MCFG

open WellNestedMCFG

variable {α N : Type*}

/-- Macro programs for the productions of a particular MCFG. -/
structure Compiled (G : Grammar α N) where
  program : G.rules → Expr α N
  correct : ∀ (p : G.rules) param tuple w, Evaluates param tuple (program p) w ↔
    ∃ args, List.Forall₂ (fun A u => tuple A u ∧ u.length = G.arity A) p.val.body args ∧
    ∃ gaps, List.Forall₂ param (List.range (G.arity p.val.head - 1)) gaps ∧
      interpose (evalTerms args p.val.terms) gaps = w

noncomputable def Grammar.compile (G : Grammar α N) (hwn : G.WellNested) : Compiled G :=
  { program := fun p => (exists_rule_program G hwn p.property).choose
    correct := fun p => (exists_rule_program G hwn p.property).choose_spec }

variable {G : Grammar α N}

inductive Compiled.Rules (C : Compiled G) : ReturnReplay.Grammar (Expr α N) (Expr α N) α
  | empty : Rules C (.finish .empty [])
  | literal (a : α) : Rules C (.finish (.literal a) [a])
  | append (a b : Expr α N) : Rules C (.branch (.append a b) a b)
  | call (p : G.rules) (args : List (Expr α N)) (length : args.length + 1 = G.arity p.val.head) :
      Rules C (.push (.call p.val.head args) (C.program p) (.call p.val.head args))
  | param {A : N} {args : List (Expr α N)} {i : ℕ} {e : Expr α N}
      (atIndex : args[i]? = some e) : Rules C (.pop (.param i) (.call A args) e)

abbrev Compiled.Runs (C : Compiled G) := ReturnReplay.Derives C.Rules

/-- A call frame defines the availability of each of its arguments in the
calling environment. -/
def Grammar.parameters (G : Grammar α N) : List (Expr α N) → Parameters α
  | .call _ args :: stack => fun i w =>
      ∃ e, args[i]? = some e ∧ Evaluates (Grammar.parameters G stack) G.Derives e w
  | _ => fun _ _ => False

private theorem forall₂_range_iff {P : Parameters α} {d : ℕ} {ws : Tuple α} :
    List.Forall₂ P (List.range d) ws ↔ ws.length = d ∧ ∀ i (hi : i < ws.length), P i ws[i] := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨len, h⟩
    refine ⟨by simpa using len.symm, fun i hi => ?_⟩
    have hr : i < (List.range d).length := len.symm ▸ hi
    simpa using h i hr hi
  · rintro ⟨len, h⟩
    exact ⟨by simp [len], fun i _ hi => by simpa using h i hi⟩

variable {C : Compiled G}

theorem Compiled.sound {e : Expr α N} {stack : List (Expr α N)} {w : Word α}
    (h : C.Runs e stack w) : Evaluates (Grammar.parameters G stack) G.Derives e w := by
  induction h with
  | finish rule => cases rule <;> constructor
  | pass rule => cases rule
  | branch rule _ _ ha hb => cases rule; exact .append ha hb
  | pop rule _ ih =>
    cases rule with
    | param atIndex => exact .param ⟨_, atIndex, ih⟩
  | push rule _ ih =>
    cases rule with
    | call p es len =>
      obtain ⟨args, argDerivations, ws, parameters, eq⟩ := (C.correct p _ _ _).mp ih
      have d : G.Derives p.val.head (evalTerms args p.val.terms) :=
        .step p.val p.property args (argDerivations.imp (fun _ _ ht => ht.1))
      rw [← eq]
      refine .call d ?_ (by simp [evalTerms, (G.valid _ p.property).1, len])
      obtain ⟨wlen, hw⟩ := forall₂_range_iff.mp parameters
      have same : es.length = ws.length := by omega
      refine List.forall₂_iff_get.mpr ⟨same, ?_⟩
      intro i hie hiw
      obtain ⟨e, get, he⟩ := hw i hiw
      rw [getElem?_pos es i hie] at get
      change Evaluates (Grammar.parameters G _) G.Derives es[i] ws[i]
      rw [Option.some.inj get]
      exact he

private theorem Compiled.realize {param : Parameters α} {tuple : Tuples α N}
    {stack : List (Expr α N)}
    (parameters : ∀ i v, param i v → C.Runs (.param i) stack v)
    (calls : ∀ A us, tuple A us → ∀ es ws, List.Forall₂ (fun e w => C.Runs e stack w) es ws →
      us.length = es.length + 1 → C.Runs (.call A es) stack (interpose us ws))
    {e : Expr α N} {w : Word α} (h : Evaluates param tuple e w) : C.Runs e stack w := by
  refine Evaluates.rec (motive_1 := fun e w _ => C.Runs e stack w)
    (motive_2 := fun es ws _ => List.Forall₂ (fun e w => C.Runs e stack w) es ws)
    (.finish .empty) (fun a => .finish (.literal a)) (fun h => parameters _ _ h)
    (fun _ _ h₁ h₂ => .branch (.append _ _) h₁ h₂)
    (fun hu _ hk ih => calls _ _ hu _ _ ih hk) .nil (fun _ _ ha hs => .cons ha hs) h

/-- The induction hypothesis for a tuple derivation, allowing any arguments
that are already available in the calling stack. -/
private def Compiled.RunsCall (C : Compiled G) (A : N) (us : Tuple α) : Prop :=
  ∀ es stack ws, es.length + 1 = G.arity A →
    List.Forall₂ (fun e v => C.Runs e stack v) es ws →
    C.Runs (.call A es) stack (interpose us ws)

theorem Compiled.complete {A : N} {us : Tuple α} (d : G.Derives A us) : C.RunsCall A us := by
  refine Grammar.Derives.rec (motive_1 := fun A us _ => C.RunsCall A us)
    (motive_2 := fun As us _ => List.Forall₂ C.RunsCall As us) ?_ .nil
    (fun _ _ ha hs => .cons ha hs) d
  intro p hp children derivations ih es stack ws hsize args
  let param (i : ℕ) (w : Word α) := ∃ e, es[i]? = some e ∧ C.Runs e stack w
  let tuple (A : N) (u : Tuple α) := (A, u) ∈ p.body.zip children
  have arities := derivations.imp (fun _ _ h => h.arity)
  have chosen : List.Forall₂ (fun A u => tuple A u ∧ u.length = G.arity A) p.body children :=
    List.forall₂_iff_zip.mpr ⟨ih.length_eq, fun hx => ⟨hx, List.forall₂_zip arities hx⟩⟩
  have hp' : List.Forall₂ param (List.range (G.arity p.head - 1)) ws := by
    apply forall₂_range_iff.mpr
    have hargs := args.length_eq
    refine ⟨by omega, ?_⟩
    intro i hi
    have hei : i < es.length := args.length_eq.symm ▸ hi
    exact ⟨es[i], getElem?_pos es i hei, args.get hei hi⟩
  have expr : Evaluates param tuple (C.program ⟨p, hp⟩)
      (interpose (evalTerms children p.terms) ws) :=
    (C.correct ⟨p, hp⟩ _ _ _).mpr ⟨children, chosen, ws, hp', rfl⟩
  refine .push (.call ⟨p, hp⟩ es hsize) (C.realize ?_ ?_ expr)
  · rintro i v ⟨e, he, run⟩
    exact .pop (.param he) run
  · intro A' us' ht es' ws' hs sz
    exact (List.forall₂_zip ih ht) es' _ ws' (sz.symm.trans (List.forall₂_zip arities ht)) hs

theorem Compiled.start_iff (C : Compiled G) (w : Word α) :
    C.Runs (.call G.start []) [] w ↔ w ∈ G.language := by
  constructor
  · intro h
    have ev := C.sound h
    cases ev with
    | @call _ _ gaps us d hargs size =>
      cases hargs
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp size
      simpa [interpose, Grammar.language] using d
  · intro h
    have d : G.Derives G.start [w] := h
    simpa [interpose] using (C.complete d) [] [] [] (by simp [G.start_arity]) .nil

end Marsh.MCFG
