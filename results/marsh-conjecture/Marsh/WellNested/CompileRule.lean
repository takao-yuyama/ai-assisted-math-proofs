import Marsh.WellNested.CompileLayout

/-! A rule's head components are separated by the parameters of the macro.
All occurrences of a body nonterminal are compiled as one call. -/

namespace Marsh.MCFG

open WellNestedMCFG

variable {α N : Type*}

private def symbolToken : Symbol α → Token α N
  | .inl a => .inl (.literal a)
  | .inr v => .inr v

private def ruleLayout : ℕ → List (Term α) → Layout α N
  | _, [] => []
  | _, [t] => t.map symbolToken
  | j, t :: u :: ts => t.map symbolToken ++ .inl (.param j) :: ruleLayout (j + 1) (u :: ts)

private theorem layoutVars_term (t : Term α) :
    layoutVars (t.map (symbolToken (N := N))) = vars [t] := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | inl a => exact ih
    | inr v => exact congrArg (List.cons v) ih

private theorem layoutVars_ruleLayout (j : ℕ) (ts : List (Term α)) :
    layoutVars (ruleLayout j ts : Layout α N) = vars ts := by
  induction ts generalizing j with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil => exact layoutVars_term t
    | cons u us =>
      rw [ruleLayout, layoutVars_append, layoutVars_term]
      change vars [t] ++ layoutVars (ruleLayout (j + 1) (u :: us) : Layout α N) = _
      rw [ih]
      simp [vars]

private def termValue (arg : ℕ → Tuple α) (t : Term α) : Word α :=
  t.flatMap fun
    | .inl a => [a]
    | .inr (i,j) => (arg i).getD j []

private theorem layoutEvaluates_term {param : Parameters α} {tuple : Tuples α N}
    {arg : ℕ → Tuple α} {t : Term α} {w : Word α} :
    LayoutEvaluates param tuple arg (t.map symbolToken) w ↔ termValue arg t = w := by
  induction t generalizing w with
  | nil => simp [termValue, eq_comm]
  | cons x xs ih =>
    cases x with
    | inl a =>
      rw [List.map_cons, layoutEvaluates_cons_iff]
      constructor
      · rintro ⟨u,v,hu,hv,rfl⟩
        change Evaluates param tuple (.literal a) u at hu
        cases hu
        change a :: termValue arg xs = a :: v
        rw [ih.mp hv]
      · rintro rfl
        exact ⟨[a], termValue arg xs, .literal a, ih.mpr rfl, rfl⟩
    | inr x =>
      rcases x with ⟨i,j⟩
      simp only [List.map_cons, layoutEvaluates_cons_iff, symbolToken, TokenEvaluates, ih]
      constructor
      · rintro ⟨u,v,rfl,rfl,rfl⟩
        rfl
      · rintro rfl
        exact ⟨_,_,rfl,rfl,rfl⟩

private theorem layoutEvaluates_ruleLayout {param : Parameters α} {tuple : Tuples α N}
    {arg : ℕ → Tuple α} {w : Word α} {ts : List (Term α)} (hn : ts ≠ []) (j : ℕ) :
    LayoutEvaluates param tuple arg (ruleLayout j ts) w ↔
      ∃ gaps, List.Forall₂ param (List.range' j (ts.length - 1)) gaps ∧
        interpose (ts.map (termValue arg)) gaps = w := by
  induction ts generalizing j w with
  | nil => contradiction
  | cons t ts ih =>
    cases ts with
    | nil =>
      rw [ruleLayout, layoutEvaluates_term]
      simp [interpose]
    | cons u us =>
      rw [ruleLayout, layoutEvaluates_append_iff]
      constructor
      · rintro ⟨a,b,ha,hb,rfl⟩
        obtain ⟨v,x,hv,hx,rfl⟩ := layoutEvaluates_cons_iff.mp hb
        change Evaluates param tuple (.param j) v at hv
        cases hv with
        | param hp =>
          obtain ⟨gaps, hgs, rfl⟩ := (ih (by simp) (j + 1)).mp hx
          refine ⟨v :: gaps, ?_, ?_⟩
          · simpa only [List.length_cons, Nat.add_sub_cancel, List.range'_succ, Nat.mul_one]
              using List.Forall₂.cons hp hgs
          · simp [interpose, layoutEvaluates_term.mp ha, List.append_assoc]
      · rintro ⟨gaps, hg, rfl⟩
        have hg' : List.Forall₂ param (j :: List.range' (j + 1) ((u :: us).length - 1)) gaps := by
          simpa only [List.length_cons, Nat.add_sub_cancel, List.range'_succ, Nat.mul_one] using hg
        cases hg' with
        | @cons _ b _ gs hp hgs =>
          let tail := interpose ((u :: us).map (termValue arg)) gs
          refine ⟨termValue arg t, b ++ tail, layoutEvaluates_term.mpr rfl,
            layoutEvaluates_cons_iff.mpr ⟨b, tail, .param hp, ?_, rfl⟩, ?_⟩
          · exact (ih (w := tail) (by simp) (j + 1)).mpr ⟨gs, hgs, rfl⟩
          · simp only [List.map_cons, interpose, tail, List.append_assoc]

private theorem Rule.mem_ruleLayout_colors_iff {G : Grammar α N} {p : Rule α N}
    (h : p.WellNested G.arity) (i : ℕ) :
    i ∈ colors (ruleLayout (N := N) 0 p.terms) ↔ i < p.body.length := by
  simp only [colors, layoutVars_ruleLayout]
  constructor
  · rintro hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    exact mem_bodyVariables_lt G.arity p.body (h.1.mem_iff.mp hv)
  · intro hi
    have hpos := G.arity_pos p.body[i]
    have hzero : 0 ∈ ((vars p.terms).filter fun v => v.1 == i).map Prod.snd := by
      rw [h.2.1 i hi]
      exact List.mem_range.mpr hpos
    obtain ⟨v, hv, _⟩ := List.mem_map.mp hzero
    obtain ⟨hm, hvi⟩ := List.mem_filter.mp hv
    exact List.mem_map.mpr ⟨v, hm, beq_iff_eq.mp hvi⟩

/-- Compile a well-nested rule to one expression with one parameter for each
 gap between its head components. -/
theorem exists_rule_program (G : Grammar α N) (hwn : G.WellNested) {p : Rule α N} (hp : p ∈ G.rules) :
    ∃ e : Expr α N, ∀ param tuple w, Evaluates param tuple e w ↔
      ∃ args, List.Forall₂ (fun A u => tuple A u ∧ u.length = G.arity A) p.body args ∧
      ∃ gaps, List.Forall₂ param (List.range (G.arity p.head - 1)) gaps ∧
        interpose (evalTerms args p.terms) gaps = w := by
  let body (i : ℕ) := p.body.getD i G.start
  let rank (i : ℕ) := G.arity (body i)
  let xs : Layout α N := ruleLayout 0 p.terms
  have hw := hwn p hp
  have color (i : ℕ) : i ∈ colors xs ↔ i < p.body.length := Rule.mem_ruleLayout_colors_iff hw i
  have bodyAt {i : ℕ} (hi : i < p.body.length) : body i = p.body[i] := by
    simp [body, List.getD_eq_getElem?_getD, getElem?_pos p.body i hi]
  have ord : ComponentsInOrder rank xs := by
    intro i hi
    have lt := (color i).mp hi
    simpa [xs, layoutVars_ruleLayout, rank, bodyAt lt] using hw.2.1 i lt
  have nc : NoAlternation (colors xs) := by
    simpa [xs, colors, layoutVars_ruleLayout] using hw.noAlternation
  obtain ⟨e, he⟩ := compile_layout body rank xs nc ord
  have len := (G.valid p hp).1
  have nonempty : p.terms ≠ [] := by
    intro eq
    rw [eq, List.length_nil] at len
    exact (G.arity_pos p.head).ne' len.symm
  refine ⟨e, fun param tuple w => (he param tuple w).trans ?_⟩
  constructor
  · rintro ⟨arg, good, evaluated⟩
    let args := List.ofFn (fun i : Fin p.body.length => arg i)
    have size : args.length = p.body.length := by simp [args]
    have atArg {i : ℕ} (hi : i < p.body.length) : args.getD i [] = arg i := by
      simp [args, List.getD_eq_getElem?_getD, hi]
    have ok : List.Forall₂ (fun A u => tuple A u ∧ u.length = G.arity A) p.body args := by
      refine List.forall₂_iff_get.mpr ⟨size.symm, ?_⟩
      intro i hi hj
      have harg := good i ((color i).mpr hi)
      simpa [args, rank, bodyAt hi] using harg
    have evaluated' : LayoutEvaluates param tuple (fun i => args.getD i []) xs w :=
      evaluated.congr fun i hi => (atArg ((color i).mp hi)).symm
    obtain ⟨gs, hgs, hvalue⟩ := (layoutEvaluates_ruleLayout nonempty 0).mp evaluated'
    refine ⟨args, ok, gs, ?_, hvalue⟩
    simpa [len, List.range_eq_range'] using hgs
  · rintro ⟨args, good, gaps, hg, he⟩
    let arg (i : ℕ) := args.getD i []
    have child (i : ℕ) (hi : i ∈ colors xs) : tuple (body i) (arg i) ∧ (arg i).length = rank i := by
      have h₁ := (color i).mp hi
      have h₂ : i < args.length := by rwa [← good.length_eq]
      have hh := good.get h₁ h₂
      have harg : arg i = args[i] := by
        simp [arg, List.getD_eq_getElem?_getD, getElem?_pos args i h₂]
      change tuple (body i) (arg i) ∧ (arg i).length = G.arity (body i)
      rw [bodyAt h₁, harg]
      exact hh
    refine ⟨arg, child, (layoutEvaluates_ruleLayout nonempty 0).mpr ⟨gaps, ?_, he⟩⟩
    simpa [len, List.range_eq_range'] using hg

end Marsh.MCFG
