import KanazawaSalvati.Grammar

/-! Restricting a grammar to a set of nonterminals without changing rules on them. -/

namespace WellNestedWordProblem.MCFG

def _root_.WellNestedMCFG.Rule.mapNames {α N M : Type*} (f : N → M) (p : WellNestedMCFG.Rule α N) : WellNestedMCFG.Rule α M :=
  ⟨f p.head, p.body.map f, p.terms⟩

theorem _root_.WellNestedMCFG.Rule.mapNames_injective {α N M : Type*} {f : N → M} (hf : Function.Injective f) :
    Function.Injective (WellNestedMCFG.Rule.mapNames (α := α) f) := by
  intro p q hpq
  cases p with
  | mk A body ts =>
    cases q with
    | mk B body' ts' =>
      simp only [WellNestedMCFG.Rule.mapNames, WellNestedMCFG.Rule.mk.injEq] at hpq
      obtain ⟨hA, hbody, hts⟩ := hpq
      have hAB := hf hA
      have hbb := (List.map_inj_right (fun _ _ h => hf h)).mp hbody
      subst B; subst body'; subst ts'
      rfl

theorem bodyVariables_mapNames {N M : Type*} (f : N → M) (arity : M → ℕ) (body : List N) :
    WellNestedMCFG.bodyVariables arity (body.map f) = WellNestedMCFG.bodyVariables (fun A => arity (f A)) body := by
  simp [WellNestedMCFG.bodyVariables, List.zipIdx_map, List.flatMap_map]

def _root_.WellNestedMCFG.Grammar.restrict {α N : Type*} (G : WellNestedMCFG.Grammar α N) (P : N → Prop) (hstart : P G.start) :
    WellNestedMCFG.Grammar α {A // P A} where
  arity := fun A => G.arity A.val
  arity_pos := fun A => G.arity_pos A.val
  start := ⟨G.start, hstart⟩
  start_arity := G.start_arity
  rules := WellNestedMCFG.Rule.mapNames Subtype.val ⁻¹' G.rules
  rules_finite := Set.Finite.preimage
    (fun _ _ _ _ h => WellNestedMCFG.Rule.mapNames_injective Subtype.val_injective h) G.rules_finite
  valid := by
    intro p hp
    have hh := G.valid (p.mapNames Subtype.val) hp
    simpa only [WellNestedMCFG.Rule.Valid, WellNestedMCFG.Rule.mapNames, bodyVariables_mapNames] using hh

theorem _root_.WellNestedMCFG.Grammar.restrict_wellNested {α N : Type*} {G : WellNestedMCFG.Grammar α N}
    (h : G.WellNested) (P : N → Prop) (hstart : P G.start) :
    (G.restrict P hstart).WellNested := by
  intro p hp
  have hh := h (p.mapNames Subtype.val) hp
  simpa only [WellNestedMCFG.Rule.WellNested, WellNestedMCFG.Rule.mapNames, WellNestedMCFG.Grammar.restrict, bodyVariables_mapNames,
    List.length_map, List.getElem_map] using hh

theorem _root_.WellNestedMCFG.Grammar.derives_of_restrict {α N : Type*} {G : WellNestedMCFG.Grammar α N}
    (P : N → Prop) (hstart : P G.start) {A : {A // P A}} {ws : WellNestedMCFG.Tuple α}
    (h : (G.restrict P hstart).Derives A ws) : G.Derives A.val ws := by
  refine WellNestedMCFG.Grammar.Derives.rec
    (motive_1 := fun A ws _ => G.Derives A.val ws)
    (motive_2 := fun As args _ => List.Forall₂ G.Derives (As.map Subtype.val) args)
    ?_ .nil ?_ h
  · intro p hp args hargs ih
    exact WellNestedMCFG.Grammar.Derives.step (G := G) (p.mapNames Subtype.val) hp args ih
  · intro A ws As args hd hargs ih ihs
    exact .cons ih ihs

def _root_.WellNestedMCFG.Grammar.ClosedForDerivations {α N : Type*} (G : WellNestedMCFG.Grammar α N) (P : N → Prop) : Prop :=
  ∀ p ∈ G.rules, ∀ args, List.Forall₂ G.Derives p.body args →
    P p.head → ∀ A ∈ p.body, P A

theorem _root_.WellNestedMCFG.Grammar.restrict_derives {α N : Type*} {G : WellNestedMCFG.Grammar α N}
    (P : N → Prop) (hstart : P G.start) (hc : G.ClosedForDerivations P)
    {A : N} {ws : WellNestedMCFG.Tuple α} (h : G.Derives A ws) (hA : P A) :
    (G.restrict P hstart).Derives ⟨A, hA⟩ ws := by
  refine WellNestedMCFG.Grammar.Derives.rec
    (motive_1 := fun A ws _ => ∀ hA : P A,
      (G.restrict P hstart).Derives ⟨A, hA⟩ ws)
    (motive_2 := fun As args _ => ∀ hAs : ∀ A ∈ As, P A,
      ∃ bs : List {A // P A}, bs.map Subtype.val = As ∧
        List.Forall₂ (G.restrict P hstart).Derives bs args) ?_ ?_ ?_ h hA
  · intro p hp args hargs ih hhead
    obtain ⟨bs, hb, hbs⟩ := ih (hc p hp args hargs hhead)
    let q : WellNestedMCFG.Rule α {A // P A} := ⟨⟨p.head, hhead⟩, bs, p.terms⟩
    have hq : q.mapNames Subtype.val = p := by
      change WellNestedMCFG.Rule.mk p.head (bs.map Subtype.val) p.terms = p
      rw [hb]
    have hqmem : q ∈ (G.restrict P hstart).rules := by
      change q.mapNames Subtype.val ∈ G.rules
      rw [hq]
      exact hp
    exact WellNestedMCFG.Grammar.Derives.step (G := G.restrict P hstart) q hqmem args hbs
  · intro _
    exact ⟨[], rfl, .nil⟩
  · intro A ws As args hd hargs ih ihs hAs
    let A' : {A // P A} := ⟨A, hAs A (by simp)⟩
    obtain ⟨bs, hb, hbs⟩ := ihs (fun B hB => hAs B (by simp [hB]))
    exact ⟨A' :: bs, by simp [A', hb], .cons (ih A'.property) hbs⟩

theorem _root_.WellNestedMCFG.Grammar.restrict_language {α N : Type*} (G : WellNestedMCFG.Grammar α N)
    (P : N → Prop) (hstart : P G.start) (hc : G.ClosedForDerivations P) :
    (G.restrict P hstart).language = G.language := by
  ext w
  constructor
  · intro h
    exact G.derives_of_restrict P hstart h
  · intro h
    exact G.restrict_derives P hstart hc h hstart

def _root_.WellNestedMCFG.Grammar.ProductiveNT {α N : Type*} (G : WellNestedMCFG.Grammar α N) (A : N) : Prop :=
  ∃ ws, G.Derives A ws

theorem _root_.WellNestedMCFG.Grammar.forall₂_productive {α N : Type*} {G : WellNestedMCFG.Grammar α N}
    {body : List N} {args : List (WellNestedMCFG.Tuple α)} (h : List.Forall₂ G.Derives body args) :
    ∀ A ∈ body, G.ProductiveNT A := by
  induction h with
  | nil => simp
  | @cons A ws body args hd hargs ih =>
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact ⟨ws, hd⟩
    · exact ih B hB

theorem _root_.WellNestedMCFG.Grammar.productive_closed {α N : Type*} (G : WellNestedMCFG.Grammar α N) :
    G.ClosedForDerivations G.ProductiveNT :=
  fun _ _ _ hargs _ => G.forall₂_productive hargs

theorem _root_.WellNestedMCFG.Grammar.productive_start {α N : Type*} {G : WellNestedMCFG.Grammar α N}
    (hne : G.language.Nonempty) : G.ProductiveNT G.start := by
  obtain ⟨w, hw⟩ := hne
  exact ⟨[w], hw⟩

theorem _root_.WellNestedMCFG.Grammar.productive_restriction {α N : Type*} (G : WellNestedMCFG.Grammar α N)
    (hne : G.language.Nonempty) :
    (G.restrict G.ProductiveNT (G.productive_start hne)).Productive := by
  intro A
  obtain ⟨ws, hws⟩ := A.property
  exact ⟨ws, G.restrict_derives G.ProductiveNT (G.productive_start hne)
    G.productive_closed hws A.property⟩

end WellNestedWordProblem.MCFG
