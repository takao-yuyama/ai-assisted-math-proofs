import KanazawaSalvati.Grammar
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

/-! Nonterminal names are immaterial; any finite set can be enumerated by Fin. -/

namespace WellNestedWordProblem.MCFG

def _root_.WellNestedMCFG.Rule.relabel {α N M : Type*} (e : N ≃ M) (p : WellNestedMCFG.Rule α N) : WellNestedMCFG.Rule α M :=
  ⟨e p.head, p.body.map e, p.terms⟩

theorem bodyVariables_relabel {N M : Type*} (e : N ≃ M) (arity : N → ℕ)
    (body : List N) :
    WellNestedMCFG.bodyVariables (fun A => arity (e.symm A)) (body.map e) = WellNestedMCFG.bodyVariables arity body := by
  simp [WellNestedMCFG.bodyVariables, List.zipIdx_map, List.flatMap_map]

def _root_.WellNestedMCFG.Grammar.relabel {α N M : Type*} (G : WellNestedMCFG.Grammar α N) (e : N ≃ M) : WellNestedMCFG.Grammar α M where
  arity := fun A => G.arity (e.symm A)
  arity_pos := fun A => G.arity_pos (e.symm A)
  start := e G.start
  start_arity := by simpa using G.start_arity
  rules := WellNestedMCFG.Rule.relabel e '' G.rules
  rules_finite := G.rules_finite.image _
  valid := by
    rintro p ⟨q, hq, rfl⟩
    simpa only [WellNestedMCFG.Rule.Valid, WellNestedMCFG.Rule.relabel, Equiv.symm_apply_apply, bodyVariables_relabel]
      using G.valid q hq

theorem _root_.WellNestedMCFG.Grammar.relabel_wellNested {α N M : Type*} {G : WellNestedMCFG.Grammar α N}
    (h : G.WellNested) (e : N ≃ M) : (G.relabel e).WellNested := by
  rintro p ⟨q, hq, rfl⟩
  have hh := h q hq
  simpa [WellNestedMCFG.Rule.WellNested, WellNestedMCFG.Rule.relabel, WellNestedMCFG.Grammar.relabel, bodyVariables_relabel] using hh

theorem _root_.WellNestedMCFG.Grammar.derives_relabel {α N M : Type*} {G : WellNestedMCFG.Grammar α N} (e : N ≃ M)
    {A : N} {ws : WellNestedMCFG.Tuple α} (h : G.Derives A ws) : (G.relabel e).Derives (e A) ws := by
  refine WellNestedMCFG.Grammar.Derives.rec
    (motive_1 := fun A ws _ => (G.relabel e).Derives (e A) ws)
    (motive_2 := fun As args _ => List.Forall₂ (G.relabel e).Derives (As.map e) args)
    ?_ .nil ?_ h
  · intro p hp args hargs ih
    exact WellNestedMCFG.Grammar.Derives.step (G := G.relabel e) (p.relabel e) ⟨p, hp, rfl⟩ args ih
  · intro A ws As args hd hargs ih ihs
    exact .cons ih ihs

theorem _root_.WellNestedMCFG.Grammar.derives_relabel_inv {α N M : Type*} {G : WellNestedMCFG.Grammar α N} (e : N ≃ M)
    {A : M} {ws : WellNestedMCFG.Tuple α} (h : (G.relabel e).Derives A ws) : G.Derives (e.symm A) ws := by
  refine WellNestedMCFG.Grammar.Derives.rec
    (motive_1 := fun A ws _ => G.Derives (e.symm A) ws)
    (motive_2 := fun As args _ => List.Forall₂ (fun A ws => G.Derives (e.symm A) ws) As args)
    ?_ .nil ?_ h
  · intro p hp args hargs ih
    obtain ⟨q, hq, rfl⟩ := hp
    have ih' : List.Forall₂ G.Derives q.body args := by
      simpa [WellNestedMCFG.Rule.relabel, List.forall₂_map_left_iff] using ih
    simpa [WellNestedMCFG.Rule.relabel] using (WellNestedMCFG.Grammar.Derives.step q hq args ih')
  · intro A ws As args hd hargs ih ihs
    exact .cons ih ihs

theorem _root_.WellNestedMCFG.Grammar.language_relabel {α N M : Type*} (G : WellNestedMCFG.Grammar α N) (e : N ≃ M) :
    (G.relabel e).language = G.language := by
  ext w
  constructor
  · intro h
    simpa [WellNestedMCFG.Grammar.relabel, WellNestedMCFG.Grammar.language] using G.derives_relabel_inv e h
  · intro h
    exact G.derives_relabel e h

theorem _root_.WellNestedMCFG.Grammar.enumerate {α N : Type*} [Finite N] (G : WellNestedMCFG.Grammar α N) :
    ∃ n, ∃ e : N ≃ Fin (n + 1), (G.relabel e).language = G.language := by
  let : Nonempty N := ⟨G.start⟩
  let : Fintype N := Fintype.ofFinite N
  have hc : 0 < Fintype.card N := Fintype.card_pos
  have heq : Fintype.card N = (Fintype.card N - 1) + 1 := by omega
  let e := (Fintype.equivFin N).trans (finCongr heq)
  exact ⟨Fintype.card N - 1, e, G.language_relabel e⟩

end WellNestedWordProblem.MCFG
