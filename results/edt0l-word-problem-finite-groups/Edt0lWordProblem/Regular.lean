import Edt0lWordProblem.Definitions
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option

/-!
# Regular languages are EDT0L

Each letter table writes one terminal and updates the DFA state. A final table erases a
state symbol precisely when it is accepting.
-/

namespace Edt0lWordProblem

universe u

open FreeMonoid

variable {X Q : Type u}

private abbrev terminalWord (w : List X) : FreeMonoid (X ⊕ Q) :=
  FreeMonoid.map Sum.inl (FreeMonoid.ofList w)

private def active (M : DFA X Q) (w : List X) : FreeMonoid (X ⊕ Q) :=
  terminalWord w * of (.inr (M.eval w))

private noncomputable def rewrite (M : DFA X Q) (t : Option X) :
    X ⊕ Q → FreeMonoid (X ⊕ Q) := by
  classical
  exact fun
    | .inl a => of (.inl a)
    | .inr q => match t with
      | some a => of (.inl a) * of (.inr (M.step q a))
      | none => if q ∈ M.accept then 1 else of (.inr q)

private noncomputable abbrev dfaSystem [Finite X] [Finite Q] (M : DFA X Q) : System X where
  Nonterminal := Q
  Table := Option X
  finiteNonterminal := inferInstance
  finiteTable := inferInstance
  start := M.start
  table t := FreeMonoid.lift (rewrite M t)
  fix_terminal _ _ := rfl

variable [Finite X] [Finite Q] (M : DFA X Q)

private theorem table_letter_active (a : X) (w : List X) :
    (dfaSystem M).table (some a) (active M w) = active M (w ++ [a]) := by
  unfold active
  rw [map_mul, System.table_map_inl]
  change terminalWord w * rewrite M (some a) (.inr (M.eval w)) = _
  simp [rewrite, terminalWord, ofList_append, mul_assoc]

open scoped Classical in
private theorem table_finish_active (w : List X) :
    (dfaSystem M).table none (active M w) =
      if w ∈ M.accepts then terminalWord w else active M w := by
  classical
  unfold active
  rw [map_mul, System.table_map_inl]
  change terminalWord w * rewrite M none (.inr (M.eval w)) = _
  by_cases h : w ∈ M.accepts
  · simp [rewrite, h, M.mem_accepts.mp h]
  · have hm : M.eval w ∉ M.accept := h ∘ M.mem_accepts.mpr
    simp [rewrite, h, hm]

private theorem derive_shape (ts : List (dfaSystem M).Table) :
    (∃ w, (dfaSystem M).derive ts = active M w) ∨
      ∃ w ∈ M.accepts, (dfaSystem M).derive ts = terminalWord w := by
  classical
  induction ts using List.reverseRecOn with
  | nil => exact Or.inl ⟨[], rfl⟩
  | append_singleton ts t ih =>
    rw [System.derive_append_singleton]
    rcases ih with ⟨w, hw⟩ | ⟨w, ha, hw⟩
    · rw [hw]
      cases t with
      | none =>
        rw [table_finish_active]
        split
        · exact Or.inr ⟨w, ‹_›, rfl⟩
        · exact Or.inl ⟨w, rfl⟩
      | some a => exact Or.inl ⟨w ++ [a], table_letter_active M a w⟩
    · rw [hw, System.table_map_inl]
      exact Or.inr ⟨w, ha, rfl⟩

private theorem derive_letters (w : List X) :
    (dfaSystem M).derive (w.map some) = active M w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [List.map_append, List.map_singleton, System.derive_append_singleton, ih,
      table_letter_active]

omit [Finite X] [Finite Q] in
private theorem active_ne_terminalWord (w v : List X) : active M w ≠ terminalWord v := by
  intro h
  have hm : Sum.inr (M.eval w) ∈ (active M w).toList := by simp [active]
  rw [h] at hm
  simp at hm

theorem isEDT0L_accepts : IsEDT0L M.accepts := by
  classical
  refine ⟨dfaSystem M, ?_⟩
  ext w
  rw [System.mem_language]
  constructor
  · rintro ⟨ts, hts⟩
    rcases derive_shape M ts with ⟨v, hv⟩ | ⟨v, ha, hv⟩
    · exact False.elim (active_ne_terminalWord M v w (hv.symm.trans hts))
    · have he : terminalWord (Q := Q) v = terminalWord w := hv.symm.trans hts
      have hvw : v = w := by
        have hl := congrArg FreeMonoid.toList he
        exact List.map_injective_iff.mpr Sum.inl_injective hl
      exact hvw ▸ ha
  · intro hw
    refine ⟨w.map some ++ [none], ?_⟩
    rw [System.derive_append_singleton, derive_letters, table_finish_active]
    simp [hw]

/-- A regular language on a finite alphabet is EDT0L. -/
theorem isEDT0L_of_isRegular {L : Language X} (hL : L.IsRegular) : IsEDT0L L := by
  obtain ⟨Q, hQ, M, rfl⟩ := Language.isRegular_iff.mp hL
  let _ : Fintype Q := hQ
  exact isEDT0L_accepts M

end Edt0lWordProblem
