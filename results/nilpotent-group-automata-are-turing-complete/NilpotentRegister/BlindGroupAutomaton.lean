import NilpotentRegister.BlindSimulation
import NilpotentRegister.FiniteControl

/-! The finite-control, blind group-register model. -/

namespace NilpotentRegister

open Program Relation

/-- Each edge consumes one symbol or epsilon and multiplies by its fixed group element. -/
abbrev BlindGroupAutomaton (Alphabet G : Type) := FiniteControl (Option Alphabet × G)

namespace BlindGroupAutomaton

variable {Alphabet G : Type} [Group G]

def accepts (m : BlindGroupAutomaton Alphabet G) : Language Alphabet :=
  {w | m.Runs BlindSimulation.Action (w, 1) ([], 1)}

private abbrev Config (m : BlindGroupAutomaton Alphabet G) := m.State × (List Alphabet × G)

/-- Execute the specified list of edges, including its input and register effects. -/
private def Follows (m : BlindGroupAutomaton Alphabet G) : List m.Edge → Rel (Config m)
  | [] => Eq
  | e :: l => fun s t => ∃ u, m.source e = s.1 ∧ m.target e = u.1 ∧
      BlindSimulation.Action (m.label e) s.2 u.2 ∧ Follows m l u t

private theorem follows_append (m : BlindGroupAutomaton Alphabet G) (l r : List m.Edge)
    (s t : Config m) :
    Follows m (l ++ r) s t ↔ ∃ u, Follows m l s u ∧ Follows m r u t := by
  induction l generalizing s with
  | nil => simp [Follows]
  | cons e l ih =>
    constructor
    · rintro ⟨v, hs, ht, he, hr⟩
      obtain ⟨u, hu, hr⟩ := (ih v).mp hr
      exact ⟨u, ⟨v, hs, ht, he, hu⟩, hr⟩
    · rintro ⟨u, ⟨v, hs, ht, he, hu⟩, hr⟩
      exact ⟨v, hs, ht, he, (ih v).mpr ⟨u, hu, hr⟩⟩

private theorem reaches_iff_follows (m : BlindGroupAutomaton Alphabet G) (s t : Config m) :
    ReflTransGen (m.Step BlindSimulation.Action) s t ↔ ∃ l, Follows m l s t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail u v _ h ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨e, hs, ht, ha⟩ := h
      exact ⟨l ++ [e], (follows_append _ _ _ _ _).mpr ⟨u, hl, v, hs, ht, ha, rfl⟩⟩
  · rintro ⟨l, hl⟩
    induction l generalizing s with
    | nil => obtain rfl : s = t := hl; exact .refl
    | cons e l ih =>
      obtain ⟨u, hs, ht, ha, hl⟩ := hl
      exact (ih _ hl).head ⟨e, hs, ht, ha⟩

/-- Step the finite control along a specified edge, rejecting incompatible endpoints. -/
noncomputable def advance (m : BlindGroupAutomaton Alphabet G) (q : Option m.State) (e : m.Edge) :
    Option m.State := by
  classical
  exact if q = some (m.source e) then some (m.target e) else none

omit [Group G] in
private theorem advance_none (m : BlindGroupAutomaton Alphabet G) (l : List m.Edge) :
    l.foldl m.advance none = none := by
  induction l <;> simp_all [advance]

def inputWord (m : BlindGroupAutomaton Alphabet G) (l : List m.Edge) : List Alphabet :=
  l.filterMap fun e => (m.label e).1

def registerProduct (m : BlindGroupAutomaton Alphabet G) (l : List m.Edge) : G :=
  (l.map fun e => (m.label e).2).prod

omit [Group G] in
private theorem inputWord_cons (m : BlindGroupAutomaton Alphabet G) (e : m.Edge) (l : List m.Edge) :
    m.inputWord (e :: l) = (m.label e).1.toList ++ m.inputWord l := by
  simp [inputWord, List.filterMap_eq_flatMap_toList]

private theorem follows_iff (m : BlindGroupAutomaton Alphabet G) (l : List m.Edge) (s t : Config m) :
    Follows m l s t ↔
      l.foldl m.advance (some s.1) = some t.1 ∧
        m.inputWord l ++ t.2.1 = s.2.1 ∧ t.2.2 = s.2.2 * m.registerProduct l := by
  classical
  induction l generalizing s with
  | nil => simp [Follows, inputWord, registerProduct, Prod.ext_iff, eq_comm]
  | cons e l ih =>
    simp only [List.foldl_cons, inputWord_cons, List.append_assoc, registerProduct,
      List.map_cons, List.prod_cons]
    constructor
    · rintro ⟨u, hs, ht, ha, hl⟩
      obtain ⟨hq, hw, hg⟩ := (ih _).mp hl
      obtain ⟨hinput, hmul⟩ := ha
      refine ⟨?_, ?_, ?_⟩
      · simpa [advance, hs, ht] using hq
      · exact hw ▸ hinput
      · rw [hg, hmul, mul_assoc]
        rfl
    · rintro ⟨hq, hw, hg⟩
      have hs : m.source e = s.1 := by
        by_contra h
        simp [advance, Ne.symm h, advance_none] at hq
      let u : Config m := (m.target e, m.inputWord l ++ t.2.1, s.2.2 * (m.label e).2)
      refine ⟨u, hs, rfl, ⟨hw, rfl⟩, (ih _).mpr ⟨?_, rfl, ?_⟩⟩
      · simpa [advance, hs, u] using hq
      · simpa [u, mul_assoc, registerProduct] using hg

theorem mem_accepts_iff (m : BlindGroupAutomaton Alphabet G) (w : List Alphabet) :
    w ∈ m.accepts ↔ ∃ l : List m.Edge,
      (l.foldl m.advance (some m.start)).elim false m.final = true ∧
      m.inputWord l = w ∧ m.registerProduct l = 1 := by
  change (∃ q, m.final q = true ∧ ReflTransGen (m.Step BlindSimulation.Action)
    (m.start, w, 1) (q, [], 1)) ↔ _
  simp only [reaches_iff_follows, follows_iff, List.append_nil, one_mul]
  constructor
  · rintro ⟨q, hq, l, hl, hw, hg⟩
    exact ⟨l, by simpa [hl] using hq, hw, hg.symm⟩
  · rintro ⟨l, hl, hw, hg⟩
    cases he : l.foldl m.advance (some m.start) with
    | none => simp [he] at hl
    | some q => exact ⟨q, by simpa [he] using hl, l, he, hw, hg.symm⟩

end BlindGroupAutomaton
end NilpotentRegister
