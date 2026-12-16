import KanazawaSalvati.Decomposition
import KanazawaSalvati.Padding
import KanazawaSalvati.UniversalSemantics

/-! Insert a neutral terminal word into distinct slots, one minimal part at a time. -/

namespace WellNestedWordProblem.MCFG

def appendSlots {α : Type*} : List (Option α) → WellNestedMCFG.Tuple α → WellNestedMCFG.Tuple α
  | [], _ => []
  | _, [] => []
  | a :: slots, w :: ws => (w ++ a.toList) :: appendSlots slots ws

def slotSides {α : Type*} (slots : List (Option α)) : Sides α :=
  slots.map (fun a => (none, a))

theorem slotSides_word {α : Type*} (slots : List (Option α)) :
    sideWord (slotSides slots) = slots.filterMap id := by
  induction slots with
  | nil => rfl
  | cons a slots ih =>
    change a.toList ++ sideWord (slotSides slots) = _
    rw [ih]
    cases a <;> rfl

theorem surround_slotSides {α : Type*} (slots : List (Option α)) (ws : WellNestedMCFG.Tuple α) :
    surround (slotSides slots) ws = appendSlots slots ws := by
  induction slots generalizing ws with
  | nil => rfl
  | cons a slots ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      change (w ++ a.toList) :: surround (slotSides slots) ws = _
      rw [ih]
      rfl

inductive SlotSplit {α : Type*} : WellNestedMCFG.Word α → WellNestedMCFG.Word α →
    List (Option α) → List (Option α) → List (Option α) → Prop
  | empty : SlotSplit [] [] [] [] []
  | gap {u v slots picked rest} (h : SlotSplit u v slots picked rest) :
      SlotSplit u v (none :: slots) (none :: picked) (none :: rest)
  | left (a : α) {u v slots picked rest} (h : SlotSplit u v slots picked rest) :
      SlotSplit (a :: u) v (some a :: slots) (some a :: picked) (none :: rest)
  | right (a : α) {u v slots picked rest} (h : SlotSplit u v slots picked rest) :
      SlotSplit u (a :: v) (some a :: slots) (none :: picked) (some a :: rest)

theorem split_slots {α : Type*} {u v : WellNestedMCFG.Word α} (slots : List (Option α))
    (h : Interleave u v (slots.filterMap id)) :
    ∃ picked rest, SlotSplit u v slots picked rest := by
  induction slots generalizing u v with
  | nil => cases h; exact ⟨[], [], .empty⟩
  | cons a slots ih =>
    cases a with
    | none =>
      obtain ⟨picked, rest, hs⟩ := ih h
      exact ⟨none :: picked, none :: rest, .gap hs⟩
    | some a =>
      cases h with
      | left _ h =>
        obtain ⟨picked, rest, hs⟩ := ih h
        exact ⟨some a :: picked, none :: rest, .left a hs⟩
      | right _ h =>
        obtain ⟨picked, rest, hs⟩ := ih h
        exact ⟨none :: picked, some a :: rest, .right a hs⟩

theorem SlotSplit.data {α : Type*} {u v slots picked rest}
    (h : SlotSplit (α := α) u v slots picked rest) :
    picked.length = slots.length ∧ rest.length = slots.length ∧
      picked.filterMap id = u ∧ rest.filterMap id = v := by
  induction h with
  | empty => exact ⟨rfl, rfl, rfl, rfl⟩
  | gap h ih => simpa using ih
  | left a h ih => simpa using ih
  | right a h ih => simpa using ih

theorem SlotSplit.append {α : Type*} {u v slots picked rest}
    (h : SlotSplit (α := α) u v slots picked rest) (ws : WellNestedMCFG.Tuple α) :
    appendSlots picked (appendSlots rest ws) = appendSlots slots ws := by
  induction h generalizing ws with
  | empty => rfl
  | gap h ih => cases ws <;> simp [appendSlots, ih]
  | left a h ih => cases ws <;> simp [appendSlots, ih]
  | right a h ih => cases ws <;> simp [appendSlots, ih]

theorem appendSlots_empty {α : Type*} {slots : List (Option α)} {ws : WellNestedMCFG.Tuple α}
    (hs : slots.filterMap id = []) (hl : slots.length = ws.length) :
    appendSlots slots ws = ws := by
  induction slots generalizing ws with
  | nil =>
    have he : ws = [] := by simpa using hl.symm
    subst ws
    rfl
  | cons a slots ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      cases a with
      | some a => simp at hs
      | none => simp only [List.length_cons, Nat.succ.injEq] at hl; simp [appendSlots, ih hs hl]

theorem Decomposition.appendSlots {α : Type*} {M : WellNestedMCFG.Language α} {w : WellNestedMCFG.Word α}
    (hd : Decomposition M w) {r : ℕ} {slots : List (Option α)} {ws : WellNestedMCFG.Tuple α}
    (hs : slots.filterMap id = w) (hl : slots.length = r)
    (hw : UniversalTuples M r ws) : UniversalTuples M r (appendSlots slots ws) := by
  induction hd generalizing slots ws with
  | empty =>
    rw [appendSlots_empty hs (hl.trans hw.arity.symm)]
    exact hw
  | part hu hv hi ih =>
    obtain ⟨picked, rest, hsplit⟩ := split_slots slots (hs ▸ hi)
    obtain ⟨hpLen, hrLen, hpWord, hrWord⟩ := hsplit.data
    have hrest := ih hrWord (hrLen.trans hl) hw
    have hletter := UniversalTuples.letter (slotSides picked) hrest
      (by simpa [slotSides] using hpLen.trans hl) (by rwa [slotSides_word, hpWord])
    rw [surround_slotSides, hsplit.append] at hletter
    exact hletter

theorem UniversalTuples.appendSlots_neutral {α β : Type*} [Finite α] [AddCommGroup β]
    (weight : α → β) {r : ℕ} {slots : List (Option α)} {ws : WellNestedMCFG.Tuple α}
    (hw : UniversalTuples (minimalNeutral weight) r ws)
    (hl : slots.length = r) (hz : value weight (slots.filterMap id) = 0) :
    UniversalTuples (minimalNeutral weight) r (appendSlots slots ws) :=
  (neutral_decomposition weight hz).appendSlots rfl hl hw

end WellNestedWordProblem.MCFG
