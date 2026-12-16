import KanazawaSalvati.Grammar

/-!
The finite layouts used to remove a representative from a tuple. An ordinary
component boundary is `none`; a removed representative letter is `some a`.
Instantiation puts those letters back and concatenates across their cuts.
-/

namespace WellNestedWordProblem.MCFG

def prependWord {α : Type*} (u : WellNestedMCFG.Word α) : WellNestedMCFG.Tuple α → WellNestedMCFG.Tuple α
  | [] => []
  | w :: ws => (u ++ w) :: ws

@[simp] theorem prependWord_length {α : Type*} (u : WellNestedMCFG.Word α) (ws : WellNestedMCFG.Tuple α) :
    (prependWord u ws).length = ws.length := by cases ws <;> rfl

def instantiate {α γ : Type*} (embed : α → γ) : List (Option α) → WellNestedMCFG.Tuple γ → WellNestedMCFG.Tuple γ
  | _, [] => []
  | [], w :: _ => [w]
  | none :: markers, w :: ws => w :: instantiate embed markers ws
  | some a :: markers, w :: ws => prependWord (w ++ [embed a]) (instantiate embed markers ws)

theorem instantiate_prepend {α γ : Type*} (embed : α → γ) (markers : List (Option α))
    (pieces : WellNestedMCFG.Tuple γ) (u : WellNestedMCFG.Word γ) :
    instantiate embed markers (prependWord u pieces) =
      prependWord u (instantiate embed markers pieces) := by
  cases pieces with
  | nil => simp [instantiate, prependWord]
  | cons w ws =>
    cases markers with
    | nil => rfl
    | cons m markers =>
      cases m with
      | none => rfl
      | some a =>
        cases he : instantiate embed markers ws <;>
          simp [instantiate, prependWord, he, List.append_assoc]

def deserialize {γ : Type*} : List (Option γ) → WellNestedMCFG.Tuple γ
  | [] => [[]]
  | none :: w => [] :: deserialize w
  | some a :: w => prependWord [a] (deserialize w)

def terminalProjection {α : Type*} (w : List (Option (WellNestedMCFG.Symbol α))) : WellNestedMCFG.Word α :=
  w.filterMap (fun t => match t with | some (.inl a) => some a | _ => none)

inductive SplitRepresentative {α : Type*} :
    WellNestedMCFG.Word α → List (Option (WellNestedMCFG.Symbol α)) → List (Option α) → List (WellNestedMCFG.Term α) → Prop
  | empty : SplitRepresentative [] [] [] [[]]
  | keepVar (v : WellNestedMCFG.Variable) {u input markers pieces}
      (h : SplitRepresentative u input markers pieces) :
      SplitRepresentative u (some (.inr v) :: input) markers (prependWord [.inr v] pieces)
  | keep (a : α) {u input markers pieces}
      (h : SplitRepresentative u input markers pieces) :
      SplitRepresentative u (some (.inl a) :: input) markers (prependWord [.inl a] pieces)
  | remove (a : α) {u input markers pieces}
      (h : SplitRepresentative u input markers pieces) :
      SplitRepresentative (a :: u) (some (.inl a) :: input) (some a :: markers) ([] :: pieces)
  | boundary {u input markers pieces} (h : SplitRepresentative u input markers pieces) :
      SplitRepresentative u (none :: input) (none :: markers) ([] :: pieces)

theorem split_representative_exists {α : Type*} {u : WellNestedMCFG.Word α}
    {input : List (Option (WellNestedMCFG.Symbol α))} (hu : u.Sublist (terminalProjection input)) :
    ∃ markers pieces, SplitRepresentative u input markers pieces := by
  induction input generalizing u with
  | nil =>
    have he : u = [] := List.sublist_nil.mp hu
    subst u
    exact ⟨[], [[]], .empty⟩
  | cons token input ih =>
    cases token with
    | none =>
      obtain ⟨markers, pieces, h⟩ := ih hu
      exact ⟨none :: markers, [] :: pieces, .boundary h⟩
    | some s =>
      cases s with
      | inr v =>
        obtain ⟨markers, pieces, h⟩ := ih hu
        exact ⟨markers, prependWord [.inr v] pieces, .keepVar v h⟩
      | inl a =>
        change u.Sublist (a :: terminalProjection input) at hu
        cases hu with
        | cons _ h =>
          obtain ⟨markers, pieces, h⟩ := ih h
          exact ⟨markers, prependWord [.inl a] pieces, .keep a h⟩
        | cons_cons _ h =>
          obtain ⟨markers, pieces, h⟩ := ih h
          exact ⟨some a :: markers, [] :: pieces, .remove a h⟩

theorem SplitRepresentative.length {α : Type*} {u input markers pieces}
    (h : SplitRepresentative (α := α) u input markers pieces) :
    pieces.length = markers.length + 1 := by
  induction h with
  | empty => rfl
  | keepVar v h ih => simpa using ih
  | keep a h ih => simpa using ih
  | remove a h ih => simp [ih]
  | boundary h ih => simp [ih]

theorem SplitRepresentative.letters {α : Type*} {u input markers pieces}
    (h : SplitRepresentative (α := α) u input markers pieces) : markers.filterMap id = u := by
  induction h with
  | empty => rfl
  | keepVar v h ih => exact ih
  | keep a h ih => exact ih
  | remove a h ih => simpa using ih
  | boundary h ih => simpa using ih

theorem SplitRepresentative.instantiate {α : Type*} {u input markers pieces}
    (h : SplitRepresentative (α := α) u input markers pieces) :
    instantiate (Sum.inl : α → WellNestedMCFG.Symbol α) markers pieces = deserialize input := by
  induction h with
  | empty => rfl
  | keepVar v h ih => simpa [deserialize, instantiate_prepend] using congrArg (prependWord [.inr v]) ih
  | keep a h ih => simpa [deserialize, instantiate_prepend] using congrArg (prependWord [.inl a]) ih
  | remove a h ih =>
    change prependWord [.inl a] (WellNestedWordProblem.MCFG.instantiate Sum.inl _ _) =
      prependWord [.inl a] (deserialize _)
    exact congrArg (prependWord [.inl a]) ih
  | boundary h ih =>
    change [] :: WellNestedWordProblem.MCFG.instantiate Sum.inl _ _ = [] :: deserialize _
    exact congrArg (List.cons []) ih

end WellNestedWordProblem.MCFG
