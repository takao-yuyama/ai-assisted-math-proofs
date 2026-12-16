import KanazawaSalvati.Instantiation

/-! Encoding tuple boundaries and splitting at a chosen representative subword. -/

namespace WellNestedWordProblem.MCFG

theorem prependWord_assoc {α : Type*} (u v : WellNestedMCFG.Word α) (ws : WellNestedMCFG.Tuple α) :
    prependWord u (prependWord v ws) = prependWord (u ++ v) ws := by
  cases ws <;> simp [prependWord, List.append_assoc]

theorem deserialize_prepend {γ : Type*} (u : WellNestedMCFG.Word γ) (input : List (Option γ)) :
    deserialize (u.map some ++ input) = prependWord u (deserialize input) := by
  induction u with
  | nil => cases he : deserialize input <;> simp [prependWord, he]
  | cons a u ih => simp [deserialize, ih, prependWord_assoc]

def serialize {γ : Type*} : WellNestedMCFG.Tuple γ → List (Option γ)
  | [] => []
  | [w] => w.map some
  | w :: v :: ws => w.map some ++ none :: serialize (v :: ws)

theorem deserialize_serialize {γ : Type*} (ws : WellNestedMCFG.Tuple γ) (hne : ws ≠ []) :
    deserialize (serialize ws) = ws := by
  revert hne
  induction ws with
  | nil => simp
  | cons w ws ih =>
    intro _
    cases ws with
    | nil => simpa [serialize, deserialize, prependWord] using deserialize_prepend w []
    | cons v ws =>
      rw [serialize, deserialize_prepend, deserialize, ih (by simp)]
      simp [prependWord]

theorem serialize_projection {γ δ : Type*} (project : γ → Option δ) (ws : WellNestedMCFG.Tuple γ) :
    (serialize ws).filterMap (fun t => t.bind project) = ws.flatten.filterMap project := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases ws with
    | nil => simp [serialize, List.filterMap_map]
    | cons v ws => simp [serialize, List.filterMap_map, ih]

theorem terminalProjection_serialize {α : Type*} (ts : List (WellNestedMCFG.Term α)) :
    terminalProjection (serialize ts) = WellNestedMCFG.terminals ts := by
  let project : WellNestedMCFG.Symbol α → Option α := fun s => match s with | .inl a => some a | .inr _ => none
  have hf : (fun t : Option (WellNestedMCFG.Symbol α) => t.bind project) =
      (fun t => match t with | some (.inl a) => some a | _ => none) := by
    funext t
    cases t with
    | none => rfl
    | some s => cases s <;> rfl
  have he := serialize_projection project ts
  rw [hf] at he
  exact he

theorem serialize_boundaries {γ : Type*} (ws : WellNestedMCFG.Tuple γ) :
    (serialize ws).countP Option.isNone = ws.length - 1 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases ws with
    | nil => simp [serialize, List.countP_map, Function.comp_def]
    | cons v ws => simp [serialize, List.countP_map, Function.comp_def, ih]

theorem SplitRepresentative.boundaries {α : Type*} {u input markers pieces}
    (h : SplitRepresentative (α := α) u input markers pieces) :
    markers.countP Option.isNone = input.countP Option.isNone := by
  induction h <;> simp_all

theorem split_tuple_representative {α : Type*} (ts : List (WellNestedMCFG.Term α)) (hne : ts ≠ [])
    {u : WellNestedMCFG.Word α} (hu : u.Sublist (WellNestedMCFG.terminals ts)) :
    ∃ layout : Layout u ts.length, ∃ pieces : List (WellNestedMCFG.Term α),
      pieces.length = layout.markers.length + 1 ∧
      instantiate (Sum.inl : α → WellNestedMCFG.Symbol α) layout.markers pieces = ts := by
  have hu' : u.Sublist (terminalProjection (serialize ts)) := by
    rwa [terminalProjection_serialize]
  obtain ⟨markers, pieces, h⟩ := split_representative_exists hu'
  let layout : Layout u ts.length :=
    ⟨markers, h.letters, by rw [h.boundaries, serialize_boundaries]⟩
  exact ⟨layout, pieces, h.length, h.instantiate.trans (deserialize_serialize ts hne)⟩

end WellNestedWordProblem.MCFG
