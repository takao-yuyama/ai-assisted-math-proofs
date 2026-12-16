import KanazawaSalvati.Substitution

namespace WellNestedWordProblem.MCFG

def bodyTemplate {α : Type*} (layouts : List (List (Option α))) (i : ℕ) : List (WellNestedMCFG.Term α) :=
  if hi : i < layouts.length then
    instantiate Sum.inl (layouts[i]'hi) (variableTuple ((layouts[i]'hi).length + 1) i)
  else []

def bodyReplacement {α : Type*} (layouts : List (List (Option α))) (v : WellNestedMCFG.Variable) : WellNestedMCFG.Term α :=
  (bodyTemplate layouts v.1).getD v.2 []

theorem bodyTemplate_length {α : Type*} (layouts : List (List (Option α))) (i : ℕ) :
    (bodyTemplate layouts i).length =
      if hi : i < layouts.length then (layouts[i]'hi).countP Option.isNone + 1 else 0 := by
  unfold bodyTemplate
  split
  · exact instantiate_length _ _ _ (by simp [variableTuple])
  · rfl

theorem bodyTemplate_vars {α : Type*} (layouts : List (List (Option α))) (i : ℕ) :
    WellNestedMCFG.vars (bodyTemplate layouts i) =
      if hi : i < layouts.length then
        (List.range ((layouts[i]'hi).length + 1)).map (fun j => (i, j)) else [] := by
  unfold bodyTemplate
  split
  · rw [vars_instantiate _ _ (by simp [variableTuple]), vars_variableTuple]
  · rfl

theorem vars_getD_mem {α : Type*} (ts : List (WellNestedMCFG.Term α)) (j : ℕ) {v : WellNestedMCFG.Variable}
    (hv : v ∈ WellNestedMCFG.vars [ts.getD j []]) : v ∈ WellNestedMCFG.vars ts := by
  by_cases hj : j < ts.length
  · rw [← List.getElem_eq_getD (h := hj)] at hv
    obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp hv
    apply List.mem_filterMap.mpr
    refine ⟨s, List.mem_flatten.mpr ⟨ts[j], List.getElem_mem hj, ?_⟩, he⟩
    simpa using hs
  · simp [List.getD, List.getElem?_eq_none (by omega : ts.length ≤ j), WellNestedMCFG.vars] at hv

theorem bodyReplacement_color {α : Type*} (layouts : List (List (Option α)))
    (v w : WellNestedMCFG.Variable) (hw : w ∈ WellNestedMCFG.vars [bodyReplacement layouts v]) : w.1 = v.1 := by
  have hm := vars_getD_mem (bodyTemplate layouts v.1) v.2 hw
  rw [bodyTemplate_vars] at hm
  split at hm
  · obtain ⟨j, hj, he⟩ := List.mem_map.mp hm
    simpa only using congrArg (fun x : WellNestedMCFG.Variable => x.1) he.symm
  · simp at hm

theorem vars_component_range {α : Type*} (ts : List (WellNestedMCFG.Term α)) :
    (List.range ts.length).flatMap (fun j => WellNestedMCFG.vars [ts.getD j []]) = WellNestedMCFG.vars ts := by
  rw [← List.flatMap_map (fun j => ts.getD j []) (fun t => WellNestedMCFG.vars [t]), map_getD_range ts []]
  simp [WellNestedMCFG.vars, ← List.flatMap_def]

theorem bodyReplacement_order {α : Type*} (layouts : List (List (Option α)))
    (ts : List (WellNestedMCFG.Term α))
    (ho : ∀ i, ((WellNestedMCFG.vars ts).filter (fun v => v.1 == i)).map Prod.snd =
      List.range (bodyTemplate layouts i).length) (i : ℕ) :
    ((WellNestedMCFG.vars (replaceTerms (bodyReplacement layouts) ts)).filter (fun v => v.1 == i)).map Prod.snd =
      if hi : i < layouts.length then List.range ((layouts[i]'hi).length + 1) else [] := by
  rw [vars_replaceTerms, filter_color_flatMap _ (bodyReplacement_color layouts),
    filter_color_rebuild, ho i, List.flatMap_map]
  change ((List.range (bodyTemplate layouts i).length).flatMap
    (fun j => WellNestedMCFG.vars [(bodyTemplate layouts i).getD j []])).map Prod.snd = _
  rw [vars_component_range, bodyTemplate_vars]
  split <;> simp [List.map_map, Function.comp_def]

theorem bodyReplacement_noAlternation {α : Type*} (layouts : List (List (Option α)))
    (ts : List (WellNestedMCFG.Term α)) (h : WellNestedMCFG.NoAlternation ((WellNestedMCFG.vars ts).map Prod.fst)) :
    WellNestedMCFG.NoAlternation ((WellNestedMCFG.vars (replaceTerms (bodyReplacement layouts) ts)).map Prod.fst) :=
  noAlternation_replaceTerms _ (bodyReplacement_color layouts) ts h

end WellNestedWordProblem.MCFG
