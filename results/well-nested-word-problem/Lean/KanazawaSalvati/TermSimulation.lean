import KanazawaSalvati.NestedAssembly
import KanazawaSalvati.SlotRegroup

/-! Simulation of a neutral composition with an arbitrary finite body. -/

namespace WellNestedWordProblem.MCFG

theorem colorProjection_components {α : Type*} (args : List (WellNestedMCFG.Tuple α)) (vs : List WellNestedMCFG.Variable)
    (i : ℕ) :
    colorProjection i (vs.map (fun v => (v.1, (args.getD v.1 []).getD v.2 []))) =
      (((vs.filter (fun v => v.1 == i)).map Prod.snd).map
        (fun j => (args.getD i []).getD j [])) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases he : v.1 = i
    · simp [colorProjection, he] at ih ⊢
      exact ih
    · simp [colorProjection, he] at ih ⊢
      exact ih

theorem simulate_terms {α β : Type*} [Finite α] [AddCommGroup β]
    (weight : α → β) {r : ℕ} (args : List (WellNestedMCFG.Tuple α))
    (hargs : ∀ i, UniversalTuples (minimalNeutral weight) r (pad r (args.getD i [])))
    (ts : List (WellNestedMCFG.Term α)) (hne : ts ≠ [])
    (hc : WellNestedMCFG.NoAlternation ((WellNestedMCFG.vars ts).map Prod.fst))
    (ho : ∀ i, ((WellNestedMCFG.vars ts).filter (fun v => v.1 == i)).map Prod.snd =
      List.range ((args.getD i []).length))
    (hz : value weight (WellNestedMCFG.terminals ts) = 0)
    (hvlen : (WellNestedMCFG.vars ts).length ≤ r)
    (htlen : ts.length + (WellNestedMCFG.terminals ts).length ≤ r) :
    UniversalTuples (minimalNeutral weight) r (pad r (WellNestedMCFG.evalTerms args ts)) := by
  obtain ⟨layout, pieces, hlen, hinst⟩ :=
    split_tuple_representative ts hne (List.Sublist.refl (WellNestedMCFG.terminals ts))
  have hvars : WellNestedMCFG.vars pieces = WellNestedMCFG.vars ts := by
    rw [← hinst, vars_instantiate _ _ hlen]
  have ht : WellNestedMCFG.terminals pieces = [] := by
    have hh := terminals_length_instantiate layout.markers pieces hlen
    rw [hinst, layout.letters] at hh
    have hn : (WellNestedMCFG.terminals pieces).length = 0 := by omega
    exact List.length_eq_zero_iff.mp hn
  have hc' : WellNestedMCFG.NoAlternation (((WellNestedMCFG.vars pieces).map
      (fun v => (v.1, (args.getD v.1 []).getD v.2 []))).map Prod.fst) := by
    simpa only [List.map_map, Function.comp_def, hvars] using hc
  have hp : ∀ i, colorProjection i ((WellNestedMCFG.vars pieces).map
      (fun v => (v.1, (args.getD v.1 []).getD v.2 []))) = [] ∨
        colorProjection i ((WellNestedMCFG.vars pieces).map
          (fun v => (v.1, (args.getD v.1 []).getD v.2 []))) = args.getD i [] := by
    intro i
    right
    rw [colorProjection_components, hvars, ho i, map_getD_range]
  have hd := universalTuples_nested_assembly args hargs _ hc' hp
    (by simpa [hvars] using hvlen)
  simp only [List.map_map, Function.comp_def] at hd
  have hreg := (regroup_variables pieces ht).map_flatMap (WellNestedMCFG.evalSymbol args)
  simp only [List.map_map, Function.comp_def, List.flatMap_singleton, WellNestedMCFG.evalSymbol] at hreg
  change Regroup ((WellNestedMCFG.vars pieces).map (fun v => (args.getD v.1 []).getD v.2 []))
    (WellNestedMCFG.evalTerms args pieces) at hreg
  have hpLen : pieces.length = ts.length + (WellNestedMCFG.terminals ts).length := by
    have hm := layout.marker_length
    have hpos := List.length_pos_iff.mpr hne
    omega
  have hchunksLen : (WellNestedMCFG.evalTerms args pieces).length ≤ r := by
    simpa [WellNestedMCFG.evalTerms, hpLen] using htlen
  have hchunksNe : WellNestedMCFG.evalTerms args pieces ≠ [] := by
    intro he
    have := congrArg List.length he
    simp only [WellNestedMCFG.evalTerms, List.length_map, List.length_nil] at this
    omega
  have hchunks := hd.regroup_pad hchunksNe hchunksLen hreg
  let slots := layout.markers ++ [none]
  have hslots : slots.length = (WellNestedMCFG.evalTerms args pieces).length := by
    simp only [slots, List.length_append, List.length_singleton, WellNestedMCFG.evalTerms, List.length_map]
    exact hlen.symm
  have hlong : (slots ++ List.replicate (r - (WellNestedMCFG.evalTerms args pieces).length) none).length = r := by
    simp only [List.length_append, List.length_replicate, hslots]
    omega
  have hz' : value weight ((slots ++ List.replicate
      (r - (WellNestedMCFG.evalTerms args pieces).length) none).filterMap id) = 0 := by
    have he : ([none] ++ List.replicate (r - (WellNestedMCFG.evalTerms args pieces).length) none).filterMap
        (id : Option α → Option α) = [] := by simp
    change value weight ((layout.markers ++ [none] ++ List.replicate
      (r - (WellNestedMCFG.evalTerms args pieces).length) none).filterMap id) = 0
    rw [List.append_assoc, List.filterMap_append, he, List.append_nil, layout.letters]
    exact hz
  have hdecorated := hchunks.appendSlots_neutral weight hlong hz'
  rw [appendSlots_padding hslots] at hdecorated
  have hheadNe : instantiate id layout.markers (WellNestedMCFG.evalTerms args pieces) ≠ [] := by
    intro he
    have hh := instantiate_length id layout.markers (WellNestedMCFG.evalTerms args pieces)
      (by simpa [WellNestedMCFG.evalTerms] using hlen)
    simp [he] at hh
  have heval : instantiate id layout.markers (WellNestedMCFG.evalTerms args pieces) = WellNestedMCFG.evalTerms args ts := by
    rw [← instantiate_eval, hinst]
  have hheadLen : (instantiate id layout.markers (WellNestedMCFG.evalTerms args pieces)).length ≤ r := by
    rw [heval]
    simp only [WellNestedMCFG.evalTerms, List.length_map]
    omega
  have hout := hdecorated.regroup_pad hheadNe hheadLen
    (regroup_instantiation layout.markers (WellNestedMCFG.evalTerms args pieces) (by simpa [WellNestedMCFG.evalTerms] using hlen))
  rw [heval] at hout
  exact hout

end WellNestedWordProblem.MCFG
