import KanazawaSalvati.InstantiationProjection
import KanazawaSalvati.Stuttering

namespace WellNestedWordProblem.MCFG

def replaceSymbol {α : Type*} (f : WellNestedMCFG.Variable → WellNestedMCFG.Term α) : WellNestedMCFG.Symbol α → WellNestedMCFG.Term α
  | .inl a => [.inl a]
  | .inr v => f v

def replaceTerms {α : Type*} (f : WellNestedMCFG.Variable → WellNestedMCFG.Term α) (ts : List (WellNestedMCFG.Term α)) : List (WellNestedMCFG.Term α) :=
  ts.map (List.flatMap (replaceSymbol f))

theorem replaceTerms_length {α : Type*} (f : WellNestedMCFG.Variable → WellNestedMCFG.Term α) (ts : List (WellNestedMCFG.Term α)) :
    (replaceTerms f ts).length = ts.length := by simp [replaceTerms]

theorem vars_replaceTerms {α : Type*} (f : WellNestedMCFG.Variable → WellNestedMCFG.Term α) (ts : List (WellNestedMCFG.Term α)) :
    WellNestedMCFG.vars (replaceTerms f ts) = (WellNestedMCFG.vars ts).flatMap (fun v => WellNestedMCFG.vars [f v]) := by
  unfold WellNestedMCFG.vars replaceTerms
  rw [Regroup.flatten_map_flatMap]
  induction ts.flatten with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [replaceSymbol, ih]

theorem eval_replaceTerms {α : Type*} (f : WellNestedMCFG.Variable → WellNestedMCFG.Term α)
    (oldArgs newArgs : List (WellNestedMCFG.Tuple α)) (ts : List (WellNestedMCFG.Term α))
    (he : ∀ v, (f v).flatMap (WellNestedMCFG.evalSymbol newArgs) = WellNestedMCFG.evalSymbol oldArgs (.inr v)) :
    WellNestedMCFG.evalTerms newArgs (replaceTerms f ts) = WellNestedMCFG.evalTerms oldArgs ts := by
  unfold WellNestedMCFG.evalTerms replaceTerms
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def]
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro s _
  cases s with
  | inl a => rfl
  | inr v => exact he v

theorem filter_color_flatMap (blocks : WellNestedMCFG.Variable → List WellNestedMCFG.Variable)
    (hc : ∀ v w, w ∈ blocks v → w.1 = v.1) (vs : List WellNestedMCFG.Variable) (i : ℕ) :
    (vs.flatMap blocks).filter (fun v => v.1 == i) =
      (vs.filter (fun v => v.1 == i)).flatMap blocks := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases he : v.1 = i
    · have hb : (blocks v).filter (fun w => w.1 == i) = blocks v :=
        List.filter_eq_self.mpr (fun w hw => by simpa only [beq_iff_eq] using (hc v w hw).trans he)
      simp [he, hb, ih]
    · have hb : (blocks v).filter (fun w => w.1 == i) = [] :=
        List.filter_eq_nil_iff.mpr (fun w hw => by
          simpa only [beq_iff_eq] using (show w.1 ≠ i by rw [hc v w hw]; exact he))
      simp [he, hb, ih]

theorem filter_color_rebuild (vs : List WellNestedMCFG.Variable) (i : ℕ) :
    (vs.filter (fun v => v.1 == i)) =
      (((vs.filter (fun v => v.1 == i)).map Prod.snd).map (fun j => (i, j))) := by
  rw [List.map_map]
  calc
    _ = List.map id (vs.filter (fun v => v.1 == i)) := by simp
    _ = _ := by
      apply List.map_congr_left
      intro v hv
      have he : v.1 = i := by simpa only [beq_iff_eq] using (List.mem_filter.mp hv).2
      exact Prod.ext he rfl

theorem noAlternation_replaceTerms {α : Type*} (f : WellNestedMCFG.Variable → WellNestedMCFG.Term α)
    (hc : ∀ v w, w ∈ WellNestedMCFG.vars [f v] → w.1 = v.1) (ts : List (WellNestedMCFG.Term α))
    (hn : WellNestedMCFG.NoAlternation ((WellNestedMCFG.vars ts).map Prod.fst)) :
    WellNestedMCFG.NoAlternation ((WellNestedMCFG.vars (replaceTerms f ts)).map Prod.fst) := by
  rw [vars_replaceTerms, List.map_flatMap]
  apply hn.flatMap Prod.fst (fun v => (WellNestedMCFG.vars [f v]).map Prod.fst)
  intro v i hi
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
  exact hc v w hw

end WellNestedWordProblem.MCFG
