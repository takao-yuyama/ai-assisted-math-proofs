import KanazawaSalvati.UniversalGrammar
import WellNestedMCFG.NestedOrder

/-! Checking well-nestedness of the explicit universal rule schemata. -/

namespace WellNestedWordProblem.MCFG

theorem sublist_remove_prefix {α : Type*} {a : α} {rest u v : List α}
    (ha : a ∉ u) (h : (a :: rest).Sublist (u ++ v)) : (a :: rest).Sublist v := by
  obtain ⟨l₁, l₂, he, h₁, h₂⟩ := List.sublist_append_iff.mp h
  cases l₁ with
  | nil => simpa using he ▸ h₂
  | cons b bs =>
    have hab : a = b := (List.cons.inj he).1
    exact False.elim (ha (hab ▸ h₁.subset (by simp)))

theorem no_middle_alternation {u v z : List ℕ}
    (hu : 1 ∉ u) (hv : 0 ∉ v) (hz : 1 ∉ z) :
    ¬ [1, 0, 1].Sublist (u ++ v ++ z) := by
  intro h
  have h' : [1, 0, 1].Sublist (v ++ z) :=
    sublist_remove_prefix hu (by simpa [List.append_assoc] using h)
  have hrev : [1, 0, 1].Sublist (z.reverse ++ v.reverse) := by
    simpa using h'.reverse
  have h'' := sublist_remove_prefix (by simpa using hz) hrev
  have : (0 : ℕ) ∈ v.reverse := h''.subset (by simp)
  exact hv (by simpa using this)

theorem noCrossing_single (vs : List WellNestedMCFG.Variable) (hvs : ∀ v ∈ vs, v.1 = 0) :
    WellNestedMCFG.NoCrossing vs := by
  intro i i' j k j' k' hne _ _ h
  have hi := hvs (i, j) (h.subset (by simp))
  have hi' := hvs (i', j') (h.subset (by simp))
  exact hne (hi.trans hi'.symm)

theorem noCrossing_insert (xs ys : List WellNestedMCFG.Variable)
    (hx : ∀ x ∈ xs, x.1 = 0) (hy : ∀ y ∈ ys, y.1 = 1) (gap : ℕ) :
    WellNestedMCFG.NoCrossing (xs.take gap ++ ys ++ xs.drop gap) := by
  intro i i' j k j' k' hne _ _ h
  have hmem (v : WellNestedMCFG.Variable) (hv : v ∈ xs.take gap ++ ys ++ xs.drop gap) :
      v.1 = 0 ∨ v.1 = 1 := by
    simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact Or.inl (hx v (List.mem_of_mem_take hv))
    · exact Or.inr (hy v hv)
    · exact Or.inl (hx v (List.mem_of_mem_drop hv))
  have hi := hmem (i, j) (h.subset (by simp))
  have hi' := hmem (i', j') (h.subset (by simp))
  change i = 0 ∨ i = 1 at hi
  change i' = 0 ∨ i' = 1 at hi'
  have hp : ¬ [1, 0, 1].Sublist
      ((xs.take gap).map Prod.fst ++ ys.map Prod.fst ++ (xs.drop gap).map Prod.fst) := by
    apply no_middle_alternation
    · simp only [List.mem_map, not_exists, not_and]
      intro v hv he
      have := hx v (List.mem_of_mem_take hv)
      omega
    · simp only [List.mem_map, not_exists, not_and]
      intro v hv he
      have := hy v hv
      omega
    · simp only [List.mem_map, not_exists, not_and]
      intro v hv he
      have := hx v (List.mem_of_mem_drop hv)
      omega
  have hm := h.map Prod.fst
  simp only [List.map_cons, List.map_nil, List.map_append] at hm
  rcases hi with hi | hi <;> rcases hi' with hi' | hi'
  · exact hne (hi.trans hi'.symm)
  · subst i; subst i'
    exact hp ((List.sublist_cons_self _ _).trans hm)
  · subst i; subst i'
    exact hp ((List.prefix_append [1, 0, 1] [0]).sublist.trans hm)
  · exact hne (hi.trans hi'.symm)

theorem vars_singletons {α : Type*} (vs : List WellNestedMCFG.Variable) :
    WellNestedMCFG.vars (vs.map (fun v => [Sum.inr v] : WellNestedMCFG.Variable → WellNestedMCFG.Term α)) = vs := by
  simp [WellNestedMCFG.vars, ← List.flatMap_def, ← List.map_eq_flatMap]

theorem vars_insertVariableTuple {α : Type*} (r gap : ℕ) :
    WellNestedMCFG.vars (insertTuple (variableTuple (α := α) r 0) (variableTuple r 1) gap) =
      ((List.range r).map (fun j => (0, j))).take gap ++
      (List.range r).map (fun j => (1, j)) ++
      ((List.range r).map (fun j => (0, j))).drop gap := by
  have he : insertTuple (variableTuple (α := α) r 0) (variableTuple r 1) gap =
      ((((List.range r).map (fun j => (0, j))).take gap ++
      (List.range r).map (fun j => (1, j)) ++
      ((List.range r).map (fun j => (0, j))).drop gap).map
        (fun v => [Sum.inr v])) := by
    simp [insertTuple, variableTuple, List.map_take, List.map_drop, List.map_map,
      Function.comp_def]
  rw [he, vars_singletons]

theorem unaryRule_wellNested {α : Type*} (r : ℕ) (A : Fin 2) (ts : List (WellNestedMCFG.Term α))
    (hvars : WellNestedMCFG.vars ts = (List.range r).map (fun j => (0, j))) :
    (WellNestedMCFG.Rule.mk A [0] ts).WellNested (universalArity r) := by
  constructor
  · rw [hvars, bodyVariables_unary]
  constructor
  · intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst i
    simp [hvars, List.filter_map, List.map_map, Function.comp_def, universalArity]
  · rw [hvars]
    apply noCrossing_single
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    rfl

theorem binaryRule_wellNested {α : Type*} (r gap : ℕ) (ts : List (WellNestedMCFG.Term α))
    (hvars : WellNestedMCFG.vars ts =
      ((List.range r).map (fun j => (0, j))).take gap ++
      (List.range r).map (fun j => (1, j)) ++
      ((List.range r).map (fun j => (0, j))).drop gap) :
    (WellNestedMCFG.Rule.mk 0 [0, 0] ts).WellNested (universalArity r) := by
  constructor
  · rw [hvars, bodyVariables_binary]
    have h : (((List.range r).map (fun j => (0, j))).take gap ++
        ((List.range r).map (fun j => (1, j)) ++
          ((List.range r).map (fun j => (0, j))).drop gap)).Perm
        (((List.range r).map (fun j => (0, j))).take gap ++
          (((List.range r).map (fun j => (0, j))).drop gap ++
            (List.range r).map (fun j => (1, j)))) :=
      List.perm_append_comm.append_left _
    simpa only [← List.append_assoc, List.take_append_drop] using h
  constructor
  · intro i hi
    have his : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases his with rfl | rfl <;>
      simp [hvars, ← List.map_take, ← List.map_drop, List.filter_map,
        List.map_map, Function.comp_def, universalArity]
    rw [← List.take_range, List.take_append_drop]
  · rw [hvars]
    apply noCrossing_insert
    · intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rfl
    · intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rfl

theorem UniversalRule.wellNested {α : Type*} {M : WellNestedMCFG.Language α} {r : ℕ}
    {p : WellNestedMCFG.Rule α (Fin 2)} (h : UniversalRule M r p) : p.WellNested (universalArity r) := by
  cases h with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · simp [WellNestedMCFG.vars, WellNestedMCFG.bodyVariables]
    · intro i hi; simp at hi
    · simp [WellNestedMCFG.vars]
  | letter sides hs hm =>
    apply unaryRule_wellNested
    rw [vars_surround sides _ (by simpa [variableTuple] using hs), vars_variableTuple]
  | regroup ts ht hreg =>
    apply unaryRule_wellNested
    have he : WellNestedMCFG.vars ts = WellNestedMCFG.vars (variableTuple (α := α) r 0) :=
      congrArg (List.filterMap (fun s : WellNestedMCFG.Symbol α => match s with
        | .inl _ => none | .inr v => some v)) hreg.flatten_eq
    rw [he, vars_variableTuple]
  | binary i hi ts ht hreg =>
    apply binaryRule_wellNested r i
    have he : WellNestedMCFG.vars ts = WellNestedMCFG.vars
        (insertTuple (variableTuple (α := α) r 0) (variableTuple r 1) i) :=
      congrArg (List.filterMap (fun s : WellNestedMCFG.Symbol α => match s with
        | .inl _ => none | .inr v => some v)) hreg.flatten_eq
    rw [he, vars_insertVariableTuple]
  | start =>
    apply unaryRule_wellNested
    have he : WellNestedMCFG.vars [(variableTuple (α := α) r 0).flatten] =
        WellNestedMCFG.vars (variableTuple (α := α) r 0) := by
      simp only [WellNestedMCFG.vars, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [he, vars_variableTuple]

theorem universalGrammar_wellNested {α β : Type*} [Finite α] [AddCommMonoid β]
    (weight : α → β) {r : ℕ} (hr : 0 < r) :
    (universalGrammar weight r hr).WellNested :=
  fun _ hp => hp.wellNested

end WellNestedWordProblem.MCFG
