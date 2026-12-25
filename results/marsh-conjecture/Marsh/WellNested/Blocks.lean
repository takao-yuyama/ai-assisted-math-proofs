import Marsh.WellNested.Macro

/-! In a noncrossing layout, one child's components can be removed as a
single block. The expressions between those components become arguments of
a call to that child. -/

namespace Marsh.MCFG

open WellNestedMCFG

variable {α N : Type*}

/-- The complete block of a child, starting at component `j`. -/
def blockLayout (i : ℕ) : ℕ → List (List (Expr α N)) → Layout α N
  | j, [] => [.inr (i, j)]
  | j, es :: gs => .inr (i, j) :: (es.map Sum.inl ++ blockLayout i (j + 1) gs)

@[simp] theorem layoutVars_blockLayout (i j : ℕ) (gs : List (List (Expr α N))) :
    layoutVars (blockLayout i j gs) = (List.range' j (gs.length + 1)).map (i, ·) := by
  induction gs generalizing j with
  | nil => rfl
  | cons es gs ih =>
    change (i, j) :: layoutVars (es.map Sum.inl ++ blockLayout i (j + 1) gs) = _
    simp only [layoutVars_append, layoutVars_exprs, List.nil_append, ih, List.length_cons,
      List.range'_succ, List.map_cons]

@[simp] theorem colors_blockLayout (i j : ℕ) (gs : List (List (Expr α N))) :
    colors (blockLayout i j gs) = List.replicate (gs.length + 1) i := by
  simp [colors, List.map_map, Function.comp_def]

/-- Each child that occurs in the layout occurs with all its components, in order. -/
def ComponentsInOrder (rank : ℕ → ℕ) (xs : Layout α N) : Prop :=
  ∀ i ∈ colors xs,
    ((layoutVars xs).filter (fun v => v.1 == i)).map Prod.snd = List.range (rank i)

theorem exists_exprs_of_layoutVars_eq_nil {xs : Layout α N} (h : layoutVars xs = []) :
    ∃ es : List (Expr α N), xs = es.map Sum.inl := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    cases x with
    | inl e =>
      obtain ⟨es, rfl⟩ := ih (by exact h)
      exact ⟨e :: es, rfl⟩
    | inr v => cases (show v :: layoutVars xs = [] from h)

private theorem peel_variable {xs : Layout α N} {v : Variable} {vs : List Variable}
    (h : layoutVars xs = v :: vs) :
    ∃ (es : List (Expr α N)) (tail : Layout α N),
      xs = es.map Sum.inl ++ .inr v :: tail ∧ layoutVars tail = vs := by
  unfold layoutVars at h
  obtain ⟨before, first, tail, eq, hn, hf, ht⟩ := List.filterMap_eq_cons_iff.mp h
  have he : layoutVars before = [] := List.filterMap_eq_nil_iff.mpr hn
  obtain ⟨es, eqs⟩ := exists_exprs_of_layoutVars_eq_nil he
  have hfirst : first = Sum.inr v := by cases first <;> simp_all
  exact ⟨es, tail, by rw [eq, eqs, hfirst], ht⟩

private theorem parse_block {xs : Layout α N} {i j k : ℕ} {vs : List Variable}
    (h : layoutVars xs = (List.range' j (k + 1)).map (i, ·) ++ vs) :
    ∃ (es : List (Expr α N)) (gs : List (List (Expr α N))) (tail : Layout α N),
      xs = es.map Sum.inl ++ blockLayout i j gs ++ tail ∧ gs.length = k ∧ layoutVars tail = vs := by
  induction k generalizing xs j with
  | zero =>
    obtain ⟨es, tail, he, ht⟩ := peel_variable (by simpa [List.range'_succ] using h)
    exact ⟨es, [], tail, by simpa [blockLayout, List.append_assoc] using he, rfl, ht⟩
  | succ k ih =>
    have h' : layoutVars xs = (i, j) :: ((List.range' (j + 1) (k + 1)).map (i, ·) ++ vs) := by
      simpa only [List.range'_succ, List.map_cons, List.cons_append, Nat.mul_one] using h
    obtain ⟨es, tail, he, ht⟩ := peel_variable h'
    obtain ⟨next, gs, rest, he', hgs, hrest⟩ := ih ht
    refine ⟨es, next :: gs, rest, ?_, by simp [hgs], hrest⟩
    rw [he, he']
    simp [blockLayout, List.append_assoc]

private theorem filter_components_eq_nil {v : List Variable} {i : ℕ}
    (h : i ∉ v.map Prod.fst) : v.filter (fun a => a.1 == i) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  have hb : a.1 ≠ i := fun he => h (List.mem_map.mpr ⟨a, ha, he⟩)
  simpa [beq_iff_eq] using hb

/-- A layout with some variable has an innermost block containing one
child's entire tuple. -/
theorem exists_child_block {rank : ℕ → ℕ} {xs : Layout α N}
    (hnc : NoAlternation (colors xs)) (horder : ComponentsInOrder rank xs)
    (hne : colors xs ≠ []) :
    ∃ (i : ℕ) (before after : Layout α N) (gs : List (List (Expr α N))),
      xs = before ++ blockLayout i 0 gs ++ after ∧
      gs.length + 1 = rank i ∧ i ∉ colors before ∧ i ∉ colors after := by
  obtain ⟨i, before, after, k, hk, h, hb, ha⟩ := hnc.interval hne
  unfold colors at h
  obtain ⟨bs, tail, ht, hbs, htail⟩ := List.map_eq_append_iff.mp (by rw [List.append_assoc] at h; exact h)
  obtain ⟨cs, as, hta, hcs, has⟩ := List.map_eq_append_iff.mp htail
  rw [hta] at ht
  have hi : i ∈ colors xs := by simp [colors, ht, hcs, Nat.ne_of_gt hk]
  have bn := filter_components_eq_nil (show i ∉ bs.map Prod.fst by simpa only [hbs] using hb)
  have an := filter_components_eq_nil (show i ∉ as.map Prod.fst by simpa only [has] using ha)
  have same (v : Variable) (hv : v ∈ cs) : v.1 = i := by
    have hv' := hcs ▸ List.mem_map_of_mem (f := Prod.fst) hv
    exact (List.mem_replicate.mp hv').2
  have cn : cs.filter (fun v => v.1 == i) = cs := by
    apply List.filter_eq_self.mpr
    exact fun v hv => by simp [same v hv]
  have back : cs.map Prod.snd = List.range (rank i) := by
    have := horder i hi
    simpa [ht, List.filter_append, bn, an, cn] using this
  have hcsForm : cs = (List.range (rank i)).map (i, ·) := by
    rw [← back, List.map_map]
    calc
      cs = cs.map id := (List.map_id cs).symm
      _ = cs.map ((fun x : ℕ => (i, x)) ∘ Prod.snd) := by
        apply List.map_congr_left
        intro v hv
        exact Prod.ext (same v hv) rfl
  have rankPos : 0 < rank i := by
    have hk' : cs.length = k := by simpa using congrArg List.length hcs
    have hr : cs.length = rank i := by simpa using congrArg List.length back
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero rankPos.ne'
  have split : layoutVars xs = bs ++ ((List.range' 0 (n + 1)).map (i, ·) ++ as) := by
    rw [ht, hcsForm, hn, List.range_eq_range']
  unfold layoutVars at split
  obtain ⟨left, rest, eq, hleft, hrest⟩ := List.filterMap_eq_append_iff.mp split
  change layoutVars left = bs at hleft
  obtain ⟨es, gs, right, hr, hgs, hright⟩ := parse_block hrest
  refine ⟨i, left ++ es.map Sum.inl, right, gs, ?_, by omega, ?_, ?_⟩
  · simp only [eq, hr, List.append_assoc]
  · simpa [colors, hleft, hbs] using hb
  · simpa [colors, hright, has] using ha

private theorem getD_eq_drop_head {V : Type*} {vs : List V} {i : ℕ} (h : i < vs.length) (d : V) :
    vs.getD i d = vs[i] := by
  rw [List.getD_eq_getElem?_getD, getElem?_pos vs i h]
  rfl

variable {param : Parameters α} {tuple : Tuples α N} {arg : ℕ → Tuple α}

theorem layoutEvaluates_blockLayout_iff {i j : ℕ} {gs : List (List (Expr α N))} {w : Word α}
    (hsize : ((arg i).drop j).length = gs.length + 1) :
    LayoutEvaluates param tuple arg (blockLayout i j gs) w ↔
      ∃ ws, List.Forall₂ (Evaluates param tuple) (gs.map Expr.join) ws ∧
        interpose ((arg i).drop j) ws = w := by
  induction gs generalizing j w with
  | nil =>
    have hj : j < (arg i).length := by simp [List.length_drop] at hsize; omega
    rw [List.drop_eq_getElem_cons hj] at hsize ⊢
    have he : (arg i).drop (j + 1) = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hsize)
    have head_eq := getD_eq_drop_head hj ([] : Word α)
    simp only [blockLayout, layoutEvaluates_cons_iff, TokenEvaluates, head_eq,
      layoutEvaluates_nil_iff, List.append_nil, List.map_nil, List.forall₂_nil_left_iff,
      he, interpose, List.flatten_nil, exists_eq_left]
    constructor
    · rintro ⟨u, v, rfl, rfl, eq⟩
      simpa using eq.symm
    · intro eq
      exact ⟨_, [], rfl, rfl, by simpa using eq.symm⟩
  | cons es gs ih =>
    have hj : j < (arg i).length := by simp [List.length_drop] at hsize; omega
    have hnext : ((arg i).drop (j + 1)).length = gs.length + 1 := by
      rw [List.drop_eq_getElem_cons hj] at hsize
      simp only [List.length_cons] at hsize
      omega
    constructor
    · intro h
      obtain ⟨u, v, hu, hv, rfl⟩ := layoutEvaluates_cons_iff.mp h
      change u = (arg i).getD j [] at hu
      obtain ⟨a, b, ha, hb, rfl⟩ := layoutEvaluates_append_iff.mp hv
      obtain ⟨ws, hws, rfl⟩ := (ih hnext).mp hb
      refine ⟨a :: ws, .cons (layoutEvaluates_exprs_iff.mp ha) hws, ?_⟩
      rw [List.drop_eq_getElem_cons hj, interpose, hu, getD_eq_drop_head hj]
      simp only [List.append_assoc]
    · rintro ⟨ws, hws, rfl⟩
      cases hws with
      | @cons _ v _ vs he htail =>
        rw [List.drop_eq_getElem_cons hj]
        apply layoutEvaluates_cons_iff.mpr
        refine ⟨(arg i)[j], v ++ interpose ((arg i).drop (j + 1)) vs, ?_, ?_, ?_⟩
        · exact (getD_eq_drop_head hj []).symm
        · exact layoutEvaluates_append_iff.mpr ⟨_, _, layoutEvaluates_exprs_iff.mpr he,
            (ih hnext).mpr ⟨_, htail, rfl⟩, rfl⟩
        · simp only [interpose, List.append_assoc]

end Marsh.MCFG
