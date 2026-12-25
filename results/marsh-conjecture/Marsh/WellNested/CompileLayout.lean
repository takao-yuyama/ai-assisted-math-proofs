import Marsh.WellNested.Blocks

/-! Translate a noncrossing layout into nested macro calls by eliminating
one complete child block at a time. -/

namespace Marsh.MCFG

open WellNestedMCFG

variable {α N : Type*}

@[simp] theorem layoutVars_cons_expr (e : Expr α N) (xs : Layout α N) :
    layoutVars (.inl e :: xs) = layoutVars xs := rfl

@[simp] theorem colors_cons_expr (e : Expr α N) (xs : Layout α N) :
    colors (.inl e :: xs) = colors xs := rfl

/-- The yield of a layout when one tuple is chosen for each child that occurs. -/
def LayoutSemantics (body : ℕ → N) (rank : ℕ → ℕ) (param : Parameters α)
    (tuple : Tuples α N) (xs : Layout α N) (w : Word α) : Prop :=
  ∃ arg : ℕ → Tuple α, (∀ i ∈ colors xs, tuple (body i) (arg i) ∧ (arg i).length = rank i) ∧
    LayoutEvaluates param tuple arg xs w

private theorem LayoutSemantics.collapse {body : ℕ → N} {rank : ℕ → ℕ} {param : Parameters α}
    {tuple : Tuples α N} {before after : Layout α N} {i : ℕ} {gs : List (List (Expr α N))}
    {w : Word α} (hcount : gs.length + 1 = rank i) (hbefore : i ∉ colors before)
    (hafter : i ∉ colors after) :
    LayoutSemantics body rank param tuple (before ++ blockLayout i 0 gs ++ after) w ↔
      LayoutSemantics body rank param tuple
        (before ++ .inl (.call (body i) (gs.map Expr.join)) :: after) w := by
  constructor
  · rintro ⟨arg, types, yields⟩
    have hchild := types i (by simp [colors_append, colors_blockLayout])
    obtain ⟨u, v, hab, ha, rfl⟩ := layoutEvaluates_append_iff.mp yields
    obtain ⟨x, y, hb, hx, rfl⟩ := layoutEvaluates_append_iff.mp hab
    have size : ((arg i).drop 0).length = gs.length + 1 := by simpa [hcount] using hchild.2
    obtain ⟨ws, he, rfl⟩ := (layoutEvaluates_blockLayout_iff size).mp hx
    refine ⟨arg, fun j hj => types j ?_,
      layoutEvaluates_append_iff.mpr ⟨x, interpose (arg i) ws ++ v, hb, ?_, ?_⟩⟩
    · simp only [colors_append, List.mem_append] at hj ⊢
      have hj' : j ∈ colors before ∨ j ∈ colors after := by simpa only [colors_cons_expr] using hj
      exact hj'.elim (fun h => Or.inl (Or.inl h)) Or.inr
    · apply layoutEvaluates_cons_iff.mpr
      refine ⟨_, v, ?_, ha, rfl⟩
      exact .call hchild.1 he (by simpa [hcount] using hchild.2)
    · simp [List.append_assoc]
  · rintro ⟨arg, types, yields⟩
    obtain ⟨u, v, hb, ht, rfl⟩ := layoutEvaluates_append_iff.mp yields
    obtain ⟨x, y, hcall, ha, rfl⟩ := layoutEvaluates_cons_iff.mp ht
    change Evaluates param tuple (.call (body i) (gs.map Expr.join)) x at hcall
    cases hcall with
    | @call _ _ ws pieces child evaluated length =>
      classical
      let updated (j : ℕ) := if j = i then pieces else arg j
      have typeChild : tuple (body i) (updated i) ∧ (updated i).length = rank i := by
        simpa [updated, ← hcount] using And.intro child length
      have beforeOk : LayoutEvaluates param tuple updated before u := hb.congr fun j hj => by
        have hji : j ≠ i := fun h => hbefore (h ▸ hj)
        simp [updated, hji]
      have afterOk : LayoutEvaluates param tuple updated after y := ha.congr fun j hj => by
        have hji : j ≠ i := fun h => hafter (h ▸ hj)
        simp [updated, hji]
      have size : ((updated i).drop 0).length = gs.length + 1 := by simpa [updated] using length
      have blockOk : LayoutEvaluates param tuple updated (blockLayout i 0 gs) (interpose pieces ws) :=
        (layoutEvaluates_blockLayout_iff size).mpr ⟨ws, evaluated, by simp [updated]⟩
      refine ⟨updated, ?_, layoutEvaluates_append_iff.mpr ⟨u ++ interpose pieces ws, y,
        layoutEvaluates_append_iff.mpr ⟨u, _, beforeOk, blockOk, rfl⟩, afterOk,
        by simp [List.append_assoc]⟩⟩
      intro j hj
      simp only [colors_append] at hj
      by_cases hji : j = i
      · subst j
        exact typeChild
      · rcases List.mem_append.mp hj with ht | hy
        · rcases List.mem_append.mp ht with hu | hx
          · simpa [updated, hji] using types j (by simp [hu])
          · have := (List.mem_replicate.mp (colors_blockLayout i 0 gs ▸ hx)).2
            exact (hji this).elim
        · simpa [updated, hji] using types j (by simp [hy])

private theorem componentsInOrder_collapse {rank : ℕ → ℕ} {before after : Layout α N} {i : ℕ}
    {gs : List (List (Expr α N))} {e : Expr α N}
    (h : ComponentsInOrder rank (before ++ blockLayout i 0 gs ++ after))
    (hb : i ∉ colors before) (ha : i ∉ colors after) :
    ComponentsInOrder rank (before ++ .inl e :: after) := by
  intro j hj
  have mem : j ∈ colors before ∨ j ∈ colors after := by simp only [colors_append, colors_cons_expr, List.mem_append] at hj; exact hj
  have neq : j ≠ i := fun eq => mem.elim (fun m => hb (eq ▸ m)) (fun m => ha (eq ▸ m))
  have empty : (layoutVars (blockLayout i 0 gs)).filter (fun v => v.1 == j) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    have hv' := List.mem_map_of_mem (f := Prod.fst) hv
    change v.1 ∈ colors (blockLayout i 0 gs) at hv'
    have eq := (List.mem_replicate.mp (colors_blockLayout i 0 gs ▸ hv')).2
    simp [eq, Ne.symm neq]
  have orig := h j (by
    simp only [colors_append, List.mem_append]
    exact mem.elim (fun m => Or.inl (Or.inl m)) Or.inr)
  simp only [layoutVars_append, List.filter_append, empty, List.append_nil] at orig
  simpa only [layoutVars_append, layoutVars_cons_expr, List.filter_append] using orig

/-- Compile a well-nested layout. The compilation works for any interpretation
of child nonterminals as sets of tuples of the declared arities. -/
theorem compile_layout (body : ℕ → N) (rank : ℕ → ℕ) (xs : Layout α N)
    (hnc : NoAlternation (colors xs)) (horder : ComponentsInOrder rank xs) :
    ∃ e : Expr α N, ∀ param tuple w,
      Evaluates param tuple e w ↔ LayoutSemantics body rank param tuple xs w := by
  induction len : (layoutVars xs).length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    by_cases empty : colors xs = []
    · have hv : layoutVars xs = [] := List.map_eq_nil_iff.mp empty
      obtain ⟨es, rfl⟩ := exists_exprs_of_layoutVars_eq_nil hv
      refine ⟨Expr.join es, fun param tuple w => ⟨?_, ?_⟩⟩
      · intro he
        exact ⟨fun _ => [], by simp [colors], layoutEvaluates_exprs_iff.mpr he⟩
      · rintro ⟨arg, _, hy⟩
        exact layoutEvaluates_exprs_iff.mp hy
    · obtain ⟨i, before, after, gs, rfl, hcount, hb, ha⟩ := exists_child_block hnc horder empty
      let ys := before ++ .inl (.call (body i) (gs.map Expr.join)) :: after
      have sub : (colors ys).Sublist (colors (before ++ blockLayout i 0 gs ++ after)) := by
        simpa only [ys, colors_append, colors_cons_expr, colors_blockLayout, List.append_assoc] using
          (List.Sublist.refl (colors before)).append
            (List.sublist_append_right (List.replicate (gs.length + 1) i) (colors after))
      have ord : ComponentsInOrder rank ys := componentsInOrder_collapse horder hb ha
      have short : (layoutVars ys).length < n := by
        have hy : layoutVars ys = layoutVars before ++ layoutVars after := by
          simp only [ys, layoutVars_append, layoutVars_cons_expr]
        rw [hy, ← len]
        simp only [layoutVars_append, layoutVars_blockLayout, List.length_append, List.length_map,
          List.length_range']
        omega
      obtain ⟨e, he⟩ := ih _ short ys (hnc.sublist sub) ord rfl
      exact ⟨e, fun _ _ _ => (he _ _ _).trans (LayoutSemantics.collapse hcount hb ha).symm⟩

end Marsh.MCFG
