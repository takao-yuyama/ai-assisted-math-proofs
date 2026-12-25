import Mcflwn.Branch
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Sigma

/-! Uniform estimates for a single rule application in a selected derivation. -/
namespace Mcflwn

open WellNestedMCFG

variable {N : Type} {G : Grammar Letter N}

theorem exists_uniform_bound {X : Type} [Fintype X] {P : X → ℕ → Prop} (h : ∀ x, ∃ C, P x C) :
    ∃ C, ∀ x, ∃ k ≤ C, P x k := by
  choose f hf using h
  exact ⟨Finset.univ.sup f, fun x => ⟨f x, Finset.le_sup (Finset.mem_univ x), hf x⟩⟩

theorem exists_covers_of_large (hn : G.WellNested) (hG : G.language = copyLanguage)
    {r : Rule Letter N} (hr : r ∈ G.rules) {p : Pattern ℕ} (hp : Successful G r.head p)
    {args : Args} (ha : List.Forall₂ G.Derives r.body args)
    {i j : ℕ} (hi : i < r.body.length) (hj : j < r.body.length)
    (hij : i ≠ j) (hy : Large G r.body[i]) (hz : Large G r.body[j]) :
    ∃ C, Covers r.body[i] G C := by
  have h := names_expanded hr hp
  have hc : i ∈ colors i j (expanded p r) := by
    rw [mem_colors, h]
    refine ⟨?_, .inl rfl⟩
    have hh := (hn r hr).2.1 i hi
    have hm : 0 ∈ List.range (G.arity r.body[i]) := List.mem_range.mpr (G.arity_pos _)
    rw [← hh] at hm
    obtain ⟨v,hv,_⟩ := List.mem_map.mp hm
    obtain ⟨hv',he⟩ := List.mem_filter.mp hv
    exact ⟨v,hv',by simpa using he⟩
  have ho := (hn r hr).noAlternation
  rw [← h] at ho
  have hs : ∀ bs, List.Forall₂ G.Derives r.body bs → plug (expanded p r) (value bs) ∈ G.language :=
    fun _ hb => plug_expanded_mem_language hr hp hb
  rcases nested_or_nested_of_noAlternation hij ho hc with h' | h'
  · obtain ⟨C, h₁, _⟩ := exists_covers_of_nested hn hr h hG ha hs hi hj hy hz h'
    exact ⟨C, h₁⟩
  · obtain ⟨C, _, h₂⟩ := exists_covers_of_nested hn hr h hG ha hs hj hi hz hy h'
    exact ⟨C, h₂⟩

def weight (ws : Words) := leaves ws.flatten

theorem weight_le_mass (ws : Words) : weight ws ≤ mass ws := List.count_le_length

theorem weight_le_length_mul_of_forall_leaves_le {ws : Words} {C : ℕ} (h : ∀ w ∈ ws, leaves w ≤ C) :
    weight ws ≤ ws.length * C := by
  induction ws with
  | nil => simp [weight, leaves]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [weight, List.flatten_cons, leaves_append, List.length_cons, Nat.succ_mul] at *
    omega

theorem exists_bound_of_wellNested [Fintype N] (hn : G.WellNested) (hG : G.language = copyLanguage) :
    ∃ C, ∀ (r : Rule Letter N), r ∈ G.rules → ∀ p, Successful G r.head p →
      ∀ args, List.Forall₂ G.Derives r.body args → ∀ n, plug (expanded p r) (value args) = double (perfectWord n) →
      ∀ (i : ℕ) (hi : i < r.body.length), C < weight (args.getD i []) →
        Large G r.body[i] ∧ ∀ (j : ℕ) (hj : j < r.body.length), Large G r.body[j] → i = j := by
  classical
  let R := G.rules_finite.fintype
  let I := Σ r : G.rules, Fin r.val.body.length
  have h (a : I) : ∃ C, ∀ p, Successful G a.1.val.head p →
      ∀ args, List.Forall₂ G.Derives a.1.val.body args → ∀ n,
        plug (expanded p a.1.val) (value args) = double (perfectWord n) →
      C < weight (args.getD a.2.val []) →
        Large G a.1.val.body[a.2.val] ∧ ∀ (j : ℕ) (hj : j < a.1.val.body.length),
          Large G a.1.val.body[j] → a.2.val = j := by
    obtain ⟨⟨r,hr⟩,i,hi⟩ := a
    dsimp
    by_cases hy : Large G r.body[i]
    · by_cases ex : ∃ j, ∃ hj : j < r.body.length, i ≠ j ∧ Large G r.body[j] ∧
        ∃ p, Successful G r.head p ∧ ∃ args, List.Forall₂ G.Derives r.body args
      · obtain ⟨j,hj,hij,hz,p,hp,args,ha⟩ := ex
        obtain ⟨C,hC⟩ := exists_covers_of_large hn hG hr hp ha hi hj hij hy hz
        refine ⟨G.arity r.body[i] * C, ?_⟩
        intro q hq bs hb n he hlt
        have hi' : i < bs.length := hb.length_eq ▸ hi
        rw [getD_eq_getElem hi'] at hlt
        have hd : G.Derives r.body[i] bs[i] := hb.get hi hi'
        have hf := successful_child hn hr hq hb hi
        have hplug : plug (child (expanded q r) bs i) (getWord bs[i]) = double (perfectWord n) := by
          rw [plug_child_getWord _ _ hi', he]
        have hbound := weight_le_length_mul_of_forall_leaves_le (ws := bs[i]) (C := C) (fun w hw =>
          hC _ hd w hw n w (List.infix_refl _) (hplug ▸ Successful.infix_plug hf hd hw))
        rw [hd.arity] at hbound
        exact (not_lt_of_ge hbound hlt).elim
      · refine ⟨0, fun p hp args ha _ _ _ => ⟨hy, ?_⟩⟩
        intro j hj hz
        by_contra hne
        exact ex ⟨j,hj,hne,hz,p,hp,args,ha⟩
    · unfold Large at hy
      push Not at hy
      obtain ⟨C,hC⟩ := hy
      refine ⟨C, ?_⟩
      intro p hp args ha n he hlt
      have hi' : i < args.length := ha.length_eq ▸ hi
      rw [getD_eq_getElem hi'] at hlt
      exact (not_lt_of_ge ((weight_le_mass _).trans (hC _ (ha.get hi hi'))) hlt).elim
  obtain ⟨C,hC⟩ := exists_uniform_bound h
  exact ⟨C, fun r hr p hp args ha n he i hi hlt => by
    obtain ⟨k,hk,h'⟩ := hC ⟨⟨r,hr⟩,i,hi⟩
    exact h' p hp args ha n he (hk.trans_lt hlt)⟩

theorem weight_eq_sum_map_leaves (ws : Words) : weight ws = (ws.map leaves).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [weight, ← ih]

theorem weight_evalTerms (ts : List (Term Letter)) (args : Args) :
    weight (evalTerms args ts) =
      leaves (terminals ts) + ((vars ts).map (fun v => leaves (value args v))).sum := by
  have h (s : Term Letter) :
      leaves (s.flatMap (evalSymbol args)) =
        leaves (terminals [s]) + ((vars [s]).map (fun v => leaves (value args v))).sum := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      cases x with
      | inl l => simp [evalSymbol, terminals, vars, leaves, List.count_cons] at ih ⊢; omega
      | inr v =>
        cases v
        simp [evalSymbol, terminals, vars, value, getWord] at ih ⊢
        omega
  induction ts with
  | nil => rfl
  | cons s ts ih =>
    have hs := h s
    simp only [evalTerms, List.map_cons, weight, List.flatten_cons, leaves_append,
      terminals, vars, List.filterMap_append, List.map_append, List.sum_append,
      List.flatten_nil, List.append_nil] at ih hs ⊢
    omega

theorem sum_map_leaves_bodyVariables {body : List N} {args : Args} (ha : List.Forall₂ G.Derives body args) :
    ((bodyVariables G.arity body).map (fun v => leaves (value args v))).sum =
      (args.map weight).sum := by
  rw [bodyVariables, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  have h : body.zipIdx.map (fun p => (List.range (G.arity p.1)).map
      (fun j => leaves (value args (p.2,j))) |>.sum) = args.map weight := by
    apply List.ext_getElem (by simpa using ha.length_eq)
    intro i hi hj
    have hi' : i < body.length := by simpa using hi
    have hj' : i < args.length := by simpa using hj
    have hd : G.Derives body[i] args[i] := ha.get hi' hj'
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    rw [← hd.arity, weight_eq_sum_map_leaves]
    congr 1
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp [value, getWord, hj', show j < args[i].length by simpa using h₂]
  simpa [Function.comp_def, List.map_map] using congrArg List.sum h

theorem weight_evalTerms_of_wellNested (hn : G.WellNested) {r : Rule Letter N} (hr : r ∈ G.rules)
    {args : Args} (ha : List.Forall₂ G.Derives r.body args) :
    weight (evalTerms args r.terms) = leaves (terminals r.terms) + (args.map weight).sum := by
  rw [weight_evalTerms, ← sum_map_leaves_bodyVariables ha, ((hn r hr).1.map _).sum_eq]

end Mcflwn
