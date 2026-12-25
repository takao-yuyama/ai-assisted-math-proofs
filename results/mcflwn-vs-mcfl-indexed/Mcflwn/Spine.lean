import Mcflwn.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A pair of automaton states per component suffices. In a successful context
the label determines the weight, since the automaton selects just one word.
We count distinct weights on the path of large children. -/
namespace Mcflwn

open WellNestedMCFG

variable {N Q : Type} {G : Grammar Letter N}

def evalFrom (δ : Q → Letter → Q) (q : Q) (w : Word) := w.foldl δ q

def trace (δ : Q → Letter → Q) (f : ℕ → Word) : Pattern ℕ → Q → List (Q × Q)
  | [], _ => []
  | .inl l :: p, q => trace δ f p (δ q l)
  | .inr j :: p, q => (q, evalFrom δ q (f j)) :: trace δ f p (evalFrom δ q (f j))

theorem length_trace (δ : Q → Letter → Q) (f : ℕ → Word) (p : Pattern ℕ) (q : Q) :
    (trace δ f p q).length = (names p).length := by
  induction p generalizing q with
  | nil => rfl
  | cons s p ih => cases s <;> simp [trace, names, ih] at *

theorem evalFrom_plug_eq_of_trace (δ : Q → Letter → Q) (f g : ℕ → Word) (p : Pattern ℕ) (q : Q)
    (h : ∀ i, ∀ hi : i < (names p).length, let z := (trace δ f p q)[i]'(by rw [length_trace]; exact hi)
      evalFrom δ z.1 (g (names p)[i]) = z.2) :
    evalFrom δ q (plug p g) = evalFrom δ q (plug p f) := by
  induction p generalizing q with
  | nil => rfl
  | cons s p ih =>
    cases s with
    | inl l => exact ih (δ q l) h
    | inr j =>
      have he : evalFrom δ q (g j) = evalFrom δ q (f j) := h 0 (by simp [names])
      simp only [plug, List.flatMap_cons, evalFrom, List.foldl_append]
      rw [show List.foldl δ q (g j) = List.foldl δ q (f j) from he]
      exact ih (evalFrom δ q (f j)) (fun i hi => h (i+1) (by simpa [names] using hi))

abbrev Label (G : Grammar Letter N) (Q : Type) := Σ A : N, Fin (G.arity A) → Q × Q

def Follows (δ : Q → Letter → Q) (s : Label G Q) (ws : Words) :=
  G.Derives s.1 ws ∧ ∀ j, evalFrom δ (s.2 j).1 (getWord ws j.val) = (s.2 j).2

theorem exists_label_of_successful (δ : Q → Letter → Q) (q : Q) {A : N} {p : Pattern ℕ}
    (hp : Successful G A p) {ws : Words} (hw : G.Derives A ws) :
    ∃ s : Label G Q, Follows δ s ws ∧ ∀ vs, Follows δ s vs →
      G.Derives A vs ∧ evalFrom δ q (plug p (getWord vs)) = evalFrom δ q (plug p (getWord ws)) := by
  let tr := trace δ (getWord ws) p q
  have ht : tr.length = G.arity A := by simp [tr, length_trace, hp.1]
  let f : Fin (G.arity A) → Q × Q := fun j => tr[j.val]'(by rw [ht]; exact j.isLt)
  refine ⟨⟨A,f⟩, ⟨hw, ?_⟩, fun vs hv => ⟨hv.1, ?_⟩⟩
  · intro j
    have h : ∀ (p : Pattern ℕ) (q : Q) (i : ℕ) (hi : i < (names p).length),
        let z := (trace δ (getWord ws) p q)[i]'(by rw [length_trace]; exact hi)
        evalFrom δ z.1 (getWord ws (names p)[i]) = z.2 := by
      intro p q i hi
      induction p generalizing q i with
      | nil => simp [names] at hi
      | cons s p ih =>
        cases s with
        | inl l => exact ih (δ q l) i hi
        | inr k =>
          cases i with
          | zero => rfl
          | succ i => exact ih (evalFrom δ q (getWord ws k)) i (by simp [names] at hi; exact hi)
    have hi : j.val < (names p).length := by simp [hp.1]
    have he : (names p)[j.val] = j.val := by rw [List.getElem_of_eq hp.1]; simp
    have hh := h p q j.val hi
    rw [he] at hh
    exact hh
  · apply evalFrom_plug_eq_of_trace
    intro i hi
    have hj : i < G.arity A := by simp [hp.1] at hi; exact hi
    have he : (names p)[i] = i := by rw [List.getElem_of_eq hp.1]; simp
    rw [he]
    exact hv.2 ⟨i,hj⟩

theorem exists_finset_weight [Fintype N] [Fintype Q] (δ : Q → Letter → Q) (q : Q)
    {w : Word} (unique : ∀ x ∈ G.language, evalFrom δ q x = evalFrom δ q w → x = w) :
    ∃ S : Finset ℕ, S.card ≤ Fintype.card (Label G Q) ∧
      ∀ A p, Successful G A p → ∀ ws, G.Derives A ws → plug p (getWord ws) = w → weight ws ∈ S := by
  classical
  let f (s : Label G Q) := if h : ∃ ws, Follows δ s ws then weight h.choose else 0
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans (by simp), ?_⟩
  intro A p hp ws hw he
  obtain ⟨s,hs,h⟩ := exists_label_of_successful δ q hp hw
  refine Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩
  have hh : ∃ vs, Follows δ s vs := ⟨ws,hs⟩
  rw [show f s = weight hh.choose from dite_eq_left hh]
  have h' := h _ hh.choose_spec
  have hv := unique _ (hp.2 _ h'.1) (h'.2.trans (congrArg (evalFrom δ q) he))
  have len (xs : Words) (hd : G.Derives A xs) :
      (plug p (getWord xs)).count Letter.e = (p.filterMap (fun s => match s with
        | .inl l => some l | .inr _ => none)).count Letter.e + weight xs := by
    have aux (perfectWord : Pattern ℕ) :
        leaves (plug perfectWord (getWord xs)) = leaves (perfectWord.filterMap (fun s => match s with
          | .inl l => some l | .inr _ => none)) + ((names perfectWord).map (fun j => leaves (getWord xs j))).sum := by
      induction perfectWord with
      | nil => rfl
      | cons s perfectWord ih =>
        cases s <;> simp [plug, names, leaves, List.count_cons] at ih ⊢ <;> omega
    change leaves (plug p (getWord xs)) = _
    rw [aux, hp.1, ← hd.arity,
      weight_eq_sum_map_leaves]
    have hmap := List.map_map (f := getWord xs) (g := leaves) (l := List.range xs.length)
    rw [show (List.range xs.length).map (getWord xs) = xs from map_getD_range xs []] at hmap
    rw [hmap]
    rfl
  have h₁ := len _ h'.1
  have h₂ := len _ hw
  rw [hv] at h₁
  rw [he] at h₂
  omega

theorem sum_le_or_exists_le_of_unique (xs : List ℕ) (C : ℕ)
    (h : ∀ i j, ∀ hi : i < xs.length, ∀ hj : j < xs.length, C < xs[i] → C < xs[j] → i = j) :
    xs.sum ≤ xs.length * C ∨ ∃ i, ∃ hi : i < xs.length, xs.sum ≤ xs.length * C + xs[i] := by
  induction xs with
  | nil => exact .inl (by simp)
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    by_cases hx : C < x
    · have h' : ∀ i, ∀ hi : i < xs.length, xs[i] ≤ C := by
        intro i hi
        by_contra! hi'
        exact Nat.succ_ne_zero i (h (i+1) 0 (by simp [hi]) (by simp) hi' hx)
      have hsum : xs.sum ≤ xs.length * C := by
        clear ih h
        induction xs with
        | nil => simp
        | cons y ys ih =>
          have h₁ : y ≤ C := h' 0 (by simp)
          have h₂ := ih (fun i hi => h' (i+1) (by simp [hi]))
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          omega
      exact .inr ⟨0,by simp,by simp; omega⟩
    · rcases ih (fun i j hi hj hi' hj' => Nat.succ.inj
        (h (i+1) (j+1) (by simp [hi]) (by simp [hj]) hi' hj')) with h₁ | ⟨i,hi,h₁⟩
      · exact .inl (by omega)
      · exact .inr ⟨i+1,by simp [hi],by simp; omega⟩

def below (S : Finset ℕ) (x : ℕ) := S.filter (· ≤ x)

theorem le_card_below_mul_of_le {S : Finset ℕ} {x y C : ℕ} (hx : x ∈ S) (h : x ≤ C + y) (hxy : y ≤ x)
    (hy : y ≤ (below S y).card * C) : x ≤ (below S x).card * C := by
  by_cases hyx : y < x
  · have hsub : below S y ⊆ below S x := by
      intro z hz
      simp only [below, Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hyx.le⟩
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨x, by simp [below, hx], by simp [below, hyx]⟩)
    have hmul := Nat.mul_le_mul_right C hlt
    rw [Nat.succ_mul] at hmul
    omega
  · have he : x = y := by omega
    exact he ▸ hy
theorem exists_leaves_le_card_label_mul [Fintype N] (hn : G.WellNested) (hG : G.language = copyLanguage) :
    ∃ B, ∀ (Q : Type) [Fintype Q] (δ : Q → Letter → Q) (q : Q) (n : ℕ),
      (∀ x ∈ G.language, evalFrom δ q x = evalFrom δ q (double (perfectWord n)) → x = double (perfectWord n)) →
      leaves (double (perfectWord n)) ≤ Fintype.card (Label G Q) * B := by
  classical
  obtain ⟨C,hC⟩ := exists_bound_of_wellNested hn hG
  let cost (r : Rule Letter N) := leaves (terminals r.terms) + r.body.length * C
  let B := G.rules_finite.toFinset.sup cost
  refine ⟨B, ?_⟩
  intro Q _ δ q n unique
  obtain ⟨S,hs,mem⟩ := exists_finset_weight δ q unique
  let w := double (perfectWord n)
  let Bound (A : N) (ws : Words) := ∀ p, Successful G A p →
    plug p (getWord ws) = w → weight ws ≤ (below S (weight ws)).card * B
  have deriv {A : N} {ws : Words} (hw : G.Derives A ws) : Bound A ws := by
    apply Grammar.Derives.rec (motive_1 := fun A ws _ => Bound A ws)
      (motive_2 := fun body args _ => List.Forall₂ Bound body args) _ .nil
      (fun _ _ ih₁ ih₂ => .cons ih₁ ih₂) hw
    intro r hr args ha ih p hp he
    have current := mem _ _ hp _ (.step r hr args ha) he
    have hb : cost r ≤ B := Finset.le_sup (G.rules_finite.mem_toFinset.mpr hr)
    have he' : plug (expanded p r) (value args) = w := by rw [expanded, plug_sub_getD, he]
    have cond (i j : ℕ) (hi : i < (args.map weight).length) (hj : j < (args.map weight).length)
        (h₁ : C < (args.map weight)[i]) (h₂ : C < (args.map weight)[j]) : i = j := by
      have hi' : i < args.length := by simpa using hi
      have hj' : j < args.length := by simpa using hj
      have hi'' : i < r.body.length := ha.length_eq.symm ▸ hi'
      have hj'' : j < r.body.length := ha.length_eq.symm ▸ hj'
      have a₁ := hC r hr p hp args ha n he' i hi'' (by rw [getD_eq_getElem hi']; simpa using h₁)
      have a₂ := hC r hr p hp args ha n he' j hj'' (by rw [getD_eq_getElem hj']; simpa using h₂)
      exact a₁.2 j hj'' a₂.1
    have eq := weight_evalTerms_of_wellNested hn hr ha
    unfold cost at hb
    rcases sum_le_or_exists_le_of_unique _ C cond with h | ⟨i,hi,h⟩
    · simp only [List.length_map, ← ha.length_eq] at h
      have hpos : 0 < (below S (weight (evalTerms args r.terms))).card :=
        Finset.card_pos.mpr ⟨weight (evalTerms args r.terms), Finset.mem_filter.mpr ⟨current, le_rfl⟩⟩
      exact (show weight (evalTerms args r.terms) ≤ B by omega).trans
        (Nat.le_mul_of_pos_left _ hpos)
    · have hi' : i < args.length := by simpa using hi
      have hi'' : i < r.body.length := ha.length_eq.symm ▸ hi'
      have hchild := successful_child hn hr hp ha hi''
      have hplug : plug (child (expanded p r) args i) (getWord args[i]) = w := by
        rw [plug_child_getWord _ _ hi', he']
      have hbound : Bound r.body[i] args[i] := ih.get hi'' hi'
      have hs' : weight args[i] ≤ (args.map weight).sum := by
        have hmem : weight args[i] ∈ args.map weight := List.mem_map_of_mem (List.getElem_mem hi')
        obtain ⟨l,r,e⟩ := List.append_of_mem hmem
        rw [e, List.sum_append, List.sum_cons]
        omega
      simp only [List.getElem_map, List.length_map] at h
      have h' := h.trans (by rw [← ha.length_eq] : args.length * C + weight args[i] ≤ r.body.length * C + weight args[i])
      exact le_card_below_mul_of_le current (by omega) (by omega) (hbound _ hchild hplug)
  have hw : w ∈ G.language := by
    rw [hG]
    exact ⟨perfectWord n, .inl ⟨_, tree_perfect n, rfl⟩, rfl⟩
  have h := deriv (A := G.start) (ws := [w]) hw _ (successful_start G) (by simp [plug,getWord])
  have hcard := (Finset.card_filter_le S (· ≤ weight [w])).trans hs
  exact (show leaves w ≤ weight [w] by simp [weight]).trans
    (h.trans (Nat.mul_le_mul_right B hcard))

theorem card_label_le [Fintype N] [Fintype Q] [Nonempty Q] (G : Grammar Letter N)
    {m : ℕ} (hm : ∀ A, G.arity A ≤ m) :
    Fintype.card (Label G Q) ≤ Fintype.card N * (Fintype.card Q * Fintype.card Q)^m := by
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_sum (g := fun _ => (Fintype.card Q * Fintype.card Q)^m) ?_).trans ?_
  · intro A _
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    exact Nat.pow_le_pow_right (Nat.mul_pos Fintype.card_pos Fintype.card_pos) (hm A)
  · simp

end Mcflwn
