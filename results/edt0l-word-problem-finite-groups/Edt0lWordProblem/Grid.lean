import Edt0lWordProblem.IntervalMass
import Edt0lWordProblem.WordApproximation

/-!
# Real regions of finite grid masks
-/

namespace Edt0lWordProblem

open Set
open scoped BigOperators

/-- Replace each grid index by its real cell in the unit interval. -/
def grid (N : ℕ) (s : Finset ℕ) : Set ℝ :=
  ⋃ i ∈ s, Ioc ((i : ℝ) / N) (((i : ℝ) + 1) / N)

private theorem grid_union (N : ℕ) (s t : Finset ℕ) :
    grid N (s ∪ t) = grid N s ∪ grid N t := by
  ext x
  simp only [grid, mem_iUnion, Finset.mem_union, mem_union, exists_prop, or_and_right, exists_or]

private theorem grid_insert (N i : ℕ) (s : Finset ℕ) :
    grid N (insert i s) = grid N s ∪ Ioc ((i : ℝ) / N) (((i : ℝ) + 1) / N) := by
  ext x
  simp only [grid, mem_iUnion, Finset.mem_insert, mem_union, exists_prop, or_and_right, exists_or,
    exists_eq_left]
  exact or_comm

private theorem grid_Ico {N a b : ℕ} (hN : 0 < N) (hab : a ≤ b) :
    grid N (Finset.Ico a b) = Ioc ((a : ℝ) / N) ((b : ℝ) / N) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp [grid]
  | succ d ih =>
    rw [Nat.add_succ, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right _ _), grid_insert, ih,
      Ioc_union_Ioc_eq_Ioc]
    · push_cast
      rfl
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right a d) hNp.le
    · exact div_le_div_of_nonneg_right (by linarith) hNp.le

private theorem grid_cellsInIntervals {N : ℕ} (hN : 0 < N) {v : List (ℕ × ℕ)}
    (hb : ∀ e ∈ v, e.1 ≤ e.2) :
    grid N (cellsInIntervals v) = ⋃ e ∈ v, Ioc ((e.1 : ℝ) / N) ((e.2 : ℝ) / N) := by
  induction v with
  | nil => simp [grid, cellsInIntervals]
  | cons e v ih =>
    have he := hb e (List.mem_cons_self ..)
    have ht := ih (fun d hd => hb d (List.mem_cons_of_mem _ hd))
    rcases e with ⟨a, b⟩
    rw [cellsInIntervals, grid_union, grid_Ico hN he, ht]
    ext x
    simp only [mem_union, mem_iUnion, List.mem_cons, exists_prop, or_and_right, exists_or,
      exists_eq_left]

private theorem content_eq_sum_map_ofFn {r : ℕ} (F : ℝ → ℝ) (e : IntervalState.Endpoints r) :
    IntervalState.content F e = ((List.ofFn e).map (fun p => F p.2 - F p.1)).sum := by
  rw [IntervalState.content, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Represent a list of disjoint grid intervals as a bounded real interval state. -/
theorem grid_approx {F : ℝ → ℝ} (hF : Monotone F) (hL : LipschitzWith 1 F)
    {N r : ℕ} (hN : 0 < N) {v : List (ℕ × ℕ)} (hlen : v.length ≤ r)
    (hb : ∀ e ∈ v, e.1 ≤ e.2 ∧ e.2 ≤ N)
    (hp : v.Pairwise (fun e d : ℕ × ℕ => e.2 ≤ d.1)) :
    ∃ e ∈ IntervalState.admissible r,
      IntervalState.region e = grid N (cellsInIntervals v) ∧
      IntervalState.content id e = ((cellsInIntervals v).card : ℝ) / N ∧
      |IntervalState.content F e -
        (((cellsInIntervals v).filter (fun i => sampledColor F N i)).card : ℝ) / N| ≤
        2 * (r : ℝ) / N := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  let scale (e : ℕ × ℕ) : ℝ × ℝ := ((e.1 : ℝ) / N, (e.2 : ℝ) / N)
  let l := v.map scale ++ List.replicate (r - v.length) (1, 1)
  have hl : l.length = r := by simp [l, Nat.add_sub_of_le hlen]
  let e : IntervalState.Endpoints r := fun i => l[i.val]'(i.isLt.trans_eq hl.symm)
  have hel : List.ofFn e = l := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hi'
      simp only [List.getElem_ofFn]
      rfl
  have hbound (a : ℝ × ℝ) (ha : a ∈ v.map scale) :
      0 ≤ a.1 ∧ a.1 ≤ a.2 ∧ a.2 ≤ 1 := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h₁, h₂⟩ := hb d hd
    exact ⟨div_nonneg (by positivity) hNp.le,
      div_le_div_of_nonneg_right (by exact_mod_cast h₁) hNp.le,
      (div_le_iff₀ hNp).mpr (by simp; exact_mod_cast h₂)⟩
  have hlbound : ∀ a ∈ l, 0 ≤ a.1 ∧ a.1 ≤ a.2 ∧ a.2 ≤ 1 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hbound a ha
    · obtain rfl : a = (1, 1) := List.eq_of_mem_replicate ha
      norm_num
  have hlpairwise : l.Pairwise (fun a b : ℝ × ℝ => a.2 ≤ b.1) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (hp.imp (fun h =>
      div_le_div_of_nonneg_right (by exact_mod_cast h) hNp.le)), ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro a ha b hb'
      obtain rfl : b = (1, 1) := List.eq_of_mem_replicate hb'
      exact (hbound a ha).2.2
  have he : e ∈ IntervalState.admissible r := by
    refine ⟨fun i => hlbound (e i) (hel ▸ List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
    intro i j hij
    have hp := List.pairwise_iff_getElem.mp hlpairwise i.val j.val
      (i.isLt.trans_eq hl.symm) (j.isLt.trans_eq hl.symm) hij
    exact hp
  have hregion : IntervalState.region e = grid N (cellsInIntervals v) := by
    rw [grid_cellsInIntervals hN (fun a ha => (hb a ha).1)]
    ext x
    simp only [IntervalState.region, mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      have hm : e i ∈ l := hel ▸ List.mem_ofFn.mpr ⟨i, rfl⟩
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨a, ha, hscale⟩ := List.mem_map.mp hm
        rw [← hscale] at hi
        exact ⟨a, ha, hi⟩
      · have heq : e i = (1, 1) := List.eq_of_mem_replicate hm
        rw [heq] at hi
        exact False.elim ((not_le_of_gt hi.1) hi.2)
    · rintro ⟨a, ha, hx⟩
      have hm : scale a ∈ l := List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp (hel.symm ▸ hm)
      exact ⟨i, hi ▸ hx⟩
  have hcontent (G : ℝ → ℝ) :
      IntervalState.content G e =
        (v.map (fun a => G ((a.2 : ℝ) / N) - G ((a.1 : ℝ) / N))).sum := by
    rw [content_eq_sum_map_ofFn, hel]
    simp [l, scale, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  refine ⟨e, he, hregion, ?_, ?_⟩
  · rw [hcontent, cellsInIntervals_card_div hp (fun a ha => (hb a ha).1)]
    rfl
  · rw [hcontent, abs_sub_comm]
    apply (sampledColor_cellsInIntervals_error hF hL hN hp (fun a ha => (hb a ha).1)).trans
    have hcast : (v.length : ℝ) ≤ r := by exact_mod_cast hlen
    exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ r by positivity]) hNp.le

end Edt0lWordProblem
