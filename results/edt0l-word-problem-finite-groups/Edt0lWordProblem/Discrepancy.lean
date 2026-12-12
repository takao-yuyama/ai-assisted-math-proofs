import Edt0lWordProblem.MaskIntervals
import Mathlib.GroupTheory.OrderOfElement

/-!
# Uniform imbalance bounds via finite suffix records
-/

namespace Edt0lWordProblem

def imbalance (w : List Bool) : ℤ := 2 * (w.count true : ℤ) - w.length

@[simp] theorem imbalance_append (u v : List Bool) :
    imbalance (u ++ v) = imbalance u + imbalance v := by
  simp only [imbalance, List.count_append, List.length_append]
  omega

theorem abs_imbalance_le (w : List Bool) : |imbalance w| ≤ (w.length : ℤ) := by
  rw [abs_le, imbalance]
  have := List.count_le_length (a := true) (l := w)
  omega

variable {G : Type*} [Group G]

/-- True labels g, and false labels its inverse. -/
def cyclicEval (g : G) : FreeMonoid Bool →* G :=
  FreeMonoid.lift (fun b => if b then g else g⁻¹)

theorem cyclicEval_eq (g : G) (w : List Bool) :
    cyclicEval g (FreeMonoid.ofList w) = g ^ imbalance w := by
  induction w with
  | nil => simp [imbalance]
  | cons b w ih =>
    rw [FreeMonoid.ofList_cons,map_mul,ih,show b::w = [b] ++ w from rfl,
      imbalance_append,zpow_add]
    cases b <;> simp [cyclicEval, imbalance]

namespace Chunks

variable {L : Type*} {cs : List L} {a : L} {y : L → List Bool} {p : ℕ}

private theorem fixed_left (hp : p < (y a).length) :
    Fixed (a :: cs) y p ↔ (y a).length ≤ 1 := by
  let r : At (a::cs) y p := ⟨[],a,cs,rfl,by simp,by simpa⟩
  refine ⟨fun h => h r,fun h q => ?_⟩
  rw [q.same r]
  exact h

private theorem fixed_right (hp : p < (cs.flatMap y).length) :
    Fixed (a :: cs) y ((y a).length + p) ↔ Fixed cs y p := by
  let shift := fun r : At cs y p => (⟨a::r.pre,r.a,r.post,congrArg (List.cons a) r.eq,
    by simp only [List.flatMap_cons, List.length_append]; have := r.lo; omega,
    by simp only [List.flatMap_cons, List.length_append]; have := r.hi; omega⟩ :
      At (a::cs) y ((y a).length + p))
  refine ⟨fun h r => h (shift r),fun h q => ?_⟩
  obtain ⟨r⟩ := nonempty_at_of_lt_length_flatMap hp
  rw [q.same (shift r)]
  exact h r

private def bit (w : List Bool) (i : ℕ) : ℤ := if w[i]? = some true then 1 else -1

private theorem total_bit (w : List Bool) : ∑ i ∈ Finset.range w.length, bit w i = imbalance w := by
  induction w with
  | nil => simp [imbalance]
  | cons b w ih =>
    rw [List.length_cons, Finset.sum_range_succ', show b::w = [b] ++ w from rfl, imbalance_append]
    change (∑ i ∈ Finset.range w.length, bit w i) + bit (b::w) 0 = _
    rw [ih]
    cases b <;> simp [bit, imbalance] <;> omega

private theorem sum_bit (w : List Bool) (S : Finset ℕ) :
    (∑ i ∈ S, bit w i) =
      2 * ((S.filter fun i => w[i]? = some true).card : ℤ) - S.card := by
  calc
    _ = ∑ i ∈ S, ((if w[i]? = some true then (2:ℤ) else 0) - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold bit
      split <;> decide
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
      simp [mul_comm]

open Classical in
private noncomputable def score (cs : List L) (y : L → List Bool) : ℤ :=
  ∑ i ∈ Finset.range (cs.flatMap y).length,
    if Fixed cs y i then bit (cs.flatMap y) i else 0

private theorem score_cons :
    score (a :: cs) y =
    (if (y a).length ≤ 1 then imbalance (y a) else 0) + score cs y := by
  classical
  unfold score
  rw [List.flatMap_cons, List.length_append, Finset.sum_range_add]
  congr 1
  · rw [← total_bit]
    by_cases h : (y a).length ≤ 1
    · rw [ite_eq_left h]
      apply Finset.sum_congr rfl
      intro p hp
      have l := Finset.mem_range.mp hp
      rw [ite_eq_left ((fixed_left l).mpr h)]
      simp [bit, List.getElem?_append, l]
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro p hp
      exact ite_eq_right (fun e => h ((fixed_left (Finset.mem_range.mp hp)).mp e))
  · apply Finset.sum_congr rfl
    intro p hp
    have l := Finset.mem_range.mp hp
    simp only [fixed_right l, bit, List.getElem?_append, Nat.not_lt.mpr (Nat.le_add_right _ _),
      ite_false, Nat.add_sub_cancel_left]

private theorem error_bound {z : L → List Bool} {B : ℕ}
    (short : ∀ a ∈ cs, (y a).length ≤ 1 → y a = z a)
    (small : ∀ a, (z a).length ≤ B) :
    |score cs y - imbalance (cs.flatMap z)| ≤
      ((cs.filter fun a => 1 < (y a).length).length : ℤ) * B := by
  induction cs with
  | nil => simp [score, imbalance]
  | cons a cs ih =>
    have sub := ih (fun b hb => short _ (by simp [hb]))
    rw [score_cons,List.flatMap_cons,imbalance_append]
    by_cases h : (y a).length ≤ 1
    · simp only [ite_eq_left h, List.filter_cons, decide_eq_true_eq, Nat.not_lt.mpr h, ite_false]
      rw [short a (by simp) h, add_sub_add_left_eq_sub]
      exact sub
    · have b : |imbalance (z a)| ≤ (B:ℤ) :=
        (abs_imbalance_le _).trans (by exact_mod_cast small a)
      simp only [ite_eq_right h, zero_add, List.filter_cons, decide_eq_true_eq,
        Nat.lt_of_not_le h, ite_true, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      rw [abs_le] at b sub ⊢
      omega

variable {w : List Bool} {D : ℕ} (s : Chunks w L D) [Fintype L]

theorem balance (t B : ℕ) (z : L → List Bool)
    (short : ∀ a ∈ s.chunks t, (s.yield t a).length ≤ 1 → s.yield t a = z a)
    (small : ∀ a, (z a).length ≤ B) (zero : imbalance ((s.chunks t).flatMap z) = 0) :
    |2 * (((s.sweep.positions (t+1)).filter fun i => w[i]? = some true).card : ℤ) -
      (s.sweep.positions (t+1)).card| ≤ ((Fintype.card L * B : ℕ) : ℤ) := by
  rw [← sum_bit]
  have same : (∑ i ∈ s.sweep.positions (t+1), bit w i) = score (s.chunks t) (s.yield t) := by
    unfold Sweep.positions score
    rw [Finset.sum_filter, s.output]
    rfl
  rw [same]
  have h := error_bound short small
  rw [zero,sub_zero] at h
  refine h.trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.unique t).length_le_card) (by simp)

theorem step_card (t : ℕ) :
    (s.sweep.positions (t+1)).card ≤ (s.sweep.positions t).card + (Fintype.card L * D + 1) := by
  classical
  cases t with
  | zero =>
    by_cases h : (s.sweep.positions 1).Nonempty
    · obtain ⟨p,hp⟩ := h
      obtain ⟨l,vis⟩ := s.sweep.mem_positions.mp hp
      have := s.length_le_one_of_isVisible_zero p l vis
      have hcard := Finset.card_filter_le (s := Finset.range w.length) (s.sweep.Seen 1)
      rw [Finset.card_range] at hcard
      exact hcard.trans (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp
  | succ t =>
    obtain ⟨A,hA,h⟩ := s.exists_finset_cover_isVisible_succ t
    have sub : s.sweep.positions (t+1+1) ⊆ s.sweep.positions (t+1) ∪ A := by
      intro p hp
      have m := s.sweep.mem_positions.mp hp
      by_cases old : s.IsVisible t p
      · exact Finset.mem_union_left _ (s.sweep.mem_positions.mpr ⟨m.1,old⟩)
      · exact Finset.mem_union_right _ (h p old m.2)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by omega))

end Chunks
end Edt0lWordProblem
