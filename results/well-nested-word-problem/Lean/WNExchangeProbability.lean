import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite-support probability estimates for the commuting grid. -/

namespace WellNestedWordProblem.Exchange.Probability

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def mean (w f : I → ℝ) : ℝ := ∑ i, w i * f i

noncomputable def iid (w : I → ℝ) {n : ℕ} (xs : Fin n → I) : ℝ := ∏ i, w (xs i)

theorem mean_pow (w f : I → ℝ) (n : ℕ) :
    mean w f ^ n = mean (iid w) (fun xs : Fin n → I => ∏ i, f (xs i)) := by
  classical
  simp only [mean, iid, Fintype.sum_pow, Finset.prod_mul_distrib]

theorem iid_total {w : I → ℝ} (hw : ∑ i, w i = 1) (n : Nat) :
    ∑ xs : Fin n → I, iid w xs = 1 := by
  simp only [iid, ← Fintype.sum_pow, hw, one_pow]

theorem pow_mean_le {w f : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    mean w f ^ n ≤ mean w (fun i => f i ^ n) := by
  simpa only [mean, smul_eq_mul] using
    (convexOn_pow (𝕜 := ℝ) n).map_sum_le
      (fun i (_ : i ∈ Finset.univ) => hw i) hs (fun i (_ : i ∈ Finset.univ) => hf i)

theorem mean_swap (w : I → ℝ) (v : J → ℝ) (R : I → J → ℝ) :
    mean w (fun i => mean v (R i)) = mean v (fun j => mean w (fun i => R i j)) := by
  unfold mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

noncomputable def independent (A : Type*) [Fintype A] (w : I → ℝ) (z : A → I) : ℝ :=
  ∏ i, w (z i)

theorem mean_pow_index (A : Type*) [Fintype A] [DecidableEq A] (w f : I → ℝ) :
    mean w f ^ Fintype.card A = mean (independent A w) (fun z : A → I => ∏ i, f (z i)) := by
  classical
  calc
    _ = ∏ _ : A, ∑ i, w i * f i := by simp [mean]
    _ = _ := by rw [Fintype.prod_sum]; simp [mean,independent,Finset.prod_mul_distrib]

theorem independent_total (A : Type*) [Fintype A] [DecidableEq A] {w : I → ℝ} (total : ∑ i, w i = 1) :
    ∑ z : A → I, independent A w z = 1 := by
  classical
  simp only [independent,←Fintype.prod_sum,total,Finset.prod_const_one]

/-- The probability that every one of the bipartite tests succeeds is at least
the single-test probability raised to the number of edges. Nonnegative kernels
also allow non-binary scores. -/
theorem bipartite_index (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (w : I → ℝ) (v : J → ℝ) (R : I → J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) (sw : ∑ i, w i = 1)
    (hn : ∀ i j, 0 ≤ R i j) (sv : ∑ j, v j = 1) :
    mean w (fun i => mean v (R i)) ^ (Fintype.card A * Fintype.card B) ≤
      mean (independent A w) (fun xs : A → I => mean (independent B v) (fun ys : B → J =>
        ∏ j, ∏ i, R (xs i) (ys j))) := by
  classical
  let tests (xs : A → I) (j : J) := ∏ i, R (xs i) j
  have first : mean w (fun i => mean v (R i)) ^ Fintype.card A ≤
      mean (independent A w) (fun xs : A → I => mean v (tests xs)) := by
    rw [mean_swap w v R, mean_swap (independent A w) v tests]
    have pos (j : J) : 0 ≤ mean w (fun i => R i j) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hn i j))
    have h := pow_mean_le hv sv pos (Fintype.card A)
    simpa only [tests, mean_pow_index A w] using h
  rw [pow_mul]
  calc
    _ ≤ (mean (independent A w) (fun xs : A → I => mean v (tests xs))) ^ Fintype.card B :=
      pow_le_pow_left₀ (by
        exact pow_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i)
          (Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (hn i j))))) _) first _
    _ ≤ mean (independent A w) (fun xs : A → I => mean v (tests xs) ^ Fintype.card B) :=
      pow_mean_le (fun xs => Finset.prod_nonneg (fun i _ => hw (xs i))) (independent_total A sw)
        (fun xs => Finset.sum_nonneg (fun j _ => mul_nonneg (hv j)
          (Finset.prod_nonneg (fun i _ => hn (xs i) j)))) _
    _ = _ := by simp only [mean_pow_index B v, tests]

/-- The probability that every one of the bipartite tests succeeds is at least
the single-test probability raised to the number of edges. Nonnegative kernels
also allow non-binary scores. -/
theorem bipartite (w : I → ℝ) (v : J → ℝ) (R : I → J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) (sw : ∑ i, w i = 1)
    (hn : ∀ i j, 0 ≤ R i j) (sv : ∑ j, v j = 1) (a b : ℕ) :
    mean w (fun i => mean v (R i)) ^ (a * b) ≤
      mean (iid w) (fun xs : Fin a → I => mean (iid v) (fun ys : Fin b → J =>
        ∏ j, ∏ i, R (xs i) (ys j))) := by
  have h := bipartite_index (Fin a) (Fin b) w v R hw hv sw hn sv
  simp only [Fintype.card_fin] at h
  exact h

omit [Fintype J] in
/-- If freezing every coordinate except one leaves at most one successful
value, the successful event has mass at most the maximum atom of that
coordinate. The first distribution represents all the frozen coordinates. -/
theorem single_fiber (w : I → ℝ) (v : J → ℝ) (E : I → Finset J) (δ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1) (hδ : 0 ≤ δ)
    (hv : ∀ j, v j ≤ δ)
    (unique : ∀ i, ∀ j ∈ E i, ∀ j' ∈ E i, j = j') :
    (∑ i, w i * ∑ j ∈ E i, v j) ≤ δ := by
  classical
  calc
    _ ≤ ∑ i, w i * δ := by
      refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i))
      by_cases h : (E i).Nonempty
      · obtain ⟨j,hj⟩ := h
        have he : E i = {j} := by
          ext t
          simpa using ⟨fun ht => unique i t ht j hj, fun ht => ht ▸ hj⟩
        simpa [he] using hv j
      · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hδ
    _ = _ := by rw [← Finset.sum_mul, sw, one_mul]

/-- The coordinate singled out by a record may be any place in a finite,
heterogeneous independent sample. Forgetting that coordinate injects the
successful assignments into the assignments of the remaining coordinates. -/
theorem forget_coordinate {K : Type*} [Fintype K] [DecidableEq K]
    (J : K → Type*) [∀ i, Fintype (J i)] (i : K)
    (w : ∀ i, J i → ℝ) (E : Finset (∀ j, J j)) (δ : ℝ)
    (hn : ∀ j x, 0 ≤ w j x) (hs : ∀ j, ∑ x, w j x = 1)
    (bound : ∀ x, w i x ≤ δ) (pos : 0 ≤ δ)
    (one : ∀ x ∈ E, ∀ y ∈ E, (∀ j, j ≠ i → x j = y j) → x i = y i) :
    ∑ x ∈ E, ∏ j, w j (x j) ≤ δ := by
  classical
  let skip (x : ∀ j, J j) (j : {j // j ≠ i}) := x j.val
  let wt (z : ∀ j : {j // j ≠ i}, J j.val) := ∏ j, w j.val (z j)
  have nonneg (z) : 0 ≤ wt z := Finset.prod_nonneg (fun j _ => hn _ _)
  have inject : Set.InjOn skip (↑E : Set (∀ j, J j)) := by
    intro x hx y hy h
    have others (j : K) (hj : j ≠ i) : x j = y j := congrFun h ⟨j,hj⟩
    funext j
    by_cases e : j = i
    · subst j; exact one x hx y hy others
    · exact others j e
  have split (x : ∀ j, J j) : (∏ j, w j (x j)) = w i (x i) * wt (skip x) := by
    rw [←Fintype.prod_subtype_mul_prod_subtype (fun j => j = i)]
    apply congrArg (fun t : ℝ => t * wt (skip x))
    let j : {j : K // j = i} := ⟨i,rfl⟩
    apply Finset.prod_eq_single_of_mem j
    · exact @Finset.mem_univ _ (Subtype.fintype (fun j : K => j = i)) j
    · intro b _ h; exact False.elim (h (Subsingleton.elim _ _))
  have total : ∑ z, wt z = 1 := by
    unfold wt
    rw [←Fintype.prod_sum]
    simp [hs]
  calc
    _ ≤ ∑ x ∈ E, δ * wt (skip x) := Finset.sum_le_sum (fun x _ => by
      rw [split]; exact mul_le_mul_of_nonneg_right (bound _) (nonneg _))
    _ = ∑ z ∈ E.image skip, δ * wt z := (Finset.sum_image (f := fun z => δ * wt z) inject).symm
    _ ≤ ∑ z, δ * wt z := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun z _ _ => mul_nonneg pos (nonneg _))
    _ = _ := by rw [←Finset.mul_sum,total,mul_one]

#print axioms forget_coordinate
#print axioms bipartite
#print axioms single_fiber

end WellNestedWordProblem.Exchange.Probability
