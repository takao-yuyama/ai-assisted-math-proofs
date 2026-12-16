import WNExchangeProbability
import Mathlib.Data.Fintype.BigOperators

/-! Simultaneous success for all coordinate-wise choices of two independent
samples per coordinate, for any finite number of coordinates. -/
namespace WellNestedWordProblem.Exchange.Box
open WellNestedWordProblem.Exchange.Probability
variable {T H J : Type} [Fintype T] [Fintype H] [Fintype J]

structure Law (T : Type) [Fintype T] where
  atom : T → ℝ
  nonneg : ∀ t, 0 ≤ atom t
  total : ∑ t, atom t = 1

noncomputable def Law.prod (h : Law H) (j : Law J) : Law (H × J) where
  atom p := h.atom p.1 * j.atom p.2
  nonneg p := mul_nonneg (h.nonneg _) (j.nonneg _)
  total := by simp [Fintype.sum_prod_type,←Finset.mul_sum,h.total,j.total]

noncomputable def Law.avg (h : Law H) := mean h.atom

theorem avg_prod (h : Law H) (j : Law J) (f : H × J → ℝ) :
    (h.prod j).avg f = h.avg (fun z => j.avg (fun t => f (z,t))) := by
  simp [Law.avg,Law.prod,mean,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

theorem avg_mono (h : Law H) {f g : H → ℝ} (bound : ∀ z, f z ≤ g z) :
    h.avg f ≤ h.avg g :=
  Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (bound z) (h.nonneg z))

theorem avg_pos (h : Law H) {f : H → ℝ} (pos : ∀ z, 0 ≤ f z) : 0 ≤ h.avg f :=
  Finset.sum_nonneg (fun z _ => mul_nonneg (h.nonneg z) (pos z))

theorem square (h : Law H) (f : H → ℝ) (pos : ∀ z, 0 ≤ f z) :
    h.avg f ^ 2 ≤ h.avg (fun z => f z ^ 2) := pow_mean_le h.nonneg h.total pos 2

theorem independent_square (w : Law T) (f : T → ℝ) :
    w.avg f ^ 2 = (w.prod w).avg (fun p => f p.1 * f p.2) := by
  rw [avg_prod,pow_two]
  simp only [Law.avg,mean,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

noncomputable def sample : List (Law T) → (List T → ℝ) → ℝ
  | [], f => f []
  | w::ws, f => w.avg (fun z => sample ws (fun t => f (z::t)))

theorem sample_pos (ws : List (Law T)) (f : List T → ℝ) (p : ∀ x, 0 ≤ f x) :
    0 ≤ sample ws f := by
  induction ws generalizing f with
  | nil => exact p []
  | cons w ws ih => exact avg_pos w (fun z => ih _ (fun t => p (z::t)))

theorem sample_mono (ws : List (Law T)) (f g : List T → ℝ) (b : ∀ t, f t ≤ g t) :
    sample ws f ≤ sample ws g := by
  induction ws generalizing f g with
  | nil => exact b []
  | cons w ws ih => exact avg_mono w (fun z => ih _ _ (fun t => b (z::t)))

theorem sample_square (ws : List (Law T)) (f : List T → ℝ) (pos : ∀ x, 0 ≤ f x) :
    sample ws f ^ 2 ≤ sample ws (fun t => f t ^ 2) := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    refine (square w _ (fun z => sample_pos _ _ (fun t => pos (z::t)))).trans ?_
    exact avg_mono w (fun z => ih _ (fun t => pos (z::t)))

theorem move (h : Law H) (ws : List (Law T)) (f : H → List T → ℝ) :
    h.avg (fun z => sample ws (f z)) = sample ws (fun t => h.avg (fun z => f z t)) := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    change mean h.atom (fun z => mean w.atom _) = mean w.atom _
    rw [mean_swap]
    congr 1
    funext a
    exact ih (fun z t => f z (a::t))

/-- Each doubling takes an independent ordered pair at that coordinate. At
the leaf the integrand is the product over the whole Boolean cube of choices. -/
noncomputable def cube : (ws : List (Law T)) → {H : Type} → [Fintype H] →
    Law H → (H → List T → ℝ) → ℝ
  | [], _, _, h, f => h.avg (fun z => f z [])
  | w::ws, _, _, h, f => cube ws (h.prod (w.prod w))
      (fun p t => f p.1 (p.2.1::t) * f p.1 (p.2.2::t))

theorem all_choices (ws : List (Law T)) (h : Law H) (f : H → List T → ℝ)
    (pos : ∀ z t, 0 ≤ f z t) :
    (sample ws (fun t => h.avg (fun z => f z t))) ^ (2 ^ ws.length) ≤ cube ws h f := by
  induction ws generalizing H with
  | nil => simp [cube,sample]
  | cons w ws ih =>
    let g (t : List T) (z : H) := w.avg (fun a => f z (a::t))
    have rearrange : sample (w::ws) (fun t => h.avg (fun z => f z t)) =
        sample ws (fun t => h.avg (g t)) := by
      change w.avg (fun a => sample ws (fun t => h.avg (fun z => f z (a::t)))) = _
      rw [move]
      congr 1
      funext t
      exact mean_swap w.atom h.atom (fun a z => f z (a::t))
    have gp (t : List T) (z : H) : 0 ≤ g t z := avg_pos w (fun a => pos z _)
    have step : (sample ws (fun t => h.avg (g t)))^2 ≤
        sample ws (fun t => (h.prod (w.prod w)).avg (fun p =>
          f p.1 (p.2.1::t) * f p.1 (p.2.2::t))) := by
      refine (sample_square _ _ (fun t => avg_pos _ (gp t))).trans (sample_mono _ _ _ ?_)
      intro t
      rw [avg_prod]
      refine (square h (g t) (gp t)).trans_eq ?_
      congr 1; funext z
      exact independent_square w (fun a => f z (a::t))
    rw [rearrange,List.length_cons,pow_succ',pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) step _).trans
      (ih _ _ (fun p t => mul_nonneg (pos p.1 _) (pos p.1 _)))

#print axioms all_choices
end WellNestedWordProblem.Exchange.Box
