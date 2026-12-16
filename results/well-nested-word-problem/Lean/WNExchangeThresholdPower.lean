import WNExchangeDegreeStep
import Mathlib.Algebra.Order.Archimedean.Basic

/-! For a scale K ≥ 2 every fixed grammar polynomial in r ≤ K is bounded
by a fixed power of K. Consequently the signed-degree induction can use
integer concentration thresholds (K⁻¹)^P throughout. -/
namespace WellNestedWordProblem.Exchange.ThresholdPower
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.RenderedSize WellNestedWordProblem.Exchange.PaddedModel WellNestedWordProblem.Exchange.Commuting

def Envelope (f : Nat→Nat) := ∃ a : Nat,∀ (K : ℝ),2≤K → ∀r : Nat,(r:ℝ)≤K → (f r : ℝ)≤K^a

theorem id_bound : Envelope id := ⟨1,fun _ _ _ r => by simpa using r⟩
theorem const_bound (n : Nat) : Envelope (fun _ => n) := by
  refine ⟨n,fun K large _ _ => ?_⟩
  have h : n≤2^n := Nat.le_of_lt (Nat.lt_two_pow_self)
  exact (show (n:ℝ)≤(2:ℝ)^n by exact_mod_cast h).trans (pow_le_pow_left₀ (by norm_num) large n)

theorem plus {f g : Nat→Nat} (a : Envelope f) (b : Envelope g) : Envelope (fun r => f r+g r) := by
  obtain ⟨u,F⟩ := a; obtain ⟨v,G⟩ := b
  refine ⟨(max u v)+1,fun K hk r R => ?_⟩
  have hf := (F K hk r R).trans (pow_le_pow_right₀ (by linarith : 1≤K) (Nat.le_max_left u v))
  have hg := (G K hk r R).trans (pow_le_pow_right₀ (by linarith : 1≤K) (Nat.le_max_right u v))
  rw [Nat.cast_add,pow_succ]
  nlinarith [show 0≤K^(max u v) by positivity]

theorem times {f g : Nat→Nat} (a : Envelope f) (b : Envelope g) : Envelope (fun r => f r*g r) := by
  obtain ⟨u,F⟩ := a; obtain ⟨v,G⟩ := b
  refine ⟨u+v,fun K hk r R => ?_⟩
  rw [Nat.cast_mul,pow_add]
  exact mul_le_mul (F K hk r R) (G K hk r R) (by positivity) (pow_nonneg (by linarith) _)

theorem power {f : Nat→Nat} (a : Envelope f) (m : Nat) : Envelope (fun r => (f r)^m) := by
  obtain ⟨u,F⟩ := a
  refine ⟨u*m,fun K hk r R => ?_⟩
  rw [Nat.cast_pow,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (F K hk r R) m

theorem left (a : Nat) {f : Nat→Nat} (hf : Envelope f) : Envelope (fun r => a*f r) := times (const_bound a) hf

theorem factor_bound (k D : Nat) {f : Nat→Nat} (a : Envelope f) : Envelope (fun r => factor k D (f r)) := by
  have b := plus a (const_bound 1)
  exact left D (times b (left (k+1) (power (plus (left (k+1) (times b b)) (const_bound 1)) k)))

theorem size_bound {d : Nat} {sg : Fin d→Bool} (g : Grid d sg) {f : Nat→Nat} (a : Envelope f) :
    Envelope (fun r => lengthAt g (required g (WellNestedWordProblem.Exchange.DonorModel.scale g*f r))) :=
  plus (const_bound _) (left _ (left _ (left _ a)))

theorem lift_scale {K : ℝ} (hk : 2≤K) {P b : Nat} (le : b≤P) : K^b ≤ K^P := pow_le_pow_right₀ (by linarith) le

theorem inverse_bound {K : ℝ} (hk : 2≤K) {P Q : Nat} (le : P≤Q) : (K⁻¹)^Q≤(K⁻¹)^P := by
  simp only [inv_pow]
  exact inv_anti₀ (pow_pos (by linarith) _) (lift_scale hk le)

theorem absorb {K a z : ℝ} (hk : 2≤K) {t b P : Nat} (ht : 0<t) (_ha : 0≤a) (_hz : 0≤z)
    (hb : t+b≤P) (estimate : a^t≤K^b*z) (rare : z≤(K⁻¹)^P) : a≤K⁻¹ := by
  have non := (show 0<K by linarith)
  have zle := rare.trans (inverse_bound hk hb)
  have power : a^t≤(K⁻¹)^t := by
    apply estimate.trans
    refine (mul_le_mul_of_nonneg_left zle (pow_nonneg non.le _)).trans_eq ?_
    rw [pow_add,inv_pow,inv_pow]
    field_simp
  exact le_of_pow_le_pow_left₀ ht.ne' (inv_nonneg.mpr non.le) power

#print axioms absorb
end WellNestedWordProblem.Exchange.ThresholdPower
