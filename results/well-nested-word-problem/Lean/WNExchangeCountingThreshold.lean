import WNExchangePositiveChain
import WNExchangeTorsionCount

/-! Convert the uniform threshold into the exact integer counting bound.
At a nonzero probability p use K=2r/p, so the threshold and p≤1 force
the cardinality bound without introducing fractional powers. -/
namespace WellNestedWordProblem.Exchange.CountingThreshold
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.UniformProducts WellNestedWordProblem.Exchange.TorsionCount
variable {X Y G : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem injective_atom (f : X→G) (inj : Function.Injective f) (g : G) :
    mass (uniform X) f g≤(Fintype.card X:ℝ)⁻¹ := by
  classical
  by_cases found : ∃x,f x=g
  · obtain ⟨x,rfl⟩ := found
    simp [mass,chance,uniform,Law.avg,mean,inj.eq_iff]
  · have miss (x : X) : f x≠g := fun e => found ⟨x,e⟩
    simp [mass,chance,uniform,Law.avg,mean,miss]

noncomputable def count (E : Y→Prop) := ∑y,hits (E y)

theorem proportion (E : Y→Prop) :
    chance (uniform Y) E=(count E : ℝ)/(Fintype.card Y : ℝ) := by
  classical
  unfold chance uniform Law.avg mean
  rw [←Finset.mul_sum,div_eq_inv_mul]
  congr 1
  simp [count,hits]

theorem clear (E : Y→Prop) (w B P : Nat) (hw : 0<w) (hp : 0<P)
    (small : ∀K : ℝ,2≤K → ((B+1)*w : Nat)≤K → (Fintype.card X : ℝ)⁻¹≤(K⁻¹)^P → chance (uniform Y) E≤K⁻¹) :
    Fintype.card X*(count E)^P≤(2*(B+1))^P*w^P*(Fintype.card Y)^P := by
  classical
  let a := chance (uniform Y) E
  let r := (B+1)*w
  have ra : 0<r := Nat.mul_pos (Nat.zero_lt_succ _) hw
  have rone : (1:ℝ)≤r := by exact_mod_cast ra
  have anon : 0≤a := avg_pos _ (fun _ => by split <;> norm_num)
  have ab : a≤1 := chance_bound _ _ (fun _ => by split <;> norm_num)
  have Ypos : 0<(Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have Xpos : 0<(Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have reads : a*(Fintype.card Y : ℝ)=(count E : ℝ) := ((div_eq_iff Ypos.ne').mp (proportion E).symm).symm
  by_cases apos : 0<a
  · let K := (2*r : ℝ)/a
    have two : 2≤K := (le_div_iff₀ apos).mpr (by nlinarith)
    have gr : (r:ℝ)≤K := (le_div_iff₀ apos).mpr (by nlinarith)
    have Kpos : 0<K := by linarith
    have ka : K*a=2*r := div_mul_cancel₀ _ apos.ne'
    have bound : (Fintype.card X : ℝ)≤K^P := by
      by_contra! more
      have cheap : (Fintype.card X : ℝ)⁻¹≤(K⁻¹)^P := by
        rw [inv_pow]; exact inv_anti₀ (pow_pos Kpos _) more.le
      have est := small K two gr cheap
      have bad : a*K≤1 := (le_div_iff₀ Kpos).mp (by simpa only [one_div] using est)
      linarith [mul_comm a K]
    have final := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound (pow_nonneg apos.le P)) (pow_nonneg Ypos.le P)
    have lhs : (Fintype.card X : ℝ)*a^P*(Fintype.card Y:ℝ)^P=Fintype.card X*(count E : ℝ)^P := by
      rw [mul_assoc,←mul_pow,reads]
    have rhs : K^P*a^P*(Fintype.card Y:ℝ)^P=(2*((B:ℝ)+1))^P*(w:ℝ)^P*(Fintype.card Y:ℝ)^P := by
      have split : 2*(r:ℝ)=(2*((B:ℝ)+1))*(w:ℝ) := by dsimp [r]; push_cast; ring
      rw [←mul_pow,ka,split,mul_pow]
    rw [lhs,rhs] at final
    exact_mod_cast final
  · have zero : a=0 := le_antisymm (le_of_not_gt apos) anon
    have num : count E=0 := by rw [zero,zero_mul] at reads; exact_mod_cast reads.symm
    simp [num,zero_pow hp.ne']

#print axioms clear
end WellNestedWordProblem.Exchange.CountingThreshold
