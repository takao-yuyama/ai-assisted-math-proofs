import WNExchangeQuadratic
import WNExchangeSwitches

/-! Conditional four-corner reduction of a fixed heavy record to a family
of explicitly lower-degree equations. The remaining variable is independent
of all the coefficients, including the frozen portions of its row. -/
namespace WellNestedWordProblem.Exchange.Conditional
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.Quadratic WellNestedWordProblem.Exchange.Mixed
variable {X Y H G : Type} [Fintype X] [Fintype Y] [Fintype H] [Group G]

def substitute (a b : G) (P : List (Symbol G)) : List (Symbol G) := P.flatMap (fun tok => match tok with
  | .const c => [.const c]
  | .var true => [.const a,.var true,.const b]
  | .var false => [.const b⁻¹,.var false,.const a⁻¹])

theorem evaluated (a b x : G) (P : List (Symbol G)) :
    WellNestedWordProblem.Exchange.Mixed.read x (substitute a b P) = WellNestedWordProblem.Exchange.Mixed.read (a*x*b) P := by
  induction P with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | const c => exact congrArg (c*·) ih
    | var s => cases s <;> simp [substitute,WellNestedWordProblem.Exchange.Mixed.read,atom,signed,mul_assoc] at ih ⊢ <;> exact ih

theorem same_degree (a b : G) (P : List (Symbol G)) : degree (substitute a b P)=degree P := by
  induction P with
  | nil => rfl
  | cons t ts ih => cases t with
    | const c => simpa [degree,substitute] using ih
    | var s => cases s <;> simpa [degree,substitute] using ih

theorem switch_conjugate (a b c : G) (s : Bool) :
    rightPart s a b * c * leftPart (!s) a b = if s then conjugate b c else conjugate a⁻¹ c := by
  cases s <;> simp [leftPart,rightPart,conjugate]

def lower (f : X→G) (a b : H→G) (u v : H→Y→G)
    (jobs : H→X→List (G×Bool×Bool)) (s : H) (x : X) (y y' : Y) :=
  substitute (a s) (b s) (comparison (a s*f x*b s) (u s y) (v s y) (u s y') (v s y') (jobs s x))

omit [Fintype X] [Fintype Y] [Fintype H] in
theorem lower_degree (f : X→G) (a b : H→G) (u v : H→Y→G)
    (jobs : H→X→List (G×Bool×Bool)) (s : H) (x : X) (y y' : Y) :
    degree (lower f a b u v jobs s x y y')=2*(jobs s x).countP (fun p => p.2.2) := by
  rw [lower,same_degree,comparison_degree]

/-- A four-corner event implies a test of the fresh cell sample with all
other coordinates fixed. No conditioning of the coefficient law is needed. -/
theorem rectangle_test (s₀ : Law H) (p : Law X) (q : Law Y) (E : H→X→Y→Prop)
    (P : H→X→Y→Y→X→Prop) (four : ∀ s x x' y y', E s x y → E s x' y → E s x y' → E s x' y' → P s x y y' x') :
    (s₀.avg (fun s => p.avg (fun x => chance q (E s x))))^4 ≤
      s₀.avg (fun s => p.avg (fun x => q.avg (fun y => q.avg (fun y' => chance p (P s x y y'))))) := by
  classical
  let R (s : H) (x : X) (y : Y) : ℝ := if E s x y then 1 else 0
  have pos (s x y) : 0≤R s x y := by dsimp [R]; split <;> norm_num
  change (s₀.avg (fun s => p.avg (fun x => q.avg (R s x))))^4 ≤ _
  apply (pow_mean_le s₀.nonneg s₀.total (fun s => avg_pos p (fun x => avg_pos q (pos s x))) 4).trans
  apply avg_mono
  intro s
  apply (rectangle p q (R s) (pos s)).trans
  apply avg_mono; intro x; apply avg_mono; intro y
  rw [show q.avg (fun y' => chance p (fun x' => P s x y y' x')) =
      p.avg (fun x' => q.avg (fun y' => if P s x y y' x' then 1 else 0))
      from mean_swap ..]
  apply avg_mono; intro x'; apply avg_mono; intro y'
  by_cases all : E s x y ∧ E s x' y ∧ E s x y' ∧ E s x' y'
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := all
    have eq := four s x x' y y' h₁ h₂ h₃ h₄
    simp [R,h₁,h₂,h₃,h₄,eq]
  · have zero : (R s x y * R s x' y)*(R s x y' * R s x' y') = 0 := by
      by_cases h₁ : E s x y
      · by_cases h₂ : E s x' y
        · by_cases h₃ : E s x y'
          · have h₄ : ¬E s x' y' := fun h => all ⟨h₁,h₂,h₃,h⟩
            simp [R,h₄]
          · simp [R,h₃]
        · simp [R,h₂]
      · simp [R,h₁]
    rw [zero]; split <;> norm_num


/-- `four` is the literal two-donor comparison at a selected node. It is
required only on record members. In the upper bound the new cell sample is
integrated last against its original unconditional law. -/
theorem fourth (s₀ : Law H) (p : Law X) (q : Law Y) (E : H→X→Y→Prop)
    (f : X→G) (a b : H→G) (u v : H→Y→G) (jobs : H→X→List (G×Bool×Bool))
    (four : ∀ s x x' y y', E s x y → E s x' y → E s x y' → E s x' y' →
      F (a s*f x*b s) (u s y) (v s y) (a s*f x'*b s) (jobs s x) =
      F (a s*f x*b s) (u s y') (v s y') (a s*f x'*b s) (jobs s x)) :
    (s₀.avg (fun s => p.avg (fun x => chance q (E s x))))^4 ≤
      s₀.avg (fun s => p.avg (fun x => q.avg (fun y => q.avg (fun y' =>
        chance p (fun x' => WellNestedWordProblem.Exchange.Mixed.read (f x') (lower f a b u v jobs s x y y')=1))))) := by
  apply rectangle_test
  intro s x x' y y' p₁ p₂ p₃ p₄
  simp [lower,evaluated,comparison_read,four s x x' y y' p₁ p₂ p₃ p₄]

#print axioms fourth
end WellNestedWordProblem.Exchange.Conditional
