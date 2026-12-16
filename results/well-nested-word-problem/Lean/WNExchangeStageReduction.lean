import WNExchangeRandomEquation
import WNExchangeConditional
import WNExchangeSwitchProbability

/-! A fourth moment of the heavy exchange family is bounded by a strictly
lower-degree, independent-cell equation. Coefficient functions have explicit
switch origins in the unchanged probability space. -/
namespace WellNestedWordProblem.Exchange.StageReduction
open WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.NormalizedReduction WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.Runs
open WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Conditional
variable {X Y H G : Type} [Fintype X] [Fintype Y] [Fintype H] [Group G]

abbrev Outside (H X Y : Type) := H × X × Y × Y
noncomputable def law (s : Law H) (p : Law X) (q : Law Y) : Law (Outside H X Y) := s.prod (p.prod (q.prod q))

theorem reduce_exact (s₀ : Law H) (p : Law X) (q : Law Y) (E : H→X→Y→Prop) (f : X→G)
    (a b h u v u' v' : Outside H X Y → G) (jobs : List (Job (Outside H X Y → G))) (m : Nat)
    (pos : 0 < jobs.countP (fun j => j.2.2)) (drop : 2*jobs.countP (fun j => j.2.2) < m)
    (four : ∀ s x x' y y', let w : Outside H X Y := (s,x,y,y')
      E s x y → E s x' y → E s x y' → E s x' y' →
      F (h w) (u w) (v w) (a w*f x'*b w) (jobsAt w jobs) =
      F (h w) (u' w) (v' w) (a w*f x'*b w) (jobsAt w jobs)) :
    ∃ (pre : List (Letter (Outside H X Y → G))) (j : Pick (Outside H X Y → G)) (js : List (Pick (Outside H X Y → G)))
      (C : Chain (Outside H X Y → G)) (target : Outside H X Y → G),
      flatten ⟨pre,j::js⟩ = jobs ∧ arity C = 2*jobs.countP (fun t => t.2.2) ∧ arity C < m ∧
      (s₀.avg (fun s => p.avg (fun x => chance q (E s x))))^4 ≤
        (law s₀ p q).avg (fun w => chance p (fun x' => run (f x') (point w C)=target w)) ∧
      C=computed a b h u v u' v' pre j js ∧
      ∀ c∈switches C, ∃ z∈sources h u v u' v' pre j js, c=conjugate b z ∨ c=conjugate a⁻¹ z := by
  obtain ⟨pre,j,js,C,tar,shape,n,small,eq,canonical,sw⟩ := uniform_reduction_exact a b h u v u' v' jobs m pos drop
  refine ⟨pre,j,js,C,tar,shape,n,small,?_,canonical,sw⟩
  simp only [law,avg_prod]
  apply rectangle_test
  intro s x x' y y' p₁ p₂ p₃ p₄
  exact (eq (s,x,y,y') (f x')).mp (four s x x' y y' p₁ p₂ p₃ p₄)

theorem reduce (s₀ : Law H) (p : Law X) (q : Law Y) (E : H→X→Y→Prop) (f : X→G)
    (a b h u v u' v' : Outside H X Y → G) (jobs : List (Job (Outside H X Y → G))) (m : Nat)
    (pos : 0 < jobs.countP (fun j => j.2.2)) (drop : 2*jobs.countP (fun j => j.2.2) < m)
    (four : ∀ s x x' y y', let w : Outside H X Y := (s,x,y,y')
      E s x y → E s x' y → E s x y' → E s x' y' →
      F (h w) (u w) (v w) (a w*f x'*b w) (jobsAt w jobs) =
      F (h w) (u' w) (v' w) (a w*f x'*b w) (jobsAt w jobs)) :
    ∃ (pre : List (Letter (Outside H X Y → G))) (j : Pick (Outside H X Y → G)) (js : List (Pick (Outside H X Y → G)))
      (C : Chain (Outside H X Y → G)) (target : Outside H X Y → G),
      flatten ⟨pre,j::js⟩ = jobs ∧ arity C = 2*jobs.countP (fun t => t.2.2) ∧ arity C < m ∧
      (s₀.avg (fun s => p.avg (fun x => chance q (E s x))))^4 ≤
        (law s₀ p q).avg (fun w => chance p (fun x' => run (f x') (point w C)=target w)) ∧
      ∀ c∈switches C, ∃ z∈sources h u v u' v' pre j js, c=conjugate b z ∨ c=conjugate a⁻¹ z := by
  obtain ⟨pre,j,js,C,tar,shape,n,small,bound,_,sw⟩ := reduce_exact s₀ p q E f a b h u v u' v' jobs m pos drop four
  exact ⟨pre,j,js,C,tar,shape,n,small,bound,sw⟩

#print axioms reduce
end WellNestedWordProblem.Exchange.StageReduction
