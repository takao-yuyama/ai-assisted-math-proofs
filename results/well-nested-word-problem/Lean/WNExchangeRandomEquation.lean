import WNExchangeNormalizedReduction

/-! A single comparison shape with random coefficient functions. Membership
in the list of all switch coefficients holds for functions on the whole
outside sample space, before any particular outside sample is selected. -/
namespace WellNestedWordProblem.Exchange.RandomEquation
open WellNestedWordProblem.Exchange.NormalizedReduction WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Runs
variable {H G : Type} [Group G]

def point (s : H) : Chain (H→G) → Chain G
  | .end_ b => .end_ b
  | .step b c t => .step b (c s) (point s t)

def jobsAt (s : H) (jobs : List (Job (H→G))) := jobs.map (fun q => (q.1 s,q.2))

def evAt (s : H) : (H→G) →* G where
  toFun g := g s
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem signed_apply (s : H) (b : Bool) (x : H→G) : signed b x s = signed b (x s) := by cases b <;> rfl

private theorem run_apply (s : H) (x : H→G) (t : Chain (H→G)) : run x t s = run (x s) (point s t) := by
  induction t with
  | end_ b => exact signed_apply _ _ _
  | step b c t ih => simpa [point,run,signed_apply] using congrArg (fun g => signed b (x s) * c s * g) ih

private theorem f_apply (s : H) (jobs : List (Job (H→G))) (h u v x : H→G) :
    F h u v x jobs s=F (h s) (u s) (v s) (x s) (jobsAt s jobs) := by
  unfold F jobsAt
  simp only [Pi.mul_apply,List.map_map,Function.comp_def]
  apply congrArg (fun z => v s*z*u s)
  rw [show ∀ (zs : List (H→G)), zs.prod s=(zs.map (evAt s)).prod from fun zs => map_list_prod (evAt s) zs]
  congr 1
  simp only [List.map_map,Function.comp_def,evAt,MonoidHom.coe_mk,OneHom.coe_mk]
  apply List.map_congr_left; intro q _
  cases q with | mk c info => cases info with | mk b chosen => cases b <;> cases chosen <;> rfl

private theorem cancel_iff (g k l r : G) : g=k ↔ l*k⁻¹*g*r=l*r := by
  constructor
  · intro e; rw [e]; group
  · intro e; have t := congrArg (fun z : G => k*l⁻¹*z*r⁻¹) e; simpa [mul_assoc] using t

/-- The independent variable can be any scalar `x`. A switch is identified
as a specific function of the outside parameters, so correlated coefficients
and a target chosen separately for every sample are covered. -/
theorem uniform_reduction_exact (a b h u v u' v' : H→G) (jobs : List (Job (H→G))) (m : Nat)
    (pos : 0 < jobs.countP (fun j => j.2.2)) (drop : 2*jobs.countP (fun j => j.2.2) < m) :
    ∃ (pre : List (Letter (H→G))) (p : Pick (H→G)) (ps : List (Pick (H→G)))
      (C : Chain (H→G)) (target : H→G),
      flatten ⟨pre,p::ps⟩ = jobs ∧ arity C = 2*jobs.countP (fun j => j.2.2) ∧ arity C < m ∧
      (∀ s x, F (h s) (u s) (v s) (a s*x*b s) (jobsAt s jobs) =
        F (h s) (u' s) (v' s) (a s*x*b s) (jobsAt s jobs) ↔ run x (point s C)=target s) ∧
      C=computed a b h u v u' v' pre p ps ∧
      ∀ c∈switches C, ∃ z∈sources h u v u' v' pre p ps,
        c=conjugate b z ∨ c=conjugate a⁻¹ z := by
  obtain ⟨pre,p,ps,C,tar,flat,n,lt,_,⟨l,r,target,eval⟩,canonical,switch⟩ := reduced_exact a b h u v u' v' jobs m pos drop
  refine ⟨pre,p,ps,C,tar,flat,n,lt,?_,canonical,switch⟩
  intro s x
  have eq := congrFun (eval (fun _ : H => x)) s
  rw [run_apply] at eq
  simp only [Pi.mul_apply,Pi.inv_apply,f_apply] at eq
  rw [eq,target,Pi.mul_apply]
  exact cancel_iff ..

theorem uniform_reduction (a b h u v u' v' : H→G) (jobs : List (Job (H→G))) (m : Nat)
    (pos : 0 < jobs.countP (fun j => j.2.2)) (drop : 2*jobs.countP (fun j => j.2.2) < m) :
    ∃ (pre : List (Letter (H→G))) (p : Pick (H→G)) (ps : List (Pick (H→G)))
      (C : Chain (H→G)) (target : H→G),
      flatten ⟨pre,p::ps⟩ = jobs ∧ arity C = 2*jobs.countP (fun j => j.2.2) ∧ arity C < m ∧
      (∀ s x, F (h s) (u s) (v s) (a s*x*b s) (jobsAt s jobs) =
        F (h s) (u' s) (v' s) (a s*x*b s) (jobsAt s jobs) ↔ run x (point s C)=target s) ∧
      ∀ c∈switches C, ∃ z∈sources h u v u' v' pre p ps,
        c=conjugate b z ∨ c=conjugate a⁻¹ z := by
  obtain ⟨pre,p,ps,C,tar,shape,n,lt,eq,_,sw⟩ := uniform_reduction_exact a b h u v u' v' jobs m pos drop
  exact ⟨pre,p,ps,C,tar,shape,n,lt,eq,sw⟩

#print axioms uniform_reduction
end WellNestedWordProblem.Exchange.RandomEquation
