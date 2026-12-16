import WNExchangeRuns
import WNExchangeChainShift

/-! A single normalized lower-degree equation for every new cell value.
All its sign-changing coefficients come from explicit internal or central
switches of the parsed original child list. -/
namespace WellNestedWordProblem.Exchange.NormalizedReduction
open WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Switches WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.ChainShift
variable {G : Type} [Group G]

theorem edge_source (u h v : G) (p : Pick G) (ps : List (Pick G)) (c : G) (mem : c∈edges u h v p ps) :
    ∃ (q t : Pick G) (pre tail : List (Pick G)), p::ps=pre++q::t::tail ∧ t.1.2= !q.1.2 ∧
      c=connector u h v q.1.1 t.1.1 q.1.2 (!q.1.2) q.2 := by
  induction ps generalizing p with
  | nil => simp [edges] at mem
  | cons t ts ih =>
    rcases List.mem_append.mp mem with first | later
    · have ne : p.1.2≠t.1.2 := by intro same; simp [junction,same] at first
      have other : t.1.2= !p.1.2 := by cases a : p.1.2 <;> cases b : t.1.2 <;> simp_all
      exact ⟨p,t,[],ts,rfl,other,by simpa [junction,ne,other] using first⟩
    · obtain ⟨a,b,lead,tail,shape,diff,eq⟩ := ih t later
      exact ⟨a,b,p::lead,tail,congrArg (p::·) shape,diff,eq⟩

def sources (h u v u' v' : G) (pre : List (Letter G)) (p : Pick G) (ps : List (Pick G)) :=
  (edges u' h v' p ps).reverse.map (·⁻¹) ++
  [(central h u' v' p.1.1 p.1.2 pre)⁻¹ * central h u v p.1.1 p.1.2 pre] ++ edges u h v p ps

def computed (a b h u v u' v' : G) (pre : List (Letter G)) (p : Pick G) (ps : List (Pick G)) :=
  (moved a b (WellNestedWordProblem.Exchange.Chain.compare (WellNestedWordProblem.Exchange.Runs.branch h u v pre p ps)
    (WellNestedWordProblem.Exchange.Runs.branch h u' v' pre p ps))).body

/-- The sample group element `x` occurs only in the displayed `run`, so the
same equation and the same target work for its entire conditional fiber. -/
theorem reduced_exact (a b h u v u' v' : G) (jobs : List (Job G)) (m : Nat)
    (pos : 0 < jobs.countP (fun j => j.2.2)) (drop : 2*jobs.countP (fun j => j.2.2) < m) :
    ∃ (pre : List (Letter G)) (p : Pick G) (ps : List (Pick G)) (C : Chain G) (target : G),
      flatten ⟨pre,p::ps⟩ = jobs ∧ arity C = 2*jobs.countP (fun j => j.2.2) ∧ arity C < m ∧
      (∀ x, F h u v (a*x*b) jobs = F h u' v' (a*x*b) jobs ↔ run x C=target) ∧
      (∃ l r : G, target=l*r ∧ ∀ x, run x C=l*(F h u' v' (a*x*b) jobs)⁻¹*F h u v (a*x*b) jobs*r) ∧
      C=computed a b h u v u' v' pre p ps ∧
      ∀ c∈switches C, ∃ z∈sources h u v u' v' pre p ps,
        c=conjugate b z ∨ c=conjugate a⁻¹ z := by
  have original := flatten_parse jobs
  have count := size jobs
  generalize data_eq : parse jobs = data at original count
  obtain ⟨pre,ps⟩ := data
  cases ps with
  | nil => simp at count; omega
  | cons p ps =>
    let A := WellNestedWordProblem.Exchange.Runs.branch h u v pre p ps
    let B := WellNestedWordProblem.Exchange.Runs.branch h u' v' pre p ps
    let O := WellNestedWordProblem.Exchange.Chain.compare A B
    let shifted := moved a b O
    let target := shifted.left⁻¹*(B.right*A.right⁻¹)*shifted.right⁻¹
    have n : arity shifted.body=2*jobs.countP (fun j => j.2.2) := by
      simp only [shifted,arity_moved,O,WellNestedWordProblem.Exchange.Chain.compare,arity_glue,arity_invert,A,B,WellNestedWordProblem.Exchange.Runs.branch,arity_body]
      simpa [Nat.two_mul] using congrArg (fun r : Nat => r+r) count
    refine ⟨pre,p,ps,shifted.body,target,original,n,n ▸ drop,?_,?_,rfl,?_⟩
    · intro x
      rw [←original,←branch_eval,←branch_eval,comparison_run]
      change run (a*x*b) O=B.right*A.right⁻¹ ↔ _
      rw [←evaluated]; change shifted.left * run x shifted.body * shifted.right = _ ↔ _
      constructor
      · intro eq; unfold target; rw [←eq]; group
      · intro eq; rw [eq]; unfold target; group
    · refine ⟨shifted.left⁻¹*B.right,A.right⁻¹*shifted.right⁻¹,by simp [target,mul_assoc],?_⟩
      intro x
      rw [←original,←branch_eval,←branch_eval]
      have ev : shifted.left*run x shifted.body*shifted.right = run (a*x*b) O := WellNestedWordProblem.Exchange.ChainShift.evaluated ..
      change _ = run (a*x*b) (WellNestedWordProblem.Exchange.Chain.compare A B) at ev
      rw [WellNestedWordProblem.Exchange.Chain.compare,run_glue,run_invert] at ev
      have cut := congrArg (fun z : G => shifted.left⁻¹*z*shifted.right⁻¹) ev
      change run x shifted.body = _ * (B.run (a*x*b))⁻¹ * A.run (a*x*b) * _
      simpa [Branch.run,mul_assoc] using cut
    · intro c hc
      rw [show switches shifted.body=(tagged O).map (fun (s,z) => source a b s z) from WellNestedWordProblem.Exchange.ChainShift.all_switches _ _ _] at hc
      obtain ⟨⟨s,z⟩,hz,rfl⟩ := List.mem_map.mp hc
      have old : z∈switches O := values O ▸ List.mem_map_of_mem (f:=Prod.snd) hz
      rw [show switches O=sources h u v u' v' pre p ps from WellNestedWordProblem.Exchange.Runs.all_switches ..] at old
      exact ⟨z,old,by cases s <;> simp [source]⟩

theorem reduced (a b h u v u' v' : G) (jobs : List (Job G)) (m : Nat)
    (pos : 0 < jobs.countP (fun j => j.2.2)) (drop : 2*jobs.countP (fun j => j.2.2) < m) :
    ∃ (pre : List (Letter G)) (p : Pick G) (ps : List (Pick G)) (C : Chain G) (target : G),
      flatten ⟨pre,p::ps⟩ = jobs ∧ arity C = 2*jobs.countP (fun j => j.2.2) ∧ arity C < m ∧
      (∀ x, F h u v (a*x*b) jobs = F h u' v' (a*x*b) jobs ↔ run x C=target) ∧
      (∃ l r : G, target=l*r ∧ ∀ x, run x C=l*(F h u' v' (a*x*b) jobs)⁻¹*F h u v (a*x*b) jobs*r) ∧
      ∀ c∈switches C, ∃ z∈sources h u v u' v' pre p ps,
        c=conjugate b z ∨ c=conjugate a⁻¹ z := by
  obtain ⟨pre,p,ps,C,target,shape,n,lt,iff,eq,_,sw⟩ := reduced_exact a b h u v u' v' jobs m pos drop
  exact ⟨pre,p,ps,C,target,shape,n,lt,iff,eq,sw⟩

#print axioms reduced
end WellNestedWordProblem.Exchange.NormalizedReduction
