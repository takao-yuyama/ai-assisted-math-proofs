import WNExchangeFieldRadius
import WNExchangeDonors

/-! A nonempty run of unselected slots is an equation of its literal
length. Uniform conjugation of its switches preserves their unconditional
atom bound, while arbitrary outside-dependent endpoint multipliers preserve
the conditional concentration conclusion. -/
namespace WellNestedWordProblem.Exchange.SliceProbability
open WellNestedWordProblem.Exchange.AuxiliaryChain WellNestedWordProblem.Exchange.OriginalSwitches WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.Mixed
open WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.ChainRadius WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.SwitchProbability
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Radius
variable {G T X H : Type} [Group G] [Fintype X] [Fintype H]

def lettersAt (s : H) (xs : List (Letter (H→G))) := xs.map (fun q => (q.1 s,q.2))
def fixed (x : G) : H→G := fun _ => x

omit [Fintype H] in
private theorem run_at (s : H) (x : G) (t : Chain (H→G)) : run (fixed x) t s=run x (point s t) := by
  induction t with
  | end_ b => cases b <;> rfl
  | step b c t ih => cases b <;> simp [run,fixed,signed,point] at ih ⊢ <;> exact ih

omit [Fintype H] in
theorem constants_at (s : H) (u x v : G) (xs : List (Letter (H→G))) :
    constants (fixed u) (fixed x) (fixed v) xs s = constants u x v (lettersAt s xs) := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    change _ * constants (fixed u) (fixed x) (fixed v) qs s = _ * constants u x v (lettersAt s qs)
    rw [ih]; obtain ⟨c,b⟩ := q; cases b <;> rfl

def Atom (h : Law H) (δ : ℝ) (c : H→G) := ∀z,mass h c z≤δ

theorem fixed_conjugate (h : Law H) (δ : ℝ) {b : H→G} (a : G) (small : Atom h δ b) :
    Atom h δ (conjugate (fixed a) b) :=
  WellNestedWordProblem.Exchange.Donors.translate_atom h b a a⁻¹ δ small

theorem body_small (h : Law H) (δ : ℝ) (l r : G) (a : Letter (H→G)) (xs : List (Letter (H→G)))
    (small : ∀z∈deltas (a::xs), Atom h δ z.2) :
    ∀c∈switches (bare (fixed l) (fixed r) a xs).body, Atom h δ c := by
  intro c hc
  rw [bare_switches] at hc
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp hc
  cases sign : z.1
  · exact fixed_conjugate h δ l⁻¹ (small _ mem)
  · exact fixed_conjugate h δ r (small _ mem)

def Estimate (h : Law H) (p : Law X) (f : X→G) (C : Chain (H→G)) (η : ℝ) :=
  ConditionalAtomBound h p (fun s x => run (f x) (point s C)) η

theorem nonempty_run (e : T→G) (h : Law H) (p : Law X) (f : X→G) (δ η : ℝ) (n : Nat)
    (l r : G) (a : Letter (H→G)) (xs : List (Letter (H→G))) (L : Radius e n l) (R : Radius e n r)
    (sizes : ∀z∈a::xs,Uniform e n z.1) (small : ∀z∈deltas (a::xs), Atom h δ z.2)
    (estimate : ∀ C : Chain (H→G), arity C=xs.length+1 → All e ((5*(xs.length+1)+4)*n) C →
      (∀c∈switches C,Atom h δ c) → Estimate h p f C η) :
    ConditionalAtomBound h p (fun s x => constants l (f x) r (lettersAt s (a::xs))) η := by
  let A := bare (fixed l) (fixed r) a xs
  have height : arity A.body=xs.length+1 := by simp [A,bare]
  have part (z) (hz : z∈a::xs) : pieces e (xs.length+1) n (plain z) :=
    ⟨sizes z hz,by simp [plain],by simp [plain]⟩
  have bd : All e ((5*(xs.length+1)+4)*n) A.body := by
    apply branch_coefficients (fun _ => L) (mono (unit e) (Nat.zero_le n)) (fun _ => R) _ _ (part a (by simp))
    intro z mem
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp mem
    exact part c (by simp [hm])
  have bound := estimate A.body height bd (body_small h δ l r a xs small)
  apply congruent _ _ _ _ _ _ (random_translate h p _ η bound A.left A.right)
  intro s x
  have eq := congrFun (bare_value (fixed l) (fixed r) (fixed (f x)) a xs) s
  simpa only [Branch.run,Pi.mul_apply,run_at,constants_at,A] using eq

#print axioms nonempty_run
end WellNestedWordProblem.Exchange.SliceProbability
