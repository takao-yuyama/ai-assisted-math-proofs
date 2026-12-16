import WNExchangeThresholdInduction
import WNExchangePositive

/-! Normalize any positive one-variable word, preserving its true nonzero
degree, the coefficient spelling budget, and its exact solution event. -/
namespace WellNestedWordProblem.Exchange.PositiveChain
open WellNestedWordProblem.Exchange.Factorization WellNestedWordProblem.Exchange.UniformProducts WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.ChainRadius
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.SliceProbability WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Positive
open WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.ThresholdBase
variable {G T : Type} [Group G]

theorem collect_bound (e : T→G) (gen : Generating e) (P : List (Symbol G)) (pos : Symbol.var false∉P) :
    Radius e (cost (norm gen) P) (collect P).front ∧
    ∀a∈(collect P).slots,a.1=true ∧ Radius e (cost (norm gen) P) a.2 := by
  induction P with
  | nil => exact ⟨Radius.one e,by simp [collect]⟩
  | cons a P ih =>
    obtain ⟨head,tail⟩ := ih (fun m => pos (List.mem_cons_of_mem _ m))
    cases a with
    | const c =>
      refine ⟨(has_norm gen c).mul head,?_⟩
      intro a mem
      obtain ⟨sg,rad⟩ := tail a mem
      exact ⟨sg,rad.mono (Nat.le_add_left _ _)⟩
    | var b =>
      have yes : b=true := by cases b <;> simp_all
      subst b
      refine ⟨(Radius.one e).mono (Nat.zero_le _),?_⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact ⟨rfl,head.mono (by simp [cost])⟩
      · obtain ⟨sg,r⟩ := tail z later; exact ⟨sg,r.mono (by simp [cost])⟩

theorem slots_chain (e : T→G) (w : Nat) (xs : List (Bool×G)) (ne : xs≠[])
    (positive : ∀c∈xs,c.1=true ∧ Radius e w c.2) :
    ∃ (C : Chain (Unit→G)) (last : G), arity C=xs.length ∧ first C=true ∧ switches C=[] ∧ All e w C ∧
      ∀x,run x (point () C)*last=equation xs x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨sg,rad⟩ := positive a (by simp)
    cases xs with
    | nil =>
      refine ⟨.end_ true,a.2,rfl,rfl,rfl,trivial,fun x => ?_⟩
      simp [equation,run,point,sg,signed]
    | cons q qs =>
      obtain ⟨C,last,deg,fst,sw,bd,eval⟩ := ih (by simp) (fun c hc => positive c (List.mem_cons_of_mem a hc))
      refine ⟨.step true (fun _ => a.2) C,last,by simp [arity,deg],rfl,by simp [switches,sw,fst,junction],⟨fun _ => rad,bd⟩,?_⟩
      intro x
      change signed true x*a.2*run x (point () C)*last=signed a.1 x*a.2*equation (q::qs) x
      rw [mul_assoc,eval,sg]

theorem compile (e : T→G) (gen : Generating e) (P : List (Symbol G)) (pos : Symbol.var false∉P) (nz : 0<degree P) :
    ∃ (C : Chain (Unit→G)) (target : G), arity C=degree P ∧ switches C=[] ∧ All e (cost (norm gen) P) C ∧
      ∀x,WellNestedWordProblem.Exchange.Mixed.read x P=1 → run x (point () C)=target := by
  have degree_ := (collected (1:G) P).2
  have ne : (collect P).slots≠[] := by intro eq; rw [eq] at degree_; simp at degree_; omega
  obtain ⟨C,last,deg,_,sw,rad,eval⟩ := slots_chain e (cost (norm gen) P) (collect P).slots ne (collect_bound e gen P pos).2
  refine ⟨C,(collect P).front⁻¹*last⁻¹,deg.trans degree_,sw,rad,?_⟩
  intro x hx
  have eq := (collected x P).1
  rw [←eval,hx] at eq
  have res := congrArg (fun z => (collect P).front⁻¹*z*last⁻¹) eq
  simpa [mul_assoc] using res

#print axioms compile
end WellNestedWordProblem.Exchange.PositiveChain
