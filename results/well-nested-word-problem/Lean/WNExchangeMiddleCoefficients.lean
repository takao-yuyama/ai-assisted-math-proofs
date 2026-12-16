import WNExchangeSliceProbability
import WNExchangeStageBase

/-! Each internal gap and the nonexceptional central switch of the lower
chain has a conditional atom estimate from a strictly smaller chain. The
exceptional central switch has the explicit degree-two conjugacy form. -/
namespace WellNestedWordProblem.Exchange.MiddleCoefficients
open WellNestedWordProblem.Exchange.AuxiliaryChain WellNestedWordProblem.Exchange.OriginalSwitches WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.Mixed
open WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.ChainRadius WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.SwitchProbability WellNestedWordProblem.Exchange.Switches
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.SliceProbability
variable {G T X H : Type} [Group G] [Fintype X] [Fintype H]

def Oracle (e : T→G) (h : Law H) (p : Law X) (f : X→G) (d r : Nat) (δ η : ℝ) :=
  ∀ C : Chain (H→G), arity C≤d → All e r C → (∀c∈switches C,Atom h δ c) → Estimate h p f C η

private theorem inner (e : T→G) (h : Law H) (p : Law X) (f : X→G) (d n : Nat) (δ η : ℝ)
    (l r : G) (xs : List (Letter (H→G))) (hn : xs≠[]) (len : xs.length≤d)
    (L : Radius e n l) (R : Radius e n r)
    (sizes : ∀z∈xs,Uniform e n z.1) (small : ∀z∈deltas xs,Atom h δ z.2)
    (ih : Oracle e h p f d ((5*d+4)*n) δ η) :
    ConditionalAtomBound h p (fun s x => constants l (f x) r (lettersAt s xs)) η := by
  cases xs with
  | nil => contradiction
  | cons a as =>
    apply nonempty_run e h p f δ η n l r a as L R sizes small
    intro C deg rad mass
    apply ih C (deg ▸ len) (all_mono rad ?_) mass
    exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left 5 len; simp only [List.length_cons] at this; omega)

theorem internal_nonempty (e : T→G) (h : Law H) (p : Law X) (f : X→G) (d n : Nat) (δ η : ℝ)
    (b : Bool) (v row : G) (c c' : H→G) (xs : List (Letter (H→G))) (hn : xs≠[]) (len : xs.length≤d)
    (V : Radius e n v) (Hrow : Radius e n row) (sizes : ∀z∈xs, Uniform e (n+n) z.1)
    (small : ∀z∈deltas xs, Atom h δ z.2)
    (ih : Oracle e h p f d ((5*d+4)*(n+n)) δ η) :
    ConditionalAtomBound h p (fun s x => connector (if b then f x else v) row (if b then v else f x)
      (c s) (c' s) b (!b) (lettersAt s xs)) η := by
  have empty : Radius e (n+n) 1 := (Radius.one e).mono (Nat.zero_le _)
  let l := if b then 1 else v*row
  let r := if b then row*v else 1
  have L : Radius e (n+n) l := by cases b <;> first | exact empty | exact V.mul Hrow
  have R : Radius e (n+n) r := by cases b <;> first | exact empty | exact Hrow.mul V
  have core := inner e h p f d (n+n) δ η l r xs hn len L R sizes small ih
  have translate := random_translate h p _ η core (fun s => if b then v*(c s)⁻¹ else v⁻¹*(c s)⁻¹)
    (fun s => if b then c' s*v⁻¹ else c' s*v)
  apply congruent _ _ _ _ _ _ translate
  intro s x
  exact (unroll_gap b v row (f x) (c s) (c' s) (lettersAt s xs)).symm

theorem internal_empty (h : Law H) (δ : ℝ) (u v row : G) (a b : H→G) (sg : Bool)
    (small : Atom h δ (a⁻¹*b)) : Atom h δ (fun s => connector u row v (a s) (b s) sg (!sg) []) := by
  have bound := fixed_conjugate h δ (rightPart sg u v) small
  intro g
  have key : (fun s => connector u row v (a s) (b s) sg (!sg) []) = conjugate (fixed (rightPart sg u v)) (a⁻¹*b) := by
    funext s
    rw [immediate_switch]
    rfl
  rw [key]; exact bound g

def initialSlots (xs : List (Letter (H→G))) (c : H→G) (b : Bool) := xs++if b then [(c,true)] else []

theorem central_nonempty (e : T→G) (h : Law H) (p : Law X) (f : X→G) (d n : Nat) (δ η : ℝ)
    (b : Bool) (v row : G) (left c : H→G) (xs : List (Letter (H→G))) (hn : initialSlots xs c b≠[])
    (len : (initialSlots xs c b).length≤d) (V : Radius e n v) (Hrow : Radius e n row)
    (sizes : ∀z∈initialSlots xs c b,Uniform e (n+n) z.1) (small : ∀z∈deltas (initialSlots xs c b),Atom h δ z.2)
    (ih : Oracle e h p f d ((5*d+4)*(n+n)) δ η) :
    ConditionalAtomBound h p (fun s x => (left s)⁻¹*central row (f x) v (c s) b (lettersAt s xs)) η := by
  have core := inner e h p f d (n+n) δ η 1 (row*v) (initialSlots xs c b) hn len
    ((Radius.one e).mono (Nat.zero_le _)) (Hrow.mul V) sizes small ih
  have shift := random_translate h p _ η core (fun s => (left s)⁻¹*v) (fun s => if b then c s*(row*v)⁻¹ else c s*v⁻¹)
  apply congruent _ _ _ _ _ _ shift
  intro s x
  rw [unroll_central]
  cases b <;> simp [initialSlots,lettersAt,mul_assoc]

theorem central_exception (h : Law H) (p : Law X) (f : X→G) (c left : H→G) (δ : ℝ)
    (est : Estimate h p f (.step true c (.end_ false)) δ) (row u : G) :
    ConditionalAtomBound h p (fun s x => (left s)⁻¹*central row u (f x) (c s) false []) δ := by
  have shift := random_translate h p _ δ est (fun s => (left s)⁻¹) (fun _ => 1)
  simpa [central_empty_negative,conjugate,run,point,signed] using shift

#print axioms internal_nonempty
#print axioms central_nonempty
#print axioms central_exception
end WellNestedWordProblem.Exchange.MiddleCoefficients
