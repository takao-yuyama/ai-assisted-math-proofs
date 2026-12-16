import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Basic

/-! Group equations with arbitrary coefficients. Polynomial composition of
two coefficient tuples carries their equational closures into the closure
of the set of actual compositions. -/
namespace WellNestedWordProblem.PathEquations
variable {G I J K : Type} [Group G]

inductive Expr (G I : Type)
  | var (i : I)
  | const (g : G)
  | mul (p q : Expr G I)
  | inv (p : Expr G I)

def Expr.eval (x : I→G) : Expr G I→G
  | .var i => x i
  | .const g => g
  | .mul p q => p.eval x*q.eval x
  | .inv p => (p.eval x)⁻¹

def Expr.bind (s : I→Expr G J) : Expr G I→Expr G J
  | .var i => s i
  | .const g => .const g
  | .mul p q => .mul (p.bind s) (q.bind s)
  | .inv p => .inv (p.bind s)

theorem Expr.eval_bind (s : I→Expr G J) (x : J→G) (p : Expr G I) :
    (p.bind s).eval x=p.eval (fun i => (s i).eval x) := by
  induction p with
  | var | const => rfl
  | mul _ _ ih jh => simp [bind,eval,ih,jh]
  | inv _ ih => simp [bind,eval,ih]

def Closure (S : Set (I→G)) : Set (I→G) :=
  {x | ∀ p : Expr G I, (∀ y∈S,p.eval y=1) → p.eval x=1}

theorem subset_closure (S : Set (I→G)) : S⊆Closure S := fun _ hx _ h => h _ hx

theorem closure_mono {S T : Set (I→G)} (sub : S⊆T) : Closure S⊆Closure T :=
  fun _ hx p hp => hx p (fun y hy => hp y (sub hy))

theorem closure_idem (S : Set (I→G)) : Closure (Closure S)=Closure S := by
  apply Set.Subset.antisymm _ (subset_closure _)
  intro x hx p hp
  exact hx p (fun y hy => hy p hp)

theorem map_closure (P : J→Expr G I) {S : Set (I→G)} {T : Set (J→G)}
    (real : ∀ x∈S,(fun j => (P j).eval x)∈T) {x} (hx : x∈Closure S) :
    (fun j => (P j).eval x)∈Closure T := by
  intro p hp
  rw [←Expr.eval_bind]
  exact hx _ (fun y hy => (Expr.eval_bind P y p).trans (hp _ (real y hy)))

theorem binary_closure (P : K→Expr G (I⊕J)) {S : Set (I→G)} {T : Set (J→G)} {U : Set (K→G)}
    (real : ∀ x∈S,∀ y∈T,(fun k => (P k).eval (Sum.elim x y))∈U)
    {x y} (hx : x∈Closure S) (hy : y∈Closure T) :
    (fun k => (P k).eval (Sum.elim x y))∈Closure U := by
  let left (z : J→G) := Sum.elim (Expr.var : I→Expr G I) (fun j => Expr.const (z j))
  let right (z : I→G) := Sum.elim (fun i => Expr.const (z i)) (Expr.var : J→Expr G J)
  have eqL (a : I→G) (b : J→G) (p : Expr G (I⊕J)) :
      (p.bind (left b)).eval a = p.eval (Sum.elim a b) := by
    rw [Expr.eval_bind]; congr 1; funext n; cases n <;> rfl
  have eqR (a : I→G) (b : J→G) (p : Expr G (I⊕J)) :
      (p.bind (right a)).eval b = p.eval (Sum.elim a b) := by
    rw [Expr.eval_bind]; congr 1; funext n; cases n <;> rfl
  have first (b : J→G) (hb : b∈T) : (fun k => (P k).eval (Sum.elim x b))∈Closure U := by
    simpa only [eqL] using map_closure (fun k => (P k).bind (left b))
      (fun a ha => by simpa only [eqL] using real a ha b hb) hx
  rw [←closure_idem U]
  simpa only [eqR] using map_closure (fun k => (P k).bind (right x))
    (fun b hb => by simpa only [eqR] using first b hb) hy

#print axioms binary_closure
end WellNestedWordProblem.PathEquations
