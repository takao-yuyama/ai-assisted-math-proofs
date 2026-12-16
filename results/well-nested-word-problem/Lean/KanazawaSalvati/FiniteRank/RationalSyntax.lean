import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
/-! Rational affine expressions with pointwise minimum and maximum. -/
namespace WellNestedWordProblem.MCFG.FiniteRank

/-- Expressions used to compare coordinates of a finite observation array. -/
inductive RationalExpr (ι : Type*) where
  | var (i : ι)
  | const (q : ℚ)
  | add (a b : RationalExpr ι)
  | scale (q : ℚ) (a : RationalExpr ι)
  | min (a b : RationalExpr ι)
  | max (a b : RationalExpr ι)
  deriving DecidableEq

namespace RationalExpr

variable {ι κ K : Type*}

/-- Evaluation over an ordered field, in particular over the rationals or reals. -/
def eval [Field K] [LinearOrder K] (x : ι → K) : RationalExpr ι → K
  | .var i => x i
  | .const q => q
  | .add a b => eval x a + eval x b
  | .scale q a => q * eval x a
  | .min a b => Min.min (eval x a) (eval x b)
  | .max a b => Max.max (eval x a) (eval x b)

/-- Substitute an expression for each free variable. -/
def subst (f : ι → RationalExpr κ) : RationalExpr ι → RationalExpr κ
  | .var i => f i
  | .const q => .const q
  | .add a b => .add (subst f a) (subst f b)
  | .scale q a => .scale q (subst f a)
  | .min a b => .min (subst f a) (subst f b)
  | .max a b => .max (subst f a) (subst f b)

@[simp] theorem eval_subst [Field K] [LinearOrder K] (x : κ → K)
    (f : ι → RationalExpr κ) (e : RationalExpr ι) :
    eval x (subst f e) = eval (fun i => eval x (f i)) e := by
  induction e <;> simp_all [subst,eval]

/-- Change the index type of the endpoint variables. -/
def rename (f : ι → κ) : RationalExpr ι → RationalExpr κ := subst (fun i => .var (f i))

@[simp] theorem eval_rename [Field K] [LinearOrder K] (x : κ → K) (f : ι → κ) (e : RationalExpr ι) :
    eval x (rename f e) = eval (x ∘ f) e := eval_subst x _ e

@[simp] theorem eval_cast (x : ι → ℚ) (e : RationalExpr ι) :
    eval (fun i => (x i:ℝ)) e = ((eval x e : ℚ):ℝ) := by induction e <;> simp_all [eval]

/-- A finite conjunction of weak comparisons. -/
def Satisfied [Field K] [LinearOrder K] (cs : List (RationalExpr ι × RationalExpr ι))
    (x : ι → K) : Prop := ∀ p ∈ cs, eval x p.1 ≤ eval x p.2

end RationalExpr
end WellNestedWordProblem.MCFG.FiniteRank
