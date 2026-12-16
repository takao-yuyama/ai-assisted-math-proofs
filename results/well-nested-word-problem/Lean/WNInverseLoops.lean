import WNIntegralPowerEquations
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod

/-! Inverse and arbitrary products of loop labels preserve the equational
closure of coefficient tuples as soon as positive loops preserve it. -/
namespace WellNestedWordProblem.InverseLoops
open WellNestedWordProblem.PathEquations WellNestedWordProblem.IntegralPowerEquations
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {I G T : Type} [Group G]

def act (u : I→G×G) (x : I→G) : I→G := fun i => (u i).1*x i*(u i).2⁻¹

@[simp] theorem act_one (x : I→G) : act (1 : I→G×G) x=x := by
  funext i
  simp [act]

theorem act_mul (a b : I→G×G) (x : I→G) : act (a*b) x=act a (act b x) := by
  funext i
  simp [act,mul_assoc]

private def powered (u : I→G×G) (x : I→G) (i : I) : Expr G G :=
  .mul (.mul (.var (u i).1) (.const (x i))) (.inv (.var (u i).2))

theorem powered_value (u : I→G×G) (x : I→G) (p : Expr G I) (z : ℤ) :
    value (p.bind (powered u x)) z=p.eval (act (u^z) x) := by
  rw [value,Expr.eval_bind]
  congr 1

theorem integral_orbit (tf : WNPlane.TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (u : I→G×G) (x : I→G) {S : Set (I→G)} (K : ℕ)
    (positive : ∀ n : ℕ,K ≤ n → act (u^n) x∈Closure S) (z : ℤ) :
    act (u^z) x∈Closure S := by
  intro p hp
  rw [←powered_value]
  apply word_problem_extension tf m wp _ K _ z
  intro n above
  rw [powered_value,zpow_natCast]
  exact positive n above p hp

private def stabilizer (S : Set (I→G)) : Subgroup (I→G×G) where
  carrier := {u | ∀ x, x∈S ↔ act u x∈S}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [act_mul]
    exact (hb x).trans (ha _)
  inv_mem' := by
    intro a ha x
    have e := (ha (act a⁻¹ x)).symm
    simpa [←act_mul] using e

theorem loop_group (tf : WNPlane.TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (edges : Set (I→G×G)) (S : Set (I→G))
    (real : ∀ u∈edges,∀ x∈S,act u x∈S) :
    ∀ u∈Subgroup.closure edges,∀ x,x∈Closure S ↔ act u x∈Closure S := by
  have maps (u : I→G×G) (hu : u∈edges) (x : I→G) (hx : x∈Closure S) :
      act u x∈Closure S := by
    let P (i : I) : Expr G I := .mul (.mul (.const (u i).1) (.var i)) (.const (u i).2⁻¹)
    exact map_closure P (fun y h => real u hu y h) hx
  have gen : edges⊆stabilizer (Closure S) := by
    intro u hu x
    constructor
    · exact maps u hu x
    · intro h
      let y := act u x
      have hn (n : ℕ) : act (u^n) y∈Closure S := by
        induction n with
        | zero => simpa using h
        | succ n ih =>
          rw [pow_succ',act_mul]
          exact maps u hu _ ih
      have neg := integral_orbit tf m wp u y 0 (fun n _ => hn n) (-1)
      simpa [y,←act_mul] using neg
  exact fun u hu => (Subgroup.closure_le _).mpr gen hu

#print axioms loop_group
end WellNestedWordProblem.InverseLoops
