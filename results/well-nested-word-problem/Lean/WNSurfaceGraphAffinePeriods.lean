import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-! Two affine eigen-coordinates of a product of adjacent reflections. -/
namespace WellNestedWordProblem.SurfaceGraph.Degree.Spectrum
variable {X F:Type} [Field F]
theorem invariant_pow (p:Equiv.Perm X) (c:X→F) (h:∀x,c (p x)=c x) (n:ℕ) (x:X) : c ((p^n) x)=c x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,h,ih]

theorem affine_pow (p:Equiv.Perm X) (z:F) (u c:X→F) (stable:∀x,c (p x)=c x)
    (step:∀x,u (p x)=z*u x+c x) (n:ℕ) (x:X) :
    (z-1)*u ((p^n) x)+c x=z^n*((z-1)*u x+c x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' p,Equiv.Perm.mul_apply,step,invariant_pow _ _ stable,pow_succ' z]
    calc (z-1)*(z*u ((p^n) x)+c x)+c x=z*((z-1)*u ((p^n) x)+c x) := by ring
         _ = _ := (congrArg (z*·) ih).trans (mul_assoc _ _ _).symm

theorem preserved (p:Equiv.Perm X) {z:F} (ne:z≠1) (u c:X→F) (stable:∀x,c (p x)=c x)
    (step:∀x,u (p x)=z*u x+c x) {n:ℕ} (pow:z^n=1) (x:X) : u ((p^n) x)=u x := by
  have e := affine_pow p z u c stable step n x
  rw [pow,one_mul] at e
  exact mul_left_cancel₀ (sub_ne_zero.mpr ne) (add_right_cancel e)

theorem detects (p:Equiv.Perm X) {z:F} (ne:z≠1) (u c:X→F) (stable:∀x,c (p x)=c x)
    (step:∀x,u (p x)=z*u x+c x) (x:X) (ux:u x=1) (cx:c x=0) {n:ℕ} (pow:p^n=1) : z^n=1 := by
  have e := affine_pow p z u c stable step n x
  rw [pow] at e
  change (z-1)*u x+c x=z^n*((z-1)*u x+c x) at e
  rw [ux,cx,mul_one,add_zero] at e
  exact mul_right_cancel₀ (sub_ne_zero.mpr ne) (e.symm.trans (one_mul _).symm)

def form (z x y:F) := y-(z+1)*x
def bias (z c d:F) := d-(z+1)*(c+d)

theorem pair_step {z:F} (nz:z≠0) (x y c d:F) :
    let h := 2+z+z⁻¹
    let y' := -y+h*x+d
    let x' := -x+y'+c
    form z x' y'=z*form z x y+bias z c d := by
  dsimp [form,bias]
  field_simp; ring

theorem coordinates {z v x x' y y':F} (ne:z≠v) (a:form z x y=form z x' y') (b:form v x y=form v x' y') : x=x' ∧ y=y' := by
  unfold form at a b
  have eq : (z-v)*(x-x')=0 := by linear_combination b-a
  have xx := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne))
  subst x'; exact ⟨rfl,sub_left_inj.mp a⟩
end WellNestedWordProblem.SurfaceGraph.Degree.Spectrum
