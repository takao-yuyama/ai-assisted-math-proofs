import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Commute.Basic

/-! A group acting on a set acts on its free group by permuting
the basis. Equivariant maps induce homomorphisms of these semidirect
products; if the acting group is finite the free subgroup has finite
index. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Artin
variable {B D X Y:Type} [Group B] [Group D] [MulAction B X] [MulAction D Y]

def action (B X:Type) [Group B] [MulAction B X] : B→*MulAut (FreeGroup X) where
  toFun g:=FreeGroup.freeGroupCongr (MulAction.toPerm g)
  map_one':=by apply MulEquiv.ext; intro w; change FreeGroup.map ((1:B)•·) w=w; simpa using FreeGroup.map.id w
  map_mul' g h:=by
    apply MulEquiv.ext
    intro w
    change FreeGroup.map ((g*h)•·) w=FreeGroup.map (g•·) (FreeGroup.map (h•·) w)
    rw [FreeGroup.map.comp]
    apply congrArg (fun f:X→X=>FreeGroup.map f w)
    exact funext (mul_smul g h)

abbrev Permuted (B X:Type) [Group B] [MulAction B X] := SemidirectProduct (FreeGroup X) B (action B X)

@[simp] theorem action_of (g:B) (x:X) : action B X g (FreeGroup.of x)=FreeGroup.of (g•x) := FreeGroup.map.of

theorem fixes_commute (g:B) (x:X) (fix:g•x=x) :
    Commute (SemidirectProduct.inr (φ:=action B X) g) (SemidirectProduct.inl (φ:=action B X) (FreeGroup.of x)) := by
  apply SemidirectProduct.ext <;> simp [fix]

def permutedMap (f:B→*D) (p:X→Y) (eq:∀(g:B)(x:X),p (g•x)=f g•p x) : Permuted B X→*Permuted D Y :=
  SemidirectProduct.map (FreeGroup.map p) f (by
    intro g
    apply FreeGroup.ext_hom
    intro x
    simp [eq])

end WellNestedWordProblem.MalnormalSpecialQuotients.Artin

