import WNPlaneMapSelection
import Mathlib.GroupTheory.CoprodI
import Mathlib.Algebra.Group.Hom.Instances

/-! The free product of the cyclic formal factors and the character
groups associated to the abelian directions, with its actual evaluation
homomorphisms. The index types need not be finite. -/
namespace WNPlane.EvaluationProduct
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open Monoid.CoprodI
attribute [local instance] WNPlane.projectInstance
variable {F G I J : Type} [Group F] [Group G]

abbrev Z := Multiplicative ℤ
abbrev Character (F : Type) [Group F] := F→*Z

abbrev Factor (F : Type) [Group F] {I J : Type} : I⊕J→Type
  | .inl _ => Z
  | .inr _ => Character F

instance (i : I⊕J) : CommGroup (Factor F i) := by cases i with
  | inl => exact inferInstanceAs (CommGroup Z)
  | inr => exact inferInstanceAs (CommGroup (Character F))

abbrev Product (F I J : Type) [Group F] := Monoid.CoprodI (Factor F (I:=I) (J:=J))
abbrev Letter (F I J : Type) [Group F] := (i:I⊕J) × Factor F i

def evaluateLetter (f : I→F→*G) (a : J→G) (x : F) : (i : I⊕J)→Factor F i→*G
  | .inl i => {toFun:=fun (k:Z) => f i x^k.toAdd, map_one':=zpow_zero _, map_mul':=fun k l => zpow_add _ k.toAdd l.toAdd}
  | .inr j => {toFun:=fun (q:Character F) => a j^(q x).toAdd, map_one':=zpow_zero _, map_mul':=fun q r => zpow_add _ (q x).toAdd (r x).toAdd}

def evaluate (f : I→F→*G) (a : J→G) (x : F) : Product F I J→*G := lift (evaluateLetter f a x)
def atPoint (f : I→F→*G) (a : J→G) (x : F) (s : Letter F I J) := evaluateLetter f a x s.1 s.2

theorem evaluation_prod (f : I→F→*G) (a : J→G) (x : F) (w : Word (Factor F (I:=I) (J:=J))) :
    evaluate f a x w.prod=(w.toList.map (atPoint f a x)).prod := by
  simp only [Word.prod,map_list_prod,List.map_map,evaluate,lift_of,Function.comp_def]
  rfl

theorem at_power (f : I→F→*G) (a : J→G) (x:F) (n:ℕ) (s : Letter F I J) :
    atPoint f a (x^n) s=atPoint f a x s ^ n := by
  obtain ⟨i,t⟩ := s
  cases i with
  | inl i =>
    change Z at t
    change f i (x^n)^Multiplicative.toAdd t=(f i x^Multiplicative.toAdd t)^n
    rw [map_pow,←zpow_natCast,←zpow_mul,←zpow_natCast,←zpow_mul,mul_comm]
  | inr j =>
    change Character F at t
    change a j^(t (x^n)).toAdd=(a j^(t x).toAdd)^n
    rw [map_pow,←zpow_natCast (a j^(t x).toAdd) n,←zpow_mul]
    congr 1
    change n • (t x).toAdd= (t x).toAdd * n
    simp [mul_comm]

theorem evaluation_power (f : I→F→*G) (a : J→G) (x:F) (n:ℕ) (w : Word (Factor F (I:=I) (J:=J))) :
    evaluate f a (x^n) w.prod=ShortCoset.pure (w.toList.map (atPoint f a x)) n := by
  rw [evaluation_prod,ShortCoset.pure_product,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  exact fun s _ => at_power f a x n s

def nonabelian : Letter F I J→Option I
  | ⟨.inl i,_⟩ => some i
  | ⟨.inr _,_⟩ => none

def axis : Letter F I J→Option J
  | ⟨.inl _,_⟩ => none
  | ⟨.inr j,_⟩ => some j

def character : Letter F I J→Option (Character F)
  | ⟨.inl _,_⟩ => none
  | ⟨.inr _,q⟩ => some q

def rational (q : Character F) : F→*Multiplicative ℚ where
  toFun x := .ofAdd ((q x).toAdd : ℚ)
  map_one' := by change _=Multiplicative.ofAdd 0; rw [map_one]; rfl
  map_mul' u v := by
    change Multiplicative.ofAdd (((q (u*v)).toAdd : ℤ) : ℚ)=Multiplicative.ofAdd ((_ :ℚ)+_)
    rw [map_mul]; change Multiplicative.ofAdd (((q u).toAdd+(q v).toAdd :ℤ):ℚ)=_; rw [Int.cast_add]; rfl

#print axioms evaluation_power
end WNPlane.EvaluationProduct
