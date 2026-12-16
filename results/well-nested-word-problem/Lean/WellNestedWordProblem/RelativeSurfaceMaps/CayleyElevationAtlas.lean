import WellNestedWordProblem.RelativeSurfaceMaps.CyclicTracks
import WellNestedWordProblem.RelativeSurfaceMaps.ElevationOverlap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
variable {X B I:Type} [DecidableEq X] (H:Subgroup (FreeGroup X))

/-- Coordinates of the actual intersections of a subgroup with a
fixed finite list of conjugacy classes of maximal infinite cyclic
groups. The chosen cyclic word may use any cyclic starting point;
its return generator is taken in the positive direction of that word. -/
structure Roots (H:Subgroup (FreeGroup X)) (B I:Type) where
  word:B→List (X×Bool)
  positive:∀b,0<(word b).length
  reduced:∀b,FreeGroup.IsCyclicallyReduced (word b)
  root:I→B
  base:I→FreeGroup X
  degree:I→ℕ
  positiveDegree:∀i,0<degree i
  shift:I→H
  reads:∀i,(shift i:FreeGroup X)=base i*(FreeGroup.mk (word (root i)))^(degree i)*(base i)⁻¹
  separate:∀i j (h:H) (n m:ℤ),n≠0→m≠0→h*shift i^n*h⁻¹=shift j^m→i=j ∧ h∈Subgroup.zpowers (shift j)

namespace Roots
variable {H} (A:Roots H B I)
noncomputable def line (i:I):Track (FreeGroup X) where
  at_ z:=A.base i*Cyclic.vertex (A.word (A.root i)) z
  step:=(Cyclic.track (A.word (A.root i))).step
  move z:=by rw [mul_assoc];exact congrArg (A.base i*·) ((Cyclic.track (A.word (A.root i))).move z)

noncomputable def elevations:Elevations H I where
  line:=A.line
  simple i:=fun x y eq=>Cyclic.simple _ (A.reduced _) (A.positive _) (mul_left_cancel eq)
  span i:=A.degree i*(A.word (A.root i)).length
  positive i:=Nat.mul_pos (A.positiveDegree i) (A.positive _)
  shift:=A.shift
  advance i k:=by
    change A.base i*Cyclic.vertex _ (k+(A.degree i*(A.word (A.root i)).length:ℕ))=(A.shift i:FreeGroup X)*(A.base i*Cyclic.vertex _ k)
    rw [Nat.cast_mul,Cyclic.shift _ (A.positive _),zpow_natCast,A.reads]
    group
  separate:=A.separate

noncomputable def commonLength [Fintype B]:=∏b,(A.word b).length
omit [DecidableEq X] in
theorem length_pos [Fintype B]:0<A.commonLength:=Finset.prod_pos (fun b _=>A.positive b)
theorem common_period [Fintype B] (i:I):Function.Periodic (A.elevations.line i).step (A.commonLength:ℤ):=by
  classical
  have d:(A.word (A.root i)).length∣A.commonLength:=Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  obtain ⟨k,mult⟩:=d
  rw [mult,Nat.cast_mul,mul_comm]
  exact (Cyclic.period _ (A.positive _)).nat_mul k

theorem unique_elevation [Fintype B] (p q:A.elevations.Visit) (h:H) (start:(h:FreeGroup X)*A.elevations.location p=A.elevations.location q)
    (match_:∀k:Fin A.commonLength,(A.elevations.viewed p).step k.val=(A.elevations.viewed q).step k.val):
    p=q ∧ h=1:=
  A.elevations.visit_unique A.commonLength A.length_pos A.common_period p q h start match_
#print axioms unique_elevation
end Roots
end WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
