import WNGeometryAlternatingTurn
import WNGeometryBrokenTracking

/-! Geometric estimates at the midpoint of a long peripheral syllable.
Near a midpoint, two adjacent mixed syllables have a common uniform
cancellation bound independent of their lengths. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore
variable {G T V : Type} [GroupLaw G] {ev : T→G} {D : Distance V}
attribute [local instance] Electric.Combing.toGroup

private theorem change_direction (C K : Nat) (hyp : Rips.FourPoint D C) (o x y a : V)
    (angle : D.d o x+D.d o y≤D.d x y+K)
    (far : D.d x a+K+C<D.d o x+D.d o a) :
    D.d o a+D.d o y≤D.d a y+K+C := by
  have t := hyp o a x y
  omega

/-- The two portions of the same peripheral syllable straighten two
successive mixed links. Here x,y are its endpoints and o its midpoint. -/
theorem relay (C K loss : Nat) (hyp : Rips.FourPoint D C) (o x y a z : V)
    (split : D.d o x+D.d o y≤D.d x y+K)
    (incoming : D.d a x+D.d o x≤D.d o a+loss)
    (outgoing : D.d z y+D.d o y≤D.d o z+loss)
    (left : loss+K+2*C<2*D.d o x) (right : loss+K+2*C<2*D.d o y) :
    D.d o a+D.d o z≤D.d a z+K+2*C := by
  have first := change_direction C K hyp o x y a split (by rw [D.symm x a]; omega)
  have ab : D.d o y+D.d o a≤D.d y a+(K+C) := by rw [D.symm y a]; omega
  have second := change_direction C (K+C) hyp o y a z ab (by rw [D.symm y z]; omega)
  rw [D.symm z a] at second
  omega

/-- Split a peripheral element at a group element of the same subgroup
near the midpoint of an ordinary geodesic. -/
theorem split_long (m : Marking ev) (J : Subgroup G) {Q : Nat} (qc : IsQuasiconvex m J Q)
    (j:G) (hj:j∈J) :
    ∃ u∈J,∃ v∈J,j=u*v ∧
      m.norm.len j/2≤m.norm.len u+Q ∧ m.norm.len j/2≤m.norm.len v+Q ∧
      m.norm.len u+m.norm.len v≤m.norm.len j+2*Q := by
  let D := wordDistance m
  obtain ⟨a,a0,a1,an⟩ := OrdinaryHyperbolicity.geodesic m 1 j
  have len : a.n=m.norm.len j := by
    rw [an]; change m.norm.len ((1:G)⁻¹*j)=m.norm.len j; simp
  let i := a.n/2
  have hi : i≤a.n := Nat.div_le_self ..
  obtain ⟨u,hu,close⟩ := qc a (a0 ▸ J.one_mem) (a1 ▸ hj) i hi
  let v := u⁻¹*j
  have pu := a.from_first i hi
  have pv := a.to_last i hi
  rw [a0] at pu
  rw [a1] at pv
  have un : D.d 1 u=m.norm.len u := by change m.norm.len ((1:G)⁻¹*u)=_; simp
  have vn : D.d u j=m.norm.len v := rfl
  have lo := D.triangle 1 u (a.v i)
  have ro := D.triangle (a.v i) u j
  have up := D.triangle 1 (a.v i) u
  have rp := D.triangle u (a.v i) j
  change D.d (a.v i) u≤Q at close
  change D.d 1 (a.v i)=i at pu
  change D.d (a.v i) j=a.n-i at pv
  rw [D.symm u (a.v i)] at lo rp
  refine ⟨u,hu,v,J.mul_mem (J.inv_mem hu) hj,by dsimp [v]; group,?_⟩
  have idx : i=a.n/2 := rfl
  omega

#print axioms split_long
#print axioms relay
end WellNestedWordProblem.Geometry.Quasiconvex
