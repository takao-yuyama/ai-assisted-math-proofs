import WNGeometryDualMedian
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A wall separating a nearest point of a quasiconvex set from a
point of its halfspace hull separates that nearest point from a
median in its bounded ball. A finite ball therefore bounds the
distance of every such hull point, even without a dimension bound. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.Walls
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}
abbrev V (seeds:List (Set G)) := Orientation seeds

def contains (Y:Set (V seeds)) (v:V seeds) : Prop := ∀U∈v.chosen,∃y∈Y,U∈y.chosen

def IntervalClose (Y:Set (V seeds)) (D:Nat) : Prop :=
  ∀a∈Y,∀b∈Y,∀u,Between a u b → ∃z∈Y,(dualGraph seeds).Reachable u z ∧ (dualGraph seeds).dist u z≤D

theorem nearest_bound (Y:Set (V seeds)) (D:Nat) (qc:IntervalClose Y D) (v y:V seeds) (hy:y∈Y)
    (hull:contains Y v) (reach:(dualGraph seeds).Reachable y v)
    (conn:∀z∈Y,(dualGraph seeds).Reachable y z)
    (minim:∀z∈Y,(dualGraph seeds).dist v y≤(dualGraph seeds).dist v z)
    (B:Finset (V seeds)) (ball:∀t,(dualGraph seeds).Reachable y t→(dualGraph seeds).dist y t≤D→t∈B) :
    (dualGraph seeds).dist v y≤B.card*D := by
  classical
  let X:=dualGraph seeds
  let F:=B.filter (fun u=>X.Reachable y u ∧ X.dist y u≤D)
  have near (u:F) : X.Reachable y u.val ∧ X.dist y u.val≤D:=(Finset.mem_filter.mp u.property).2
  let row (u:F):=((walk_bound (near u).1.symm.some).1).toFinset
  have size (u:F) : (row u).card≤D := by
    have e:=distance_eq_walls u.val y (walk_bound (near u).1.symm.some).1
    rw [Set.ncard_eq_toFinset_card _ (walk_bound (near u).1.symm.some).1] at e
    exact e ▸ ((X.dist_comm (u:=u.val) (v:=y)).le.trans (near u).2)
  let A:=(walk_bound reach.symm.some).1.toFinset
  have sub:A⊆Finset.univ.biUnion row:=by
    intro U hu
    have sep:U∈v.chosen ∧ U∉y.chosen:=(walk_bound reach.symm.some).1.mem_toFinset.mp hu
    obtain ⟨z,hz,uz⟩:=hull U sep.1
    obtain ⟨u,⟨left,mid,right⟩,_⟩:=median y z v (conn z hz) ((conn z hz).symm.trans reach)
    obtain ⟨b,hb,rb,close⟩:=qc y hy z hz u left
    have bound:X.dist y u≤D:=by
      have tri:=rb.dist_triangle_right v
      have min_:=minim b hb
      have along:=right.2.2
      have symm:=X.dist_comm (u:=u) (v:=y)
      change X.dist v b≤X.dist v u+X.dist u b at tri
      change X.dist v u+X.dist u y=X.dist v y at along
      change X.dist u b≤D at close
      change X.dist v y≤X.dist v b at min_
      omega
    let slot:F:=⟨u,Finset.mem_filter.mpr ⟨ball u left.1 bound,left.1,bound⟩⟩
    exact Finset.mem_biUnion.mpr ⟨slot,Finset.mem_univ _,(walk_bound (near slot).1.symm.some).1.mem_toFinset.mpr ⟨common_of_between mid ⟨uz,sep.1⟩,sep.2⟩⟩
  have card:A.card≤B.card*D:=calc
    _≤(Finset.univ.biUnion row).card:=Finset.card_le_card sub
    _≤∑u:F,(row u).card:=Finset.card_biUnion_le
    _≤∑_:F,D:=Finset.sum_le_sum (fun u _=>size u)
    _≤_:=by simpa using Nat.mul_le_mul_right D (Finset.card_le_card (Finset.filter_subset _ B))
  have dy:=distance_eq_walls v y (walk_bound reach.symm.some).1
  rw [Set.ncard_eq_toFinset_card _ (walk_bound reach.symm.some).1] at dy
  exact dy.trans_le card

#print axioms nearest_bound
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

