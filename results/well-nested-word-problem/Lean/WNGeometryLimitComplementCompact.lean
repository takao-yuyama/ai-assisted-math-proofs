import WNGeometryQuasiconvexLimitSet
import Mathlib.Order.Filter.Finite

/-! A quasiconvex subgroup acts cocompactly on the complement of
its ordinary boundary limit set. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set Filter Topology WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1 : G)
local notation "β" => boundaryAction m C hyp

include hyp in
private theorem finite_possible_projection (H : Subgroup G) (Q : ℕ)
    (convex : IsQuasiconvex m H Q) {x : Y} (outside : x ∉ limitSet m H) :
    {h : G | h ∈ H ∧ ∃ n : ℕ, (wordDistance m).d h ((repr x).pt n) ≤ n}.Finite := by
  classical
  let O := wordDistance m
  let r := repr x
  let S := {h : G | h ∈ H ∧ ∃ n : ℕ, O.d h (r.pt n) ≤ n}
  change S.Finite
  by_contra notFinite
  apply outside
  refine ⟨2*C+Q, fun j => ?_⟩
  have unbounded : ∃ h ∈ S, 2*j ≤ O.d 1 h := by
    by_contra! bounded
    apply notFinite
    exact ((MullerSchupp.Treewidth.finiteBall m 1 (2*j)).toFinset.finite_toSet).subset
      (fun h hh => List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ _ (bounded h hh).le))
  obtain ⟨h, ⟨hH,n,hn⟩, long⟩ := unbounded
  have triangle := O.triangle 1 (r.pt n) h
  rw [r.rad, O.symm (r.pt n) h] at triangle
  have jn : j ≤ n := by omega
  obtain ⟨a, first, last, len⟩ := OrdinaryHyperbolicity.geodesic m 1 h
  change a.n = O.d 1 h at len
  have ja : j ≤ a.n := by rw [len]; omega
  have early : 2*j+O.d (r.pt n) (a.v a.n) ≤ n+a.n := by
    change a.v a.n=h at last
    rw [last, len, O.symm (r.pt n) h]
    omega
  have near := fellow hyp (r.seg n) a (r.start.trans first.symm) j jn ja early
  obtain ⟨u,uH,dist⟩ := convex a (first.symm ▸ H.one_mem) (last.symm ▸ hH) j ja
  exact ⟨u,uH,(O.triangle _ (a.v j) _).trans (Nat.add_le_add near dist)⟩

private theorem closest_subgroup_point (H : Subgroup G) (x : G) :
    ∃ h ∈ H, ∀ v ∈ H, (wordDistance m).d h x ≤ (wordDistance m).d v x := by
  classical
  have existsDistance : ∃ n : ℕ, ∃ h ∈ H, (wordDistance m).d h x = n :=
    ⟨_,1,H.one_mem,rfl⟩
  obtain ⟨h,hH,eq⟩ := Nat.find_spec existsDistance
  refine ⟨h,hH,fun v vH => ?_⟩
  rw [eq]
  exact Nat.find_min' existsDistance ⟨v,vH,rfl⟩

include hyp in
theorem compact_domain_outside_quasiconvex_limit (H : Subgroup G) (Q : ℕ)
    (convex : IsQuasiconvex m H Q) :
    ∃ K : Set Y, IsCompact K ∧ K ⊆ (limitSet m H)ᶜ ∧
      ∀ x ∉ limitSet m H, ∃ g ∈ H, β g x ∈ K := by
  classical
  let _ : CompactSpace Y := compact_boundary m C hyp
  let O := wordDistance m
  let B := Q+4*C
  let R := B+2*C+1
  let U (p : limitSet m H) := interior {x : Y | Close p.val x R}
  let K := (⋃ p, U p)ᶜ
  have opened : IsOpen (⋃ p, U p) := isOpen_iUnion (fun _ => isOpen_interior)
  refine ⟨K,opened.isClosed_compl.isCompact, ?_, ?_⟩
  · intro x xK xLim
    have near : x ∈ U ⟨x,xLim⟩ := mem_interior_iff_mem_nhds.mpr (cone_nhds C hyp x R)
    exact xK (mem_iUnion.mpr ⟨⟨x,xLim⟩,near⟩)
  · intro x xOut
    let S := {h : G | h ∈ H ∧ ∃ n : ℕ, O.d h ((repr x).pt n) ≤ n}
    have finite : S.Finite := finite_possible_projection m C hyp H Q convex xOut
    have every (n : ℕ) : ∃ h ∈ S, ∀ k ∈ H, O.d h ((repr x).pt n) ≤ O.d k ((repr x).pt n) := by
      obtain ⟨h,hH,least⟩ := closest_subgroup_point m H ((repr x).pt n)
      have near := least 1 H.one_mem
      rw [(repr x).rad] at near
      exact ⟨h,⟨hH,n,near⟩,least⟩
    obtain ⟨h, hS, frequent⟩ := finite.frequently_exists.mp ((Eventually.of_forall every).frequently (f := atTop))
    let y := β h⁻¹ x
    refine ⟨h⁻¹,H.inv_mem hS.1,?_⟩
    intro belongs
    obtain ⟨p, yp⟩ := mem_iUnion.mp belongs
    have close : Close p.val y R := interior_subset (s := {x : Y | Close p.val x R}) yp
    obtain ⟨T, tracks⟩ := p.property
    obtain ⟨a,aH,near⟩ := uniform_limit_tracking m C hyp H Q convex p.val T
      (fun i => ⟨i,le_rfl,tracks i⟩) R
    change O.d ((repr p.val).pt R) a ≤ 2*C+Q at near
    have synchronized := synchronized C hyp (repr p.val) (repr y) R close
    have approx : O.d ((repr y).pt R) a ≤ B := by
      rw [O.symm] at synchronized
      exact (O.triangle _ ((repr p.val).pt R) _).trans (by dsimp [B]; omega)
    let E := 3*O.d 1 h⁻¹+3*C
    obtain ⟨n,long,projection⟩ := frequently_atTop.mp frequent (R+E)
    let v := h⁻¹*(repr x).pt n
    let yR := (repr y).pt R
    let yn := (repr y).pt n
    change O.d yR a ≤ B at approx
    have yRad : O.d 1 yR = R := (repr y).rad R
    have ynRad : O.d 1 yn = n := (repr y).rad n
    have rayLen : O.d yR yn = n-R := (repr y).iso R n (by omega)
    have moved : O.d yn v ≤ E := moved_track m C hyp h⁻¹ x n
    have magV := O.triangle 1 v yn
    rw [ynRad, O.symm v yn] at magV
    have magA : O.d 1 a ≤ R+B :=
      (O.triangle 1 yR a).trans (yRad ▸ Nat.add_le_add_left approx R)
    have p1 : gp m yR yn = 2*(R : ℤ) := by
      change (O.d 1 yR : ℤ)+O.d 1 yn-O.d yR yn = _
      rw [yRad,ynRad,rayLen]
      omega
    have p2 : 2*(R : ℤ) ≤ gp m yn v := by
      change _ ≤ (O.d 1 yn : ℤ)+O.d 1 v-O.d yn v
      rw [ynRad]
      omega
    have p3 := four m C hyp yR yn v
    have nearV : 2*(R : ℤ)-C ≤ gp m yR v := by
      rw [p1, min_eq_left p2] at p3
      omega
    have nearA : (O.d 1 a : ℤ)+R-B ≤ gp m a yR := by
      change _ ≤ (O.d 1 a : ℤ)+O.d 1 yR-O.d a yR
      rw [yRad, O.symm a yR]
      omega
    have lower : (O.d 1 a : ℤ)+C+1 ≤ min (gp m a yR) (gp m yR v) := by
      have radius : R = B+2*C+1 := rfl
      exact le_min (by omega) (by omega)
    have fixMin : O.d 1 v ≤ O.d a v := by
      have value := projection (h*a) (H.mul_mem hS.1 aH)
      have start : h⁻¹*h=1 := inv_mul_cancel h
      have prod : h⁻¹*(h*a)=a := inv_mul_cancel_left h a
      rw [← translated m h⁻¹ h ((repr x).pt n), ← translated m h⁻¹ (h*a) ((repr x).pt n), start, prod] at value
      exact value
    have upper : gp m a v ≤ O.d 1 a := by
      change (O.d 1 a : ℤ)+O.d 1 v-O.d a v ≤ _
      omega
    have cross := four m C hyp a yR v
    omega

#print axioms compact_domain_outside_quasiconvex_limit

end WellNestedWordProblem.Geometry.RayBoundary
