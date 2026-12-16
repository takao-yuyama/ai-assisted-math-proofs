import WNGeometryFiberLimitSets

/-! Nonzero powers of a conjugate of each original direction either
all belong to a nondegenerate fibre stabilizer or all miss it. The
target of the positive pole decides which alternative holds. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp
variable {Z:Type} [TopologicalSpace Z] [T1Space Z]
variable (α:G→*Z≃ₜZ) (q:Boundary (wordDistance m) (1:G)→Z) (cont:Continuous q)
  (equiv:∀g x,q (boundaryAction m C hyp g x)=α g (q x))

include C hyp cont equiv

theorem fiber_direction_iff (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (onto:Function.Surjective q) {z:Z} (large:(q ⁻¹' {z}).Nontrivial)
    {d:G} (di:Function.Injective (fun k:ℤ=>d^k)) {r:Y} (pos:Shadows m (repr r) (fun n=>d^n))
    (g:G) {n:ℤ} (nz:n≠0):g*d^n*g⁻¹∈fiberStabilizer α z ↔ α g (q r)=z:=by
  let w:=α g⁻¹ z
  have gz:α g w=z:=by simp [w,Homeomorph.inv_apply]
  have non:(q ⁻¹' {w}).Nontrivial:=by
    obtain ⟨x,hx,y,hy,ne⟩:=large
    refine ⟨β g⁻¹ x,?_,β g⁻¹ y,?_,(β g⁻¹).injective.ne ne⟩
    · change q (β g⁻¹ x)=w;rw [equiv,show q x=z from hx]
    · change q (β g⁻¹ y)=w;rw [equiv,show q y=z from hy]
  have fixed:d∈fiberStabilizer α (q r):=(equiv d r).symm.trans (congrArg q (fixed_shadow m C hyp r di pos))
  have atPole:α (d^n) (q r)=q r:=(fiberStabilizer α (q r)).zpow_mem fixed n
  have power:Function.Injective (fun k:ℤ=>(d^n)^k):=by
    intro u v eq
    exact mul_left_cancel₀ nz (di (show d^(n*u)=d^(n*v) by simpa only [zpow_mul] using eq))
  constructor
  · intro mem
    change α (g*d^n*g⁻¹) z=z at mem
    have act:α (d^n) w=w:=by
      apply (α g).injective
      rw [gz]
      simpa only [map_mul,Homeomorph.mul_apply,w] using mem
    have e:w=q r:=by
      by_contra ne
      exact (injective_zpow_iff_not_isOfFinOrder.mp power)
        (two_fixed_fibers_torsion m C hyp α q cont equiv wp onto ne non act atPole)
    exact e ▸ gz
  · intro same
    have e:q r=w:=(α g).injective (same.trans gz.symm)
    change α (g*d^n*g⁻¹) z=z
    rw [map_mul,map_mul,Homeomorph.mul_apply,Homeomorph.mul_apply]
    change α g (α (d^n) w)=z
    rw [←e,atPole];exact same

theorem distinct_fiber_orbits_disjoint_directions
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (onto:Function.Surjective q) {z w:Z} (nz:(q ⁻¹' {z}).Nontrivial) (nw:(q ⁻¹' {w}).Nontrivial)
    (different:∀g:G,α g z≠w) {d:G} (di:Function.Injective (fun k:ℤ=>d^k))
    {r:Y} (pos:Shadows m (repr r) (fun n=>d^n)) {g h:G} {k l:ℤ} (hk:k≠0) (hl:l≠0)
    (first:g*d^k*g⁻¹∈fiberStabilizer α z):h*d^l*h⁻¹∉fiberStabilizer α w:=by
  intro second
  have a:α g (q r)=z:=(fiber_direction_iff m C hyp α q cont equiv wp onto nz di pos g hk).mp first
  have b:α h (q r)=w:=(fiber_direction_iff m C hyp α q cont equiv wp onto nw di pos h hl).mp second
  apply different (h*g⁻¹)
  rw [←a,map_mul,Homeomorph.mul_apply,map_inv,Homeomorph.inv_apply,Homeomorph.symm_apply_apply,b]

#print axioms fiber_direction_iff
#print axioms distinct_fiber_orbits_disjoint_directions
end WellNestedWordProblem.Geometry.RayBoundary
