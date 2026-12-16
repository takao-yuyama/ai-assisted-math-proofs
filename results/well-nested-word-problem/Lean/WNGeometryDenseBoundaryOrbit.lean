import WNGeometryCutPush
import WNGeometryDensePoles

/-! A one-ended group and three distinct actual boundary points yield
an infinite orbit visiting every nonempty open region infinitely often.
For the application to a hypothetical global cut we extract a
loxodromic axis from that very cut. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X H:Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]

theorem dense_open_visits (v:H→X) (dense:Dense (range v)) (U:Set X) (op:IsOpen U) (non:U.Nonempty)
    (proper:U≠univ): (v ⁻¹' U).Infinite:=by
  intro finite
  have inf:U.Infinite:=by
    intro fin
    exact proper ((isClopen_iff.mp ⟨fin.isClosed,op⟩).resolve_left non.ne_empty)
  let B:=v '' (v ⁻¹' U)
  have bf:B.Finite:=finite.image v
  obtain ⟨w,wu,miss⟩:=inf.exists_notMem_finite bf
  obtain ⟨z,⟨zu,zb⟩,⟨h,rfl⟩⟩:=dense_iff_inter_open.mp dense (U∩Bᶜ) (op.inter bf.isClosed.isOpen_compl) ⟨w,wu,miss⟩
  exact zb (mem_image_of_mem _ zu)

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem dense_orbit_of_axis {h:G} {r s:Y} (hi:Function.Injective (fun z:ℤ=>h^z)) (rs:r≠s)
    (hp:Shadows m (repr r) (fun n=>h^n)) (hn:Shadows m (repr s) (fun n=>h⁻¹^n))
    (w:Y) (wout:w∉({r,s}:Set Y)) (x:Y):Dense (range (fun g:G=>β g x)):=by
  classical
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let M:=range (fun g:G=>β g x)
  have moved:∃g:G,β g x≠x:=by
    by_contra! global
    have whereX:x∈({r,s}:Set Y):=WellNestedWordProblem.Geometry.CyclicWallTree.fixed_power_poles m C hyp hi hp hn 1 (by decide) x (by simpa using global h)
    have fixes (g:G):β g r=r ∧ β g s=s:=by
      have same:=poles_fixed_together m C hyp hi hp hn g
      rcases whereX with eq|eq
      · change x=r at eq;exact ⟨eq ▸ global g,same.mp (eq ▸ global g)⟩
      · change x=s at eq;exact ⟨same.mpr (eq ▸ global g),eq ▸ global g⟩
    have dense:=dense_invariant m C hyp ({r,s}:Set Y) r s rs (by simp) (by simp) (by
      rintro g z (eq|eq)
      · change z=r at eq;rw [eq,(fixes g).1];simp
      · change z=s at eq;rw [eq,(fixes g).2];simp)
    exact wout (show w∈({r,s}:Set Y) from ((((Set.finite_singleton s).insert r).isClosed).closure_eq ▸ dense w))
  obtain ⟨g,hg⟩:=moved
  apply dense_invariant m C hyp M (β g x) x hg (mem_range_self g) ⟨1,by simp⟩
  rintro a z ⟨d,rfl⟩
  exact ⟨a*d,by change β (a*d) x=_;rw [map_mul,Homeomorph.mul_apply]⟩

#print axioms dense_orbit_of_axis
end WellNestedWordProblem.Geometry.RayBoundary
