import WNGeometryRecenterPair
import WNGeometrySubgroupVisual
import WNGeometryQuasiconvexGenerators
import WNGeometryQuasiconvexTransport
import WNGeometryFiberLimitSets

/-! Finite families of separated translates of a fibre give uniform
tracking of its rays. The radius is the largest length of finitely many
representatives, and works for every ray and every depth. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)

local notation "Y" => Boundary (wordDistance m) (1 : G)
local notation "β" => boundaryAction m C hyp

section InvariantSet

/-- Uniform tracking of every ray in a nondegenerate invariant boundary
set controls all geodesics with endpoints in the subgroup. -/
theorem quasiconvex_of_invariant_ray_tracking (H : Subgroup G) {F : Set Y}
    (large : F.Nontrivial) (stable : ∀ g ∈ H, ∀ x ∈ F, β g x ∈ F)
    (B : ℕ) (track : ∀ x ∈ F, ∀ n : ℕ, ∃ h ∈ H, (wordDistance m).d ((repr x).pt n) h ≤ B) :
    ∃ Q, IsQuasiconvex m H Q := by
  obtain ⟨r, rF, s, sF, distinct⟩ := large
  obtain ⟨L, visual⟩ := two_visual m C hyp r s distinct
  let O := wordDistance m
  have atUnit (a : Arc O) (start : a.first = 1) (finish : a.last ∈ H)
      (i : ℕ) (hi : i ≤ a.n) : ∃ h ∈ H, O.d (a.v i) h ≤ 2*C+B+L := by
    obtain ⟨x, hx, near⟩ := visual a.last
    have xF : x ∈ F := (show x = r ∨ x = s from hx).elim (fun e => e.symm ▸ rF) (fun e => e.symm ▸ sF)
    have endLength : O.d 1 a.last = a.n := by rw [← start, a.endpoints]
    let b := (repr (β a.last x)).seg a.n
    have same : a.first = b.first := start.trans (repr (β a.last x)).start.symm
    have nearEnd : O.d a.last b.last ≤ L := by
      rw [endLength] at near
      exact near
    by_cases early : 2*i+O.d a.last b.last ≤ a.n+a.n
    · have d : O.d (a.v i) (b.v i) ≤ 2*C := fellow hyp a b same i hi hi early
      obtain ⟨h, hh, within⟩ := track (β a.last x) (stable a.last finish x xF) i
      change O.d (b.v i) h ≤ B at within
      exact ⟨h, hh, (O.triangle _ (b.v i) _).trans (by omega)⟩
    · refine ⟨a.last, finish, ?_⟩
      rw [a.to_last i hi]
      omega
  refine ⟨2*C+B+L, fun a ha hb i hi => ?_⟩
  let t := a.first
  let b := translateArc m t⁻¹ a
  have base : b.first = 1 := inv_mul_cancel t
  have last : b.last ∈ H := H.mul_mem (H.inv_mem ha) hb
  obtain ⟨h, hh, near⟩ := atUnit b base last i hi
  have eq := translated m t (t⁻¹*a.v i) h
  change O.d (t⁻¹*a.v i) h ≤ _ at near
  refine ⟨t*h, H.mul_mem ha hh, ?_⟩
  simpa only [mul_inv_cancel_left] using (eq.trans_le near)

end InvariantSet

section Fibres

variable {Z : Type} [TopologicalSpace Z] (α : G →* Z ≃ₜ Z)
variable (q : Boundary (wordDistance m) (1 : G) → Z)
variable (equivariant : ∀ g x, q (boundaryAction m C hyp g x) = α g (q x))

/-- The translates of the given fibre having a pair separated at the
specified visual depth. We identify a fibre by its point in the quotient. -/
def separatedFiberOrbit (z : Z) (L : ℕ) : Set Z :=
  {w | w ∈ range (fun g : G => α g z) ∧
    ∃ x y, q x = w ∧ q y = w ∧ ¬ Close x y L}

include equivariant in
theorem translates_separated_along_fiber_rays {z : Z}
    (large : (q ⁻¹' {z}).Nontrivial) :
    ∃ L, ∀ x ∈ q ⁻¹' {z}, ∀ n : ℕ,
      α ((repr x).pt n)⁻¹ z ∈ separatedFiberOrbit m α q z L := by
  obtain ⟨r, rF, s, sF, distinct⟩ := large
  obtain ⟨k, separates⟩ := two_separate m C hyp r s distinct
  refine ⟨k+4*C+1, fun x hx n => ?_⟩
  let t := (repr x).pt n
  have primary : q (β t⁻¹ x) = α t⁻¹ z := (equivariant _ _).trans (congrArg (α t⁻¹) hx)
  have witness (y : Y) (hy : q y = z) (far : ¬ Close x y k) :
      α t⁻¹ z ∈ separatedFiberOrbit m α q z (k+4*C+1) := by
    refine ⟨⟨t⁻¹, rfl⟩, β t⁻¹ x, β t⁻¹ y, primary, (equivariant _ _).trans (congrArg (α t⁻¹) hy), ?_⟩
    have aligned : (wordDistance m).d ((repr x).pt n) t ≤ 0 := by
      change (wordDistance m).d t t ≤ 0
      rw [(wordDistance m).refl]
    simpa only [zero_add] using recentered_separation m C hyp k 0 far n t aligned
  exact (separates x).elim (witness r rF) (witness s sF)

/-- The required finiteness need only hold for the fibre translates
actually obtained by recentering at vertices on its based rays. -/
theorem uniform_tracking_of_finite_ray_recentering {z : Z} (S : Set Z) (finite : S.Finite)
    (ray : ∀ x ∈ q ⁻¹' {z}, ∀ n : ℕ, α ((repr x).pt n)⁻¹ z ∈ S) :
    ∃ B : ℕ, ∀ x ∈ q ⁻¹' {z}, ∀ n : ℕ, ∃ h ∈ fiberStabilizer α z,
      (wordDistance m).d ((repr x).pt n) h ≤ B := by
  classical
  let V := S ∩ range (fun g : G => α g z)
  let O := wordDistance m
  have vfinite : V.Finite := finite.subset inter_subset_left
  have listed (w : V) : ∃ g : G, α g z = w.val := w.property.2
  choose representative rep_eq using listed
  let _ : Finite V := vfinite.to_subtype
  obtain ⟨B, bound⟩ := (Set.finite_range (fun w : V => O.d 1 (representative w))).bddAbove
  refine ⟨B, fun x hx n => ?_⟩
  let t := (repr x).pt n
  let w : V := ⟨α t⁻¹ z, ray x hx n, ⟨t⁻¹,rfl⟩⟩
  let g := representative w
  have g_eq : α g z = α t⁻¹ z := rep_eq w
  have fixes : (t*g) ∈ fiberStabilizer α z := by
    change α (t*g) z = z
    rw [map_mul, Homeomorph.mul_apply, g_eq, ← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one, Homeomorph.one_apply]
  refine ⟨t*g, fixes, ?_⟩
  have geom : O.d t (t*g) = O.d 1 g := by simpa only [mul_one] using translated m t 1 g
  rw [geom]
  exact bound ⟨w,rfl⟩

include equivariant in
theorem fiber_fg_of_finite_ray_recentering {z : Z} (large : (q ⁻¹' {z}).Nontrivial)
    (S : Set Z) (finite : S.Finite)
    (ray : ∀ x ∈ q ⁻¹' {z}, ∀ n : ℕ, α ((repr x).pt n)⁻¹ z ∈ S) :
    (fiberStabilizer α z).FG := by
  let H := fiberStabilizer α z
  obtain ⟨B, tracking⟩ := uniform_tracking_of_finite_ray_recentering m α q S finite ray
  have invariant (g : G) (hg : g ∈ H) (x : Y) (hx : x ∈ q ⁻¹' {z}) : β g x ∈ q ⁻¹' {z} :=
    (equivariant g x).trans ((congrArg (α g) hx).trans hg)
  obtain ⟨Q, qc⟩ := quasiconvex_of_invariant_ray_tracking m C hyp H large invariant B tracking
  exact Quasiconvex.finite_generators m H Q qc

include equivariant in
theorem exists_depth_fiber_fg_of_finite_separated_orbit {z : Z} (large : (q ⁻¹' {z}).Nontrivial) :
    ∃ L, (separatedFiberOrbit m α q z L).Finite → (fiberStabilizer α z).FG := by
  obtain ⟨L, rays⟩ := translates_separated_along_fiber_rays m C hyp α q equivariant large
  exact ⟨L, fun finite => fiber_fg_of_finite_ray_recentering m C hyp α q equivariant large _ finite rays⟩

#print axioms quasiconvex_of_invariant_ray_tracking
#print axioms translates_separated_along_fiber_rays
#print axioms uniform_tracking_of_finite_ray_recentering
#print axioms fiber_fg_of_finite_ray_recentering
#print axioms exists_depth_fiber_fg_of_finite_separated_orbit

end Fibres

end WellNestedWordProblem.Geometry.RayBoundary
