import WNGeometryFiberRayTracking
import WNLocallyQuasiconvexGroup

/-! Separated pairs at a fixed visual depth detect quasiconvex
cosets in a fixed Cayley ball. Together with ray recentering this
gives a criterion for finite generation of connected fibre stabilizers. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
open WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)

local notation "Y" => Boundary (wordDistance m) (1 : G)
local notation "β" => boundaryAction m C hyp

include hyp in
private theorem arc_near_base (a : Arc (wordDistance m)) (k : ℕ)
    (product : gp m a.first a.last ≤ 2*(k : ℤ)) :
    ∃ i ≤ a.n, (wordDistance m).d 1 (a.v i) ≤ k+C+1 := by
  let r := (wordDistance m).d 1 a.first
  let s := (wordDistance m).d 1 a.last
  let i := (a.n+r-s)/2
  have first := (wordDistance m).triangle 1 a.last a.first
  have last := (wordDistance m).triangle 1 a.first a.last
  rw [(wordDistance m).symm a.last a.first, a.endpoints] at first
  rw [a.endpoints] at last
  change r ≤ s+a.n at first
  change s ≤ r+a.n at last
  have nearby : r+s ≤ a.n+2*k := by
    change (r : ℤ)+s-(wordDistance m).d a.first a.last ≤ 2*(k : ℤ) at product
    rw [a.endpoints] at product
    omega
  have valid : i ≤ a.n := by dsimp [i]; omega
  refine ⟨i,valid,?_⟩
  have h := hyp 1 (a.v i) a.first a.last
  rw [a.endpoints, a.to_last i valid, a.from_first i valid] at h
  change (wordDistance m).d 1 (a.v i)+a.n ≤ max (r+(a.n-i)) (s+i)+C at h
  have near : max (r+(a.n-i)) (s+i) ≤ a.n+k+1 := by
    apply max_le
    · dsimp [i]; omega
    · dsimp [i]; omega
  omega

include hyp in
/-- A set with quasiconvexity bound Q that tracks two sufficiently
separated rays has a point in a ball of radius independent of the two
tracking bounds. -/
theorem quasiconvex_set_meets_ball_of_separated_rays {S : Set G} (Q k : ℕ)
    (convex : SetConvex (wordDistance m) S Q) {a b : Y} (apart : ¬ Close a b k)
    (A B : ℕ)
    (trackA : ∀ n : ℕ, ∃ u ∈ S, (wordDistance m).d ((repr a).pt n) u ≤ A)
    (trackB : ∀ n : ℕ, ∃ v ∈ S, (wordDistance m).d ((repr b).pt n) v ≤ B) :
    ∃ g ∈ S, (wordDistance m).d 1 g ≤ k+4*C+1+Q := by
  let n := A+B+k+3*C+1
  let p := (repr a).pt n
  let q := (repr b).pt n
  obtain ⟨u, uS, nearU⟩ := trackA n
  obtain ⟨v, vS, nearV⟩ := trackB n
  have short : gp m p q ≤ 2*((k : ℤ)+2*C) := finite_depth m C hyp a b k apart n n
  have longA : 2*((k : ℤ)+3*C) < gp m p u := by
    have self := perturb m p u p A nearU
    rw [Walls.Product.sym m u p] at self
    change (wordDistance m).d 1 p + ((wordDistance m).d 1 p : ℤ) - (wordDistance m).d p p ≤ gp m p u+2*A at self
    have depth : (wordDistance m).d 1 p = n := (repr a).rad n
    rw [(wordDistance m).refl, depth] at self
    dsimp only [n] at self
    omega
  have longB : 2*((k : ℤ)+3*C) < gp m v q := by
    have self := perturb m q v q B nearV
    change (wordDistance m).d 1 q + ((wordDistance m).d 1 q : ℤ) - (wordDistance m).d q q ≤ gp m v q+2*B at self
    have depth : (wordDistance m).d 1 q = n := (repr b).rad n
    rw [(wordDistance m).refl, depth] at self
    dsimp only [n] at self
    omega
  have middle : gp m u v ≤ 2*((k : ℤ)+3*C) := by
    have s₁ := four m C hyp p u v
    have s₂ := four m C hyp p v q
    omega
  obtain ⟨l, hl, hr, _⟩ := OrdinaryHyperbolicity.geodesic m u v
  obtain ⟨i, hi, near⟩ := arc_near_base m C hyp l (k+3*C) (by
    rw [hl, hr]
    exact_mod_cast middle)
  obtain ⟨g, hg, within⟩ := convex l (hl.symm ▸ uS) (hr.symm ▸ vS) i hi
  exact ⟨g, hg, ((wordDistance m).triangle 1 (l.v i) g).trans (by omega)⟩

private theorem tracks_translated_limit (H : Subgroup G) (g : G) {x : Y} (inside : x ∈ limitSet m H) :
    ∃ B : ℕ, ∀ n : ℕ, ∃ u ∈ (g*·) '' (H : Set G),
      (wordDistance m).d ((repr (β g x)).pt n) u ≤ B := by
  obtain ⟨B, track⟩ := inside
  refine ⟨3*(wordDistance m).d 1 g+3*C+B, fun n => ?_⟩
  obtain ⟨u, hu, near⟩ := track n
  refine ⟨g*u, mem_image_of_mem _ hu, ?_⟩
  have after : (wordDistance m).d (g*(repr x).pt n) (g*u) ≤ B :=
    (translated m g ((repr x).pt n) u).trans_le near
  exact ((wordDistance m).triangle _ (g*(repr x).pt n) _).trans
    (Nat.add_le_add (moved_track m C hyp g x n) after)

section Fibres

variable {Z : Type} [TopologicalSpace Z] (α : G →* Z ≃ₜ Z)
variable (q : Boundary (wordDistance m) (1 : G) → Z)
variable (equivariant : ∀ g x, q (boundaryAction m C hyp g x) = α g (q x))

include equivariant in
/-- Every separated translate of the fibre can be represented by an
element of a fixed ambient ball. -/
theorem separated_fiber_orbit_finite_of_quasiconvex {z : Z} (Q k : ℕ)
    (convex : IsQuasiconvex m (fiberStabilizer α z) Q)
    (lim : q ⁻¹' {z} ⊆ limitSet m (fiberStabilizer α z)) :
    (separatedFiberOrbit m α q z k).Finite := by
  classical
  let H := fiberStabilizer α z
  let ball := (MullerSchupp.Treewidth.finiteBall m 1 (k+4*C+1+Q)).toFinset
  apply (ball.finite_toSet.image (fun g => α g z)).subset
  rintro _ ⟨⟨g,rfl⟩,a,b,qa,qb,separated⟩
  obtain ⟨r,rfl⟩ := (β g).surjective a
  obtain ⟨s,rfl⟩ := (β g).surjective b
  have rF : q r = z := (α g).injective ((equivariant _ _).symm.trans qa)
  have sF : q s = z := (α g).injective ((equivariant _ _).symm.trans qb)
  obtain ⟨A, aTrack⟩ := tracks_translated_limit m C hyp H g (lim rF)
  obtain ⟨B, bTrack⟩ := tracks_translated_limit m C hyp H g (lim sF)
  obtain ⟨u, ⟨h, hh, rfl⟩, near⟩ := quasiconvex_set_meets_ball_of_separated_rays m C hyp Q k
    (Quasiconvex.translate m (H : Set G) Q convex g) separated A B aTrack bTrack
  refine ⟨g*h, List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ _ near), ?_⟩
  change α (g*h) z = α g z
  rw [map_mul, Homeomorph.mul_apply, show α h z = z from hh]

variable {J I : Type} {A : Axes G J I} [T1Space Z]

include equivariant in
/-- For a nondegenerate connected fibre of the marked geometry, finite
generation is equivalent to finiteness of separated translates at every
visual depth. One depth depending on any two base fibre points suffices
for the backward implication. -/
theorem fiber_fg_iff_finite_separated_orbits
    (P : Presentation A) (sound : SoundReps A P) (big : Powers.BigPowers A.gen)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    {a b k K : ℕ} (law : MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    (continuous : Continuous q) (z : Z) (connected : IsConnected (q ⁻¹' {z}))
    (large : (q ⁻¹' {z}).Nontrivial) :
    (fiberStabilizer α z).FG ↔ ∀ L, (separatedFiberOrbit m α q z L).Finite := by
  refine ⟨fun fg L => ?_, fun fin => ?_⟩
  · have limit := connected_fiber_limit_of_fg m C hyp P sound big wp law α q continuous equivariant z connected large fg
    obtain ⟨Q, convex⟩ := WellNestedWordProblem.Classification.locally_quasiconvex m wp _ fg
    exact separated_fiber_orbit_finite_of_quasiconvex m C hyp α q equivariant Q L convex (le_of_eq limit.symm)
  · obtain ⟨L, enough⟩ := exists_depth_fiber_fg_of_finite_separated_orbit m C hyp α q equivariant large
    exact enough (fin L)

#print axioms quasiconvex_set_meets_ball_of_separated_rays
#print axioms separated_fiber_orbit_finite_of_quasiconvex
#print axioms fiber_fg_iff_finite_separated_orbits

end Fibres

end WellNestedWordProblem.Geometry.RayBoundary
