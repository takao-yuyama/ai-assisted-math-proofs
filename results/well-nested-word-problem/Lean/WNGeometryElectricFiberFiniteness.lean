import WNGeometryElectricFiberEntry
import WNGeometryElectricFiberSeparation
import WNGeometryFiniteFiberOrbits
import WNGeometryPeripheralFiberOrbits
import WNGeometryFiberRayTracking

/-! Connected fibres can be tested by bounded electric balls. Their
stabilizers are finitely generated when the electrified Cayley graph
has the bottleneck property. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open Set
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
attribute [local instance] Electric.Combing.toGroup

variable {G T J I Z : Type} [GroupLaw G] [TopologicalSpace Z] [T1Space Z]
variable {ev : T → G} {A : Axes G J I}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
variable (P : Presentation A)

local notation "O" => wordDistance m
local notation "Y" => Boundary O (1 : G)
local notation "β" => boundaryAction m C hyp

/-- Recenter a separated pair in one fibre at the center of an
electric ball that the first ray meets arbitrarily late. -/
private def fibreCandidates (q : Y → Z) (R k : ℕ) : Set Z :=
  {z | ∃ (g : G) (x y : Y), ReturnsInElectricBall m P g R x ∧
    q (β g⁻¹ x) = z ∧ q (β g⁻¹ y) = z ∧ ¬ Close (β g⁻¹ x) (β g⁻¹ y) k}

variable (sound : SoundReps A P) (big : Powers.BigPowers A.gen)
variable (embedded : HyperbolicallyEmbedded m P)
variable (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
variable (α : G →* Z ≃ₜ Z) (q : Boundary (wordDistance m) (1 : G) → Z) (cont : Continuous q)
variable (equiv : ∀ g x, q (boundaryAction m C hyp g x) = α g (q x))

include sound big embedded wp cont equiv in
/-- At each fixed electric radius and visual depth, the set of
recentered fibres with a separated pair is finite. -/
private theorem fibre_candidates_finite (R : ℕ) : ∀ k : ℕ,
    (fibreCandidates m C hyp P q R k).Finite := by
  classical
  let _ : Finite {j : J // j ∈ P.tags} := (List.finite_toSet P.tags).to_subtype
  let _ : Finite J :=
    Finite.of_surjective (fun j : {j : J // j ∈ P.tags} => j.val)
      (fun j => ⟨⟨j, P.allTags j⟩, rfl⟩)
  choose r s distinct pos neg using fun j : J =>
    exists_power_poles m C hyp wp (A.gen (A.base j)) (axis_injective big j)
  induction R with
  | zero =>
    intro k
    apply Set.finite_empty.subset
    rintro z ⟨g, x, _, returns, _⟩
    exact (not_returns_in_electric_ball_zero m P g x returns).elim
  | succ R ih =>
    intro k
    choose L track using fun j : J =>
      near_ray_of_recurrent_peripheral_step m P sound big embedded C hyp j R
    let Ordinary := {u : G | u ∈ MullerSchupp.Treewidth.finiteBall m 1 1}
    let ordinary := ⋃ u ∈ Ordinary, α u '' fibreCandidates m C hyp P q R (1 + k + 4 * C + 1)
    have ordinaryFinite : ordinary.Finite :=
      (List.finite_toSet _ : Ordinary.Finite).biUnion (fun u _ => (ih _).image (α u))
    let peripheral (j : J) (v : Z) : Set Z :=
      {z | (∃ u, Peripheral A j u ∧ α u v = z) ∧
        ∃ a b, q a = z ∧ q b = z ∧ ¬Close a b k}
    let above := ⋃ j, ⋃ v ∈ fibreCandidates m C hyp P q R (L j + k + 4 * C + 1), peripheral j v
    have aboveFinite : above.Finite :=
      Set.finite_iUnion (fun j => (ih _).biUnion (fun v _ =>
        finite_separated_peripheral_fibers m C hyp P big wp α q cont equiv j v k))
    apply (((Set.finite_range (q ∘ r)).union ordinaryFinite).union aboveFinite).subset
    rintro z ⟨g, x, y, returns, xz, yz, apart⟩
    by_cases along : ∃ (j : J) (D : ℕ), ∀ n, ∃ h ∈ peripheralSubgroup P j,
        (O).d ((repr x).pt n) (g * h) ≤ D
    · obtain ⟨j, D, close⟩ := along
      obtain ⟨sign, shadow⟩ := peripheral_shadows m P big (repr x) g j D close
      obtain ⟨_, _, fixed⟩ :=
        tracks_axis_generator m C hyp x g (A.gen (A.base j)) sign (axis_injective big j) shadow
      have fixed' := untranslate_axis m C hyp _ _ _ _ fixed
      have atZ : α (A.gen (A.base j)) z = z := by
        rw [← xz, ← equiv, fixed']
      have large : (q ⁻¹' {z}).Nontrivial := by
        refine ⟨β g⁻¹ x, xz, β g⁻¹ y, yz, ?_⟩
        intro eq
        exact apart (eq ▸ close_self (β g⁻¹ x) k)
      have poles := nondegenerate_fixed_fiber m C hyp α q cont equiv
        (axis_injective big j) (pos j) (neg j) atZ large
      exact Or.inl (Or.inl ⟨j, poles.1⟩)
    have not_along : ∀ (j : J) (D : ℕ), ∃ t, ∀ h ∈ peripheralSubgroup P j,
        D < (O).d ((repr x).pt t) (g * h) := by
      intro j D
      by_contra! near
      exact along ⟨j, D, near⟩
    obtain ⟨u, kind, recurrent⟩ :=
      recurrent_electric_first_step m P sound big embedded C hyp R g x not_along returns
    have shorter := returns_of_recurrent_electric_first_step m P R g u x recurrent
    have moved (p : Y) : β (g * u)⁻¹ p = β u⁻¹ (β g⁻¹ p) := by
      rw [mul_inv_rev, map_mul, Homeomorph.mul_apply]
    have smaller (B i : ℕ) (near : (O).d ((repr (β g⁻¹ x)).pt i) u ≤ B) :
        α u⁻¹ z ∈ fibreCandidates m C hyp P q R (B + k + 4 * C + 1) := by
      refine ⟨g * u, x, y, shorter, ?_, ?_, ?_⟩
      · rw [moved, equiv, xz]
      · rw [moved, equiv, yz]
      · rw [moved, moved]
        exact recentered_separation m C hyp k B apart i u near
    have delivers : α u (α u⁻¹ z) = z := by
      rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one, Homeomorph.one_apply]
    rcases kind with short | ⟨j, hj⟩
    · have inList : u ∈ Ordinary := MullerSchupp.Treewidth.contains_ball m 1 u 1 short
      have small := smaller 1 0 (by rw [(repr (β g⁻¹ x)).start]; exact short)
      exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨u, inList, α u⁻¹ z, small, delivers⟩))
    · obtain ⟨i, near⟩ := track j g u x hj recurrent
      have small := smaller (L j) i near
      exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion₂.mpr
        ⟨α u⁻¹ z, small, ⟨u, hj, delivers⟩, β g⁻¹ x, β g⁻¹ y, xz, yz, apart⟩⟩)

include sound big embedded wp cont equiv in
/-- A nondegenerate fibre whose translates are preconnected has
finitely generated stabilizer. -/
theorem fiber_fg_of_electric_bottleneck (B : ℕ) (blocked : Bottleneck (graph m P).Adj (metric m P) B)
    {z : Z} (large : (q ⁻¹' {z}).Nontrivial)
    (connected : ∀ g : G, IsPreconnected (q ⁻¹' {α g z})) :
    (fiberStabilizer α z).FG := by
  obtain ⟨k, enough⟩ := exists_depth_fiber_fg_of_finite_separated_orbit m C hyp α q equiv large
  obtain ⟨R, hits⟩ := electric_bounded_ray_of_separated_pair m P sound big embedded C hyp B blocked k
  apply enough
  apply (fibre_candidates_finite m C hyp P sound big embedded wp α q cont equiv R (k + C)).subset
  rintro v ⟨⟨g, rfl⟩, a, b, av, bv, apart⟩
  obtain ⟨x, xv, bounded⟩ := hits (connected g) a av b bv apart
  change q x = α g z at xv
  have oneFar : ¬Close x a (k + C) ∨ ¬Close x b (k + C) := by
    by_contra! both
    exact apart (both_comp C hyp 1 k (close_symm both.1) both.2)
  obtain ⟨y, yv, far⟩ : ∃ y, q y = α g z ∧ ¬Close x y (k + C) :=
    oneFar.elim (fun ha => ⟨a, av, ha⟩) (fun hb => ⟨b, bv, hb⟩)
  refine ⟨1, x, y, fun N => ⟨N, le_rfl, bounded N⟩, ?_⟩
  simpa only [inv_one, map_one, Homeomorph.one_apply] using And.intro xv (And.intro yv far)

#print axioms fiber_fg_of_electric_bottleneck

end WellNestedWordProblem.Geometry.RayBoundary
