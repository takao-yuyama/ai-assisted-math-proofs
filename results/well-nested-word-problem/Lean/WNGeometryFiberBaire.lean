import WNGeometryFiberRayTracking
import WNGeometryFiberMinimalAction
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! Baire category on a compact fibre turns a nonmeagre set of tracked
rays into a uniform tracking bound. This removes the need to prescribe
a common bound in the subgroup criterion. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set Topology WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
open WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1 : G)
local notation "β" => boundaryAction m C hyp

theorem uniform_tracking_of_nonmeagre_limit (H : Subgroup G) (F : Set Y)
    (compact : IsCompact F) (stable : ∀ g ∈ H, ∀ x ∈ F, β g x ∈ F)
    (dense_orbit : ∀ x ∈ F, F ⊆ closure {y : Y | ∃ g ∈ H, y = β g x})
    (many : ¬ IsMeagre (Subtype.val ⁻¹' limitSet m H : Set F)) :
    ∃ B : ℕ, ∀ x ∈ F, ∀ n : ℕ, ∃ h ∈ H, (wordDistance m).d ((repr x).pt n) h ≤ B := by
  classical
  let O := wordDistance m
  let _ : CompactSpace F := isCompact_iff_compactSpace.mp compact
  let S (R : ℕ) : Set F := {x | ∀ n : ℕ, ∃ h ∈ H, O.d ((repr x.val).pt n) h ≤ R}
  have contained : (Subtype.val ⁻¹' limitSet m H : Set F) = ⋃ R, S R := by
    ext x
    change (∃ R, x ∈ S R) ↔ x ∈ ⋃ R, S R
    exact mem_iUnion.symm
  obtain ⟨B, inhabited⟩ : ∃ B, (interior (closure (S B))).Nonempty := by
    by_contra! empty
    apply many
    rw [contained]
    exact isMeagre_iUnion (fun R => (show IsNowhereDense (S R) from empty R).isMeagre)
  have track_closure (x : F) (hx : x ∈ closure (S B)) (n : ℕ) :
      ∃ h ∈ H, O.d ((repr x.val).pt n) h ≤ 2*C+B := by
    have cone : {y : F | Close x.val y.val n} ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt (cone_nhds C hyp x.val n)
    obtain ⟨y, close, yes⟩ := mem_closure_iff_nhds.mp hx _ cone
    have tracks : ∀ n : ℕ, ∃ h ∈ H, O.d ((repr y.val).pt n) h ≤ B := yes
    obtain ⟨h, hh, near⟩ := tracks n
    have compare : O.d ((repr x.val).pt n) ((repr y.val).pt n) ≤ 2*C :=
      synchronized C hyp (repr x.val) (repr y.val) n close
    exact ⟨h, hh, (O.triangle _ ((repr y.val).pt n) _).trans (Nat.add_le_add compare near)⟩
  obtain ⟨U, opened, preimage⟩ :=
    (isOpen_induced_iff.mp (isOpen_interior (s := closure (S B))))
  obtain ⟨u, hu⟩ := inhabited
  have uU : u.val ∈ U := by
    have hu' : u ∈ Subtype.val ⁻¹' U := preimage.symm ▸ hu
    exact hu'
  let V (g : H) : Set F := {x | β g.val x.val ∈ U}
  have openV (g : H) : IsOpen (V g) :=
    opened.preimage ((β g.val).continuous.comp continuous_subtype_val)
  have covered : (univ : Set F) ⊆ ⋃ g, V g := by
    intro x _
    have seen : u.val ∈ closure {p : Y | ∃ g ∈ H, p = β g x.val} :=
      dense_orbit x.val x.property u.property
    obtain ⟨v, vU, ⟨g, hg, rfl⟩⟩ := mem_closure_iff.mp seen U opened uU
    exact mem_iUnion.mpr ⟨⟨g,hg⟩, vU⟩
  obtain ⟨J, cover⟩ := isCompact_univ.elim_finite_subcover V openV covered
  let L := J.sup (fun g : H => O.d 1 g.val)
  refine ⟨3*L+3*C+(2*C+B), fun x xF n => ?_⟩
  obtain ⟨g, gJ, inside⟩ := mem_iUnion₂.mp (cover (mem_univ (⟨x,xF⟩ : F)))
  let y : F := ⟨β g.val x, stable g.val g.property x xF⟩
  have mem : y ∈ Subtype.val ⁻¹' U := inside
  have yIn : y ∈ interior (closure (S B)) := preimage ▸ mem
  obtain ⟨h, hh, near⟩ := track_closure y (interior_subset yIn) n
  have revert : β g.val⁻¹ y.val = x := by
    change β g.val⁻¹ (β g.val x) = x
    rw [← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel, map_one, Homeomorph.one_apply]
  have length : O.d 1 g.val⁻¹ = O.d 1 g.val := by
    rw [← O.symm g.val 1]
    simpa using (translated m g.val 1 g.val⁻¹).symm
  have back : O.d ((repr x).pt n) (g.val⁻¹*(repr y.val).pt n) ≤ 3*L+3*C := by
    have size : O.d 1 g.val ≤ L := Finset.le_sup (f := fun d : H => O.d 1 d.val) gJ
    have close : O.d ((repr (β g.val⁻¹ y.val)).pt n) (g.val⁻¹*(repr y.val).pt n) ≤
        3*O.d 1 g.val⁻¹+3*C := moved_track m C hyp g.val⁻¹ y.val n
    rw [revert,length] at close
    exact close.trans (by omega)
  have after : O.d (g.val⁻¹*(repr y.val).pt n) (g.val⁻¹*h) ≤ 2*C+B :=
    (translated m g.val⁻¹ ((repr y.val).pt n) h).trans_le near
  exact ⟨g.val⁻¹*h,H.mul_mem (H.inv_mem g.property) hh,
    (O.triangle _ (g.val⁻¹*(repr y.val).pt n) _).trans (Nat.add_le_add back after)⟩

section Fibre

variable {Z J I : Type} [TopologicalSpace Z] [T1Space Z] {A : Axes G J I}
variable (α : G →* Z ≃ₜ Z) (q : Boundary (wordDistance m) (1 : G) → Z)
variable (equivariant : ∀ g x, q (boundaryAction m C hyp g x) = α g (q x))

include equivariant in
/-- Finite generation holds exactly when the rays tracked by the
stabilizer form a nonmeagre subset of the fibre. -/
theorem fiber_fg_iff_nonmeagre_limit
    (P : Presentation A) (sound : SoundReps A P) (big : Powers.BigPowers A.gen)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    {a b k K : ℕ} (law : MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    (continuous : Continuous q) (z : Z) (connected : IsConnected (q ⁻¹' {z}))
    (large : (q ⁻¹' {z}).Nontrivial) :
    (fiberStabilizer α z).FG ↔
      ¬ IsMeagre (Subtype.val ⁻¹' limitSet m (fiberStabilizer α z) : Set (q ⁻¹' {z})) := by
  let H := fiberStabilizer α z
  let F := q ⁻¹' {z}
  let _ : T2Space Y := hausdorff_boundary m C hyp
  let _ : CompactSpace Y := compact_boundary m C hyp
  have fc : IsCompact F := (isClosed_singleton.preimage continuous).isCompact
  let _ : CompactSpace F := isCompact_iff_compactSpace.mp fc
  let _ : Nonempty F := connected.nonempty.to_subtype
  constructor
  · intro fg
    have lim := connected_fiber_limit_of_fg m C hyp P sound big wp law α q continuous equivariant z connected large fg
    rw [lim, show (Subtype.val ⁻¹' F : Set F) = univ from eq_univ_iff_forall.mpr (fun x => x.property)]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  · intro nonmeagre
    have stable (g : G) (hg : g ∈ H) (x : Y) (hx : x ∈ F) : β g x ∈ F :=
      (equivariant g x).trans ((congrArg (α g) hx).trans hg)
    have dense (x : Y) (_ : x ∈ F) : F ⊆ closure {y : Y | ∃ g ∈ H, y = β g x} :=
      fiber_in_every_orbit_closure m C hyp P sound big wp law α q continuous equivariant z connected large x
    obtain ⟨B, track⟩ := uniform_tracking_of_nonmeagre_limit m C hyp H F fc stable dense nonmeagre
    obtain ⟨Q, qc⟩ := quasiconvex_of_invariant_ray_tracking m C hyp H large stable B track
    exact Quasiconvex.finite_generators m H Q qc

#print axioms uniform_tracking_of_nonmeagre_limit
#print axioms fiber_fg_iff_nonmeagre_limit

end Fibre

end WellNestedWordProblem.Geometry.RayBoundary
