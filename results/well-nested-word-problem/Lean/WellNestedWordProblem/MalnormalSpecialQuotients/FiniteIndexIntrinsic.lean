import WellNestedWordProblem.MalnormalSpecialQuotients.IntrinsicGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexOrbits
import WNPlaneCommensurator

/-! A finite-index level of the hierarchy has an intrinsic
hyperbolic marking. Ambient quasiconvexity passes to that marking. -/

namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WNPlane WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G} (m : Marking ev)

theorem finite_index_quasiconvex (H : Subgroup G) [H.FiniteIndex] :
    ∃ R, IsQuasiconvex m H R := by
  let _ : MulAction G G := {
    smul := (· * ·)
    one_smul := one_mul
    mul_smul := mul_assoc }
  have iso (g x y : G) : (wordDistance m).d (g • x) (g • y) = (wordDistance m).d x y :=
    MullerSchupp.CenterGeometry.dist_translate m.norm g x y
  obtain ⟨R,close⟩ := finite_index_orbit_near (D := wordDistance m) (1 : G) iso H
  refine ⟨R,fun a _ _ i _ => ?_⟩
  obtain ⟨h,near⟩ := close (a.v i)
  refine ⟨h.val,h.property,?_⟩
  change (wordDistance m).d (a.v i * 1) (h.val * 1) ≤ R at near
  simpa only [mul_one] using near

theorem finite_index_marking (H : Subgroup G) [H.FiniteIndex] (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) :
    letI := WNPlane.projectLaw H
    ∃ (U : Type) (gen : U → H) (n : Marking gen) (J : ℕ),
      Rips.FourPoint (wordDistance n) J ∧
      ∀ (P : Set H) (R : ℕ), SetConvex (wordDistance m) (Subtype.val '' P) R →
        ∃ S : ℕ, SetConvex (wordDistance n) P S := by
  let _ : GroupLaw H := WNPlane.projectLaw _
  let f : H →* G := ⟨⟨Subtype.val,rfl⟩,fun _ _ => rfl⟩
  have values : f.range = H := by
    ext g
    constructor
    · rintro ⟨x,eq⟩
      change x.val = g at eq
      exact eq ▸ x.property
    · exact fun h => ⟨⟨g,h⟩,rfl⟩
  obtain ⟨R,qc⟩ := finite_index_quasiconvex m H
  let _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr (finite_generators m H R qc)
  obtain ⟨U,gen,⟨mark⟩⟩ := fg_marking H
  let n := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mark
  obtain ⟨J,geom,pull⟩ := intrinsic_geometry_of_quasiconvex_range m n f Subtype.val_injective C R hyp
    (values.symm ▸ qc)
  exact ⟨_,_,n,J,geom,pull⟩

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.finite_index_marking
