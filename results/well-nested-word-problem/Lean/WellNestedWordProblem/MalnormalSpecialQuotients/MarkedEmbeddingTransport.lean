import WellNestedWordProblem.MalnormalSpecialQuotients.IntrinsicGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedModelFillings

/-! A quasiconvex embedded group can be marked intrinsically,
and quasiconvexity transfers in both directions. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.RayBoundary

section
attribute [local instance] Electric.Combing.toGroup
variable {A H T U : Type} [GroupLaw A] [GroupLaw H] {ev : T→A} {gen : U→H}

theorem quasiconvex_map_of_quasiconvex_range (m : Marking ev) (n : Marking gen)
    (f : H→*A) (inj : Function.Injective f) (C Q : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (qc : IsQuasiconvex m f.range Q)
    (S : Set H) (R : ℕ) (convex : SetConvex (wordDistance n) S R) :
    ∃ P, SetConvex (wordDistance m) (f '' S) P := by
  let D := wordDistance m
  obtain ⟨ctrl⟩ := metric_control_of_quasiconvex_range m n f inj Q qc
  obtain ⟨K,track⟩ := coarse_arc_correspondence ctrl C hyp
  refine ⟨K+ctrl.upper*R,?_⟩
  intro b left right j hj
  obtain ⟨x,hx,readX⟩ := left
  obtain ⟨y,hy,readY⟩ := right
  obtain ⟨a,start,finish,_⟩ := OrdinaryHyperbolicity.geodesic n x y
  have p : f a.first=b.first := (congrArg f start).trans readX
  have q : f a.last=b.last := (congrArg f finish).trans readY
  obtain ⟨i,hi,near⟩ := (track a b p q).2 j hj
  obtain ⟨z,hz,meet⟩ := convex a (start ▸ hx) (finish ▸ hy) i hi
  have close : D.d (b.v j) (f (a.v i))≤K := by
    rw [D.symm]
    exact near
  exact ⟨f z,⟨z,hz,rfl⟩,(D.triangle ..).trans (Nat.add_le_add close
    ((ctrl.lipschitz (a.v i) z).trans (Nat.mul_le_mul_left _ meet)))⟩

end

section
open WNPlane
attribute [local instance] WNPlane.projectInstance Electric.Combing.toGroup
variable {A H T : Type} [GroupLaw A] [Group H] {ev : T→A}

/-- A quasiconvex embedding into a marked hyperbolic group supplies
an intrinsic finite marking and two-way quasiconvexity transport. -/
theorem marked_geometry_of_quasiconvex_embedding (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (f : H→*A) (inj : Function.Injective f)
    (Q : ℕ) (convex : IsQuasiconvex m f.range Q) :
    ∃ (U : Type) (gen : U→H) (n : Marking gen) (J : ℕ), Rips.FourPoint (wordDistance n) J ∧
      ∀ S : Set H, (∃ R, SetConvex (wordDistance n) S R) ↔ (∃ R, SetConvex (wordDistance m) (f '' S) R) := by
  let _ : Group.FG f.range := (Group.fg_iff_subgroup_fg _).mpr (finite_generators m f.range Q convex)
  let iso := MonoidHom.ofInjective inj
  let _ : Group.FG H := Group.fg_of_surjective (f := iso.symm.toMonoidHom) iso.symm.surjective
  obtain ⟨U,gen,⟨mark⟩⟩ := fg_marking H
  let n := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mark
  obtain ⟨J,geometry,induced⟩ := intrinsic_geometry_of_quasiconvex_range m n f inj C Q hyp convex
  refine ⟨_,_,n,J,geometry,?_⟩
  intro S
  constructor
  · rintro ⟨R,q⟩
    exact quasiconvex_map_of_quasiconvex_range m n f inj C Q hyp convex S R q
  · rintro ⟨R,q⟩
    exact induced S R q

end
end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.marked_geometry_of_quasiconvex_embedding
