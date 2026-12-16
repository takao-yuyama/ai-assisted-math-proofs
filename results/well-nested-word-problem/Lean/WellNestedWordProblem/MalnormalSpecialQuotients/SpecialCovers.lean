import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinResidual
import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualRetractSeparation

/-! Finite quotients for groups embedded virtually in a finite-rank
right-angled Artin group, and subgroup separability for the closed
paths in a finite cubical local isometry. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

theorem virtually_artin_covers {G L:Type} [Group G] [Finite L] (E:L→L→Prop)
    (H:Subgroup G) [H.FiniteIndex] (f:H→*Artin E) (inj:Function.Injective f) :
    WellNestedWordProblem.CubicalGeometry.Depth.FiniteTorsionCovers G :=
  WellNestedWordProblem.CubicalGeometry.Depth.FiniteTorsionCovers.finite_extension H
    (WellNestedWordProblem.CubicalGeometry.Depth.FiniteTorsionCovers.pullback f inj (Artin.covers E))

theorem local_loops_separable {L V:Type} [Finite L] [Finite V] {E:L→L→Prop} (X:Local E V) (o:V) :
    Separates (loops X o) := by
  let _ := (Artin.good_artin L E).1
  obtain ⟨K,idx,inc,r,fixed⟩:=virtual_retract X o
  exact virtual_retract_separates (loops X o) K inc r fixed

#print axioms virtually_artin_covers
#print axioms local_loops_separable
end WellNestedWordProblem.MalnormalSpecialQuotients

