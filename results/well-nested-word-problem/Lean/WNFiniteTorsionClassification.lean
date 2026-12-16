import WNOneEndedObstruction
import WNGrushkoOneEnded
import WNPlanePrimeOrderSeparation

namespace WellNestedWordProblem.Classification
open WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G] [Group.FG G]

/-- A group-theoretic condition on one-ended subgroups, phrased without
mentioning grammars. -/
def OneEndedSubgroupObstruction (G:Type) [Group G] : Prop :=
  ∀(J:Type) [Group J] [Group.FG J] [Infinite J] (f:J→*G),Function.Injective f →
    (∀x:J,IsOfFinOrder x→x=1) → ∀{T:Type} {v:T→J} (m:Marking v),
    OneEnded v → (∃C,Rips.FourPoint (wordDistance m) C) → SurfaceOrUncut J

theorem classification_of_torsionfree_index (N:Subgroup G) [N.FiniteIndex] (nt:∀x∈N,IsOfFinOrder x→x=1)
    (subgroups:OneEndedSubgroupObstruction G) :
    HasWellNestedWordProblem G ↔ ∃H:Subgroup G,H.FiniteIndex∧IsFreeGroup H := by
  refine ⟨fun wp=>?_,hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup⟩
  classical
  by_contra bad
  obtain ⟨J,grp,f,inj,fg,infJ,lang,tf,_,ends⟩ := finite_index_one_ended N nt wp bad
  let _ := fg; let _ := infJ
  obtain ⟨A,e,⟨mm⟩⟩ := fg_marking J
  let m := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mm
  have hyp := (geometric_conclusions m ((hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mp lang)).1
  exact surface_or_uncut_obstructs (subgroups J f inj tf m (ends m) hyp) lang

/-- The finite-quotient hypothesis is needed for the finitely many
nontrivial torsion elements in one ordinary ball. Full residual
finiteness is not used. -/
theorem classification_of_torsion_separation {T:Type} {ev:T→G} (m:Marking ev)
    (separate:∀C:Nat,Rips.FourPoint (wordDistance m) C → CubicalWallData m →
      ∀x∈HyperbolicTorsion.ball m (2*C+1),x≠1→IsOfFinOrder x→∃L:FiniteIndexNormalSubgroup G,x∉L)
    (subgroups:OneEndedSubgroupObstruction G) :
    HasWellNestedWordProblem G ↔ ∃H:Subgroup G,H.FiniteIndex∧IsFreeGroup H := by
  refine ⟨fun wp=>?_,hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup⟩
  obtain ⟨⟨C,hyp⟩,cubes⟩ := geometric_conclusions m ((hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mp wp)
  obtain ⟨N,_,index,nt⟩ := HyperbolicTorsion.torsionfree_index m hyp (separate C hyp cubes)
  let _ := index
  exact (classification_of_torsionfree_index N nt subgroups).mp wp

/-- The finite-quotient input for a marking in the classification proof. -/
def PrimeTorsionSeparation {T : Type} {ev : T → G} (m : Marking ev) : Prop :=
  ∀ C : ℕ, Rips.FourPoint (wordDistance m) C → CubicalWallData m →
    ∀ y ∈ HyperbolicTorsion.ball m (2*C+1), (orderOf y).Prime →
      ∃ L : FiniteIndexNormalSubgroup G, y ∉ L

omit [Group.FG G] in
theorem torsionfree_index_of_prime_torsion_separation {T : Type} {ev : T → G} (m : Marking ev)
    (separate : PrimeTorsionSeparation m) (wp : HasWellNestedWordProblem G) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ x ∈ N, IsOfFinOrder x → x = 1 := by
  obtain ⟨⟨C, hyp⟩, walls⟩ :=
    geometric_conclusions m ((hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mp wp)
  exact (HyperbolicTorsion.torsionfree_index_iff_prime_separation m hyp).mpr (separate C hyp walls)

theorem classification_of_prime_torsion_separation {T : Type} {ev : T → G} (m : Marking ev)
    (separate : PrimeTorsionSeparation m)
    (subgroups : OneEndedSubgroupObstruction G) :
    HasWellNestedWordProblem G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H := by
  refine ⟨fun wp => ?_, hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup⟩
  obtain ⟨N, _, index, nt⟩ := torsionfree_index_of_prime_torsion_separation m separate wp
  let _ := index
  exact (classification_of_torsionfree_index N nt subgroups).mp wp

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.classification_of_torsion_separation
#print axioms WellNestedWordProblem.Classification.torsionfree_index_of_prime_torsion_separation
#print axioms WellNestedWordProblem.Classification.classification_of_prime_torsion_separation
