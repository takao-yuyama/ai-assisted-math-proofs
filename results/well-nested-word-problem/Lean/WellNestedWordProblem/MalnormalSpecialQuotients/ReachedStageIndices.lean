import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageAmbientFaithful
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFiniteStages
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCutEdgeOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFaceGroups

/-! Finitely many based stages suffice to represent every group in
the double-dot filtration, up to rebasing in the ambient group. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) (o : V)

structure StageIndex where
  cuts : Finset (Hyperplane X)
  sheet : Mask X
  root : FreeGroupoid (Stage Z cuts sheet)

instance stage_index_finite [Finite L] [Finite V] [Finite I] [∀ i, Finite (Z i).W] :
    Finite (StageIndex Z) := by
  let f (j : StageIndex Z) : Σ (D : Finset (Hyperplane X)) (t : Mask X), FreeGroupoid (Stage Z D t) :=
    ⟨j.cuts,j.sheet,j.root⟩
  exact Finite.of_injective f (fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by cases h; rfl)

/-- Restrict the finite index set to the components reached from the
original basepoint. A path need only be chosen when reading a group. -/
abbrev ReachedStage :=
  {j : StageIndex Z // Nonempty (AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj j.root)}

def chosenRoute (j : ReachedStage Z o) :
    AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj j.val.root :=
  j.property.some

def reachedStageImage (j : ReachedStage Z o) : Subgroup (End (Cube.Foot (X := X) (o,0))) :=
  (stageDeckHom Z j.val.root (chosenRoute Z o j)).range

/-- Changing the path to a fixed stage conjugates its subgroup in
the original deck group. -/
theorem stage_images_conjugate {D : Finset (Hyperplane X)} {t : Mask X}
    (r : FreeGroupoid (Stage Z D t))
    (previous next : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj r) :
    ∃ g : End (Cube.Foot (X := X) (o,0)), (stageDeckHom Z r next).range =
      (stageDeckHom Z r previous).range.map (MulAut.conj g).toMonoidHom := by
  let b := AugmentedFoot Z (X := X) (o,0)
  let J := stageAmbientFunctor (D := D) (t := t) Z
  let d : End b := previous ≫ Groupoid.inv next
  refine ⟨projectedDeckEquiv Z d,?_⟩
  have identify (p : End r) :
      stageDeckHom Z r next p = (MulAut.conj (projectedDeckEquiv Z d)) (stageDeckHom Z r previous p) := by
    change projectedDeckEquiv Z (Frames.basedFunctorMap J next p) =
      projectedDeckEquiv Z d * projectedDeckEquiv Z (Frames.basedFunctorMap J previous p) *
      (projectedDeckEquiv Z d)⁻¹
    rw [←map_mul,←map_inv,←map_mul]
    apply congrArg (projectedDeckEquiv Z)
    change next ≫ J.map p ≫ Groupoid.inv next =
      Groupoid.inv d ≫ (previous ≫ J.map p ≫ Groupoid.inv previous) ≫ d
    simp only [d,Groupoid.inv_eq_inv,IsIso.inv_comp,IsIso.inv_inv,Category.assoc,
      IsIso.inv_hom_id_assoc]
  ext h
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨stageDeckHom Z r previous p,⟨p,rfl⟩,(identify p).symm⟩
  · rintro ⟨_,⟨p,rfl⟩,eq⟩
    exact ⟨p,(identify p).trans eq⟩

/-- Every reached group occurs up to conjugacy among the finitely
many chosen based images. -/
theorem represented_stage_image {D : Finset (Hyperplane X)} {t : Mask X}
    (r : FreeGroupoid (Stage Z D t))
    (path : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj r) :
    ∃ (j : ReachedStage Z o) (g : End (Cube.Foot (X := X) (o,0))),
      (stageDeckHom Z r path).range = (reachedStageImage Z o j).map (MulAut.conj g).toMonoidHom := by
  let j : ReachedStage Z o := ⟨⟨D,t,r⟩,⟨path⟩⟩
  obtain ⟨g,read⟩ := stage_images_conjugate Z o r (chosenRoute Z o j) path
  exact ⟨j,g,read⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.stage_index_finite
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.represented_stage_image
