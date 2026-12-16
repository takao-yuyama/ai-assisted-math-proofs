import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCommonStabilizerTransport

/-! Flatten a whole chamber by fixing its previous cut directions.
Its ambient group image is therefore represented by the actual
lifted flat chamber, including its peripheral cells. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} (Z : I → Peripheral X)
variable {D : Finset (Hyperplane X)} {t : Mask X} {o : V}

/-- The ambient cells in a stage after fixing all its cut coordinates. -/
def isFlatStageFace (b : Stage Z ∅ 0) : Prop :=
  ∃ c : Stage Z D t, fixedAxes Z D c.val ∧ c.val = b.val

abbrev RealizedFlatStage :=
  {b // isFlatStageFace (D := D) (t := t) Z b}

abbrev FlatStageLift :=
  Slice (isFlatStageFace (D := D) (t := t) Z) (AugmentedFoot Z (X := X) (o,0))

def flatStageOrderIso :
    AugmentedFlat Z D t ∅ ≃o RealizedFlatStage (D := D) (t := t) Z where
  toEquiv := Equiv.ofBijective
    (fun c => ⟨uncutCell Z c.val.val,c.val.val,c.property,(uncut_cell_value Z c.val.val).symm⟩) (by
      constructor
      · intro u v h
        have raw : (uncutCell Z u.val.val).val = (uncutCell Z v.val.val).val :=
          congrArg (fun c : RealizedFlatStage (D := D) (t := t) Z => c.val.val) h
        rw [uncut_cell_value,uncut_cell_value] at raw
        exact Subtype.ext (Subtype.ext (Subtype.ext raw))
      · rintro ⟨b,c,h,raw⟩
        have keeps : retains Z ∅ c.val := by cases c.val <;> simp [retains]
        exact ⟨⟨⟨c,keeps⟩,h⟩,Subtype.ext (Subtype.ext ((uncut_cell_value Z c).trans raw))⟩)
  map_rel_iff' := by
    intro x y
    change Cell.Face Z (uncutCell Z x.val.val).val (uncutCell Z y.val.val).val ↔
      Cell.Face Z x.val.val.val y.val.val.val
    rw [uncut_cell_value,uncut_cell_value]

private def selectAll (c : Stage Z D t) : AugmentedSelected Z D t ∅ :=
  ⟨c,by cases c.val <;> simp [retains]⟩

def stageFlatten (u : Stage Z D t) : RealizedFlatStage (D := D) (t := t) Z :=
  flatStageOrderIso Z (flattenAugmented Z (Finset.disjoint_empty_left _) (selectAll Z u))

theorem stage_flatten_monotone : Monotone (stageFlatten (D := D) (t := t) Z) := by
  intro x y h
  exact (flatStageOrderIso Z).monotone (flattenAugmented_monotone Z _ h)

theorem stage_flatten_below (u : Stage Z D t) :
    (stageFlatten Z u).val ≤ uncutCell Z u :=
  uncut_cell_monotone Z (flattenAugmented_below Z _ _)

private def fromFlatStage (v : RealizedFlatStage (D := D) (t := t) Z) : Stage Z D t :=
  ((flatStageOrderIso Z).symm v).val.val

private theorem from_flat_stage_monotone : Monotone (fromFlatStage (D := D) (t := t) Z) :=
  fun _ _ h => (flatStageOrderIso Z).symm.monotone h

def realizedStageEquivalence :
    FreeGroupoid (Stage Z D t) ≌ FreeGroupoid (RealizedFlatStage (D := D) (t := t) Z) := by
  let φ := flatStageOrderIso (D := D) (t := t) Z
  let sep := Finset.disjoint_empty_left D
  refine ChamberPaths.twoMaps (stage_flatten_monotone Z).functor (from_flat_stage_monotone Z).functor ?_ ?_
  · intro c
    change (φ.symm (φ (flattenAugmented Z sep (selectAll Z c)))).val.val ≤ c
    rw [φ.symm_apply_apply]
    exact flattenAugmented_below Z sep _
  · intro c
    change φ (flattenAugmented Z sep (φ.symm c).val) ≤ c
    have h : flattenAugmented Z sep (φ.symm c).val ≤ φ.symm c := flattenAugmented_below Z sep (φ.symm c).val
    exact (φ.monotone h).trans (le_of_eq (φ.apply_symm_apply c))

def stageAmbientComparison :
    (realizedStageEquivalence (D := D) (t := t) Z).functor ⋙
      fromPart (isFlatStageFace (D := D) (t := t) Z) ≅ stageAmbientFunctor (D := D) (t := t) Z := by
  change FreeGroupoid.map (stage_flatten_monotone Z).functor ⋙
    FreeGroupoid.map (show Monotone (Subtype.val : RealizedFlatStage (D := D) (t := t) Z → Stage Z ∅ 0)
      from fun _ _ h => h).functor ≅ FreeGroupoid.map (uncut_cell_monotone Z).functor
  rw [←FreeGroupoid.map_comp]
  exact ChamberPaths.orderedIso _ _ (stage_flatten_below Z)

variable (root : FreeGroupoid (Stage Z D t))
variable (route : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)

def flattenStageLift : FlatStageLift (D := D) (t := t) (o := o) Z :=
  pointAt (isFlatStageFace (D := D) (t := t) Z) (AugmentedFoot Z (o,0))
    ((realizedStageEquivalence Z).functor.obj root) (route ≫ (stageAmbientComparison Z).inv.app root)

theorem stage_range_is_flat :
    (Frames.basedFunctorMap (stageAmbientFunctor Z) route).range =
      (basedInclusion (isFlatStageFace (D := D) (t := t) Z) (AugmentedFoot Z (o,0))
        (flattenStageLift Z root route)).range := by
  let F := fromPart (isFlatStageFace (D := D) (t := t) Z)
  let R := realizedStageEquivalence (D := D) (t := t) Z
  let J := stageAmbientFunctor (D := D) (t := t) Z
  let σ : R.functor ⋙ F ≅ J := stageAmbientComparison Z
  let r := route ≫ σ.inv.app root
  have match_ (g : End root) :
      Frames.basedFunctorMap F r (R.functor.mapEnd root g) = Frames.basedFunctorMap J route g :=
    Frames.based_functor_natIso σ route g
  ext u
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨R.functor.mapEnd root g,match_ g⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨f,read⟩ := R.fullyFaithfulFunctor.map_surjective g
    refine ⟨f,(match_ f).symm.trans ?_⟩
    exact congrArg (Frames.basedFunctorMap F r) read

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.stage_range_is_flat
