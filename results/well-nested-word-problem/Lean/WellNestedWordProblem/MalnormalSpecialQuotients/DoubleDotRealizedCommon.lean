import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotAttachedFaces
import WellNestedWordProblem.MalnormalSpecialQuotients.OrderComparisonAt

/-! Flatten the actual common side inside the ambient augmented
face order. The natural comparison retains the inclusion map. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} (Z : I → Peripheral X)
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotRealizedCommon : DecidableEq (Hyperplane X) := Classical.decEq _

abbrev CommonSide (a : Hyperplane X) := {c : Stage Z D t // side Z a 0 c ∧ side Z a 1 c}

def uncutCell (c : Stage Z D t) : Stage Z ∅ 0 := by
  rcases c with ⟨C | R,fit⟩
  · exact original Z C
  · exact ⟨.inr R,trivial⟩

theorem uncut_cell_value (c : Stage Z D t) : (uncutCell Z c).val = c.val := by
  rcases c with ⟨C|R,fit⟩ <;> rfl

theorem uncut_cell_monotone : Monotone (uncutCell (D := D) (t := t) Z) := by
  intro x y h
  change Cell.Face Z (uncutCell Z x).val (uncutCell Z y).val
  rwa [uncut_cell_value,uncut_cell_value]

abbrev RealizedFlat :=
  {x // isFlatCommonFace (D := D) (t := t) (a := a) Z x}

/-- Keep precisely the flat cells when they are placed inside the
whole augmented complex. -/
def flatCommonOrderIso :
    AugmentedFlat Z D t {a} ≃o RealizedFlat (D := D) (t := t) (a := a) Z where
  toEquiv := Equiv.ofBijective
    (fun c => ⟨uncutCell Z c.val.val,c,(uncut_cell_value Z c.val.val).symm⟩) (by
      constructor
      · intro u v h
        have raw : (uncutCell Z u.val.val).val = (uncutCell Z v.val.val).val :=
          congrArg (fun c : RealizedFlat (D := D) (t := t) (a := a) Z => c.val.val) h
        rw [uncut_cell_value,uncut_cell_value] at raw
        exact Subtype.ext (Subtype.ext (Subtype.ext raw))
      · rintro ⟨u,⟨v,eq⟩⟩
        exact ⟨v,Subtype.ext (Subtype.ext ((uncut_cell_value Z v.val.val).trans eq))⟩)
  map_rel_iff' := by
    intro x y
    change Cell.Face Z (uncutCell Z x.val.val).val (uncutCell Z y.val.val).val ↔
      Cell.Face Z x.val.val.val y.val.val.val
    rw [uncut_cell_value,uncut_cell_value]

variable (fresh : a ∉ D)

/-- The common cut side maps to the corresponding flat ambient
cell by setting the previously cut axes to the stage's parity. -/
def commonFlatten (u : CommonSide (D := D) (t := t) Z a) : RealizedFlat (D := D) (t := t) (a := a) Z :=
  flatCommonOrderIso Z (flattenAugmented Z (Finset.disjoint_singleton_left.mpr fresh)
    ⟨u.val,(common_side_retains Z fresh u.val).mp u.property⟩)

theorem common_flatten_monotone : Monotone (commonFlatten (t := t) Z fresh) := by
  intro x y h
  exact (flatCommonOrderIso Z).monotone (flattenAugmented_monotone Z _ h)

private def fromRealizedFlat (v : RealizedFlat (D := D) (t := t) (a := a) Z) :
    CommonSide (D := D) (t := t) Z a :=
  let c := (flatCommonOrderIso Z).symm v
  ⟨c.val.val,(common_side_retains Z fresh c.val.val).mpr c.val.property⟩

private theorem from_realized_flat_monotone : Monotone (fromRealizedFlat (t := t) Z fresh) :=
  fun _ _ h => (flatCommonOrderIso Z).symm.monotone h

theorem common_flatten_below (u : CommonSide (D := D) (t := t) Z a) :
    (commonFlatten Z fresh u).val ≤ uncutCell Z u.val :=
  uncut_cell_monotone Z (flattenAugmented_below Z _ _)

/-- Flattening the actual common side is a fundamental groupoid
equivalence with its realized flat order. -/
def realizedCommonEquivalence :
    FreeGroupoid (CommonSide (D := D) (t := t) Z a) ≌
      FreeGroupoid (RealizedFlat (D := D) (t := t) (a := a) Z) := by
  let φ := flatCommonOrderIso (D := D) (t := t) (a := a) Z
  let sep := Finset.disjoint_singleton_left.mpr fresh
  refine ChamberPaths.twoMaps (common_flatten_monotone (t := t) Z fresh).functor
    (from_realized_flat_monotone (t := t) Z fresh).functor ?_ ?_
  · intro c
    let k : AugmentedSelected Z D t {a} := ⟨c.val,(common_side_retains Z fresh c.val).mp c.property⟩
    change (φ.symm (φ (flattenAugmented Z sep k))).val.val ≤ c.val
    rw [φ.symm_apply_apply]
    exact flattenAugmented_below Z sep k
  · intro c
    change φ (flattenAugmented Z sep (φ.symm c).val) ≤ c
    have h : flattenAugmented Z sep (φ.symm c).val ≤ φ.symm c := flattenAugmented_below Z sep (φ.symm c).val
    exact (φ.monotone h).trans (le_of_eq (φ.apply_symm_apply c))

private abbrev commonMap :=
  (common_flatten_monotone (t := t) Z fresh).functor

private abbrev flatInclude : RealizedFlat (D := D) (t := t) (a := a) Z ⥤ Stage Z ∅ 0 :=
  (show Monotone (Subtype.val : RealizedFlat (D := D) (t := t) (a := a) Z → Stage Z ∅ 0)
    from fun _ _ h => h).functor

private abbrev commonInclude : CommonSide (D := D) (t := t) Z a ⥤ Stage Z D t :=
  (show Monotone (Subtype.val : CommonSide (D := D) (t := t) Z a → Stage Z D t)
    from fun _ _ h => h).functor

/-- Over the ambient augmented complex, the flattened inclusion
is naturally isomorphic to the original inclusion. -/
def commonAmbientComparison :
    (realizedCommonEquivalence (t := t) Z fresh).functor ⋙
      fromPart (isFlatCommonFace (D := D) (t := t) (a := a) Z) ≅
    fromPart (fun x : Stage Z D t => side Z a 0 x ∧ side Z a 1 x) ⋙
      FreeGroupoid.map (uncut_cell_monotone Z).functor :=
  ChamberPaths.orderCompositionIso (commonInclude Z) (uncut_cell_monotone Z).functor
    (commonMap Z fresh) (flatInclude Z) (common_flatten_below Z fresh)

def commonRedCell (i : I) (A : RedCube (Z i)) : CommonSide (D := D) (t := t) Z a :=
  ⟨⟨.inr ⟨i,A⟩,trivial⟩,trivial,trivial⟩

/-- A red cell is already flat, so the comparison arrow there is
the identity of its original augmented cell. -/
theorem common_red_comparison (i : I) (A : RedCube (Z i)) :
    (commonAmbientComparison (t := t) Z fresh).hom.app
        (FreeGroupoid.mk (commonRedCell (D := D) (t := t) (a := a) Z i A)) =
      𝟙 (FreeGroupoid.mk (originalRed Z i A)) := by
  have same : (commonMap Z fresh ⋙ flatInclude Z).obj
      (commonRedCell (D := D) (t := t) (a := a) Z i A) =
      (commonInclude Z ⋙ (uncut_cell_monotone Z).functor).obj
        (commonRedCell (D := D) (t := t) (a := a) Z i A) := rfl
  have at_cell := ChamberPaths.order_composition_hom_at_eq (commonInclude Z)
    (uncut_cell_monotone Z).functor (commonMap Z fresh) (flatInclude Z)
    (common_flatten_below Z fresh) (commonRedCell Z i A) same
  exact at_cell.trans (eqToHom_refl _ _)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.commonAmbientComparison
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.common_red_comparison
