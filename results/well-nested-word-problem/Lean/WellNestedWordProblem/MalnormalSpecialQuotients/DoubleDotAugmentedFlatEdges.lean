import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatChambers

/-! Fixing previously cut coordinates contracts the black faces
inside the augmented space as well. All red faces retain their
attaching incidences. This applies to the actual common side of
the next binary cut. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotAugmentedFlatEdges : DecidableEq (Hyperplane X) := Classical.decEq _

variable (Z : I → Peripheral X)
variable (D : Finset (Hyperplane X)) (t : Mask X) (kept : Finset (Hyperplane X))

def retains : Cell Z → Prop
  | .inl C => kept ⊆ C.axes
  | .inr _ => True

def fixedAxes : Cell Z → Prop
  | .inl C => Disjoint C.axes D
  | .inr _ => True

abbrev AugmentedSelected := {c : Stage Z D t // retains Z kept c.val}
abbrev AugmentedFlat := {c : AugmentedSelected Z D t kept // fixedAxes Z D c.val.val}

variable {D t kept}

def flattenAugmented (disj : Disjoint kept D) (c : AugmentedSelected Z D t kept) :
    AugmentedFlat Z D t kept := by
  rcases c with ⟨⟨C | r,allowed⟩,keep⟩
  · let b : Cube.Selected D t kept := ⟨C,allowed,keep⟩
    let h := Cube.flatten disj b
    exact ⟨⟨⟨.inl h.val.val,h.val.property.1⟩,h.val.property.2⟩,h.property⟩
  · exact ⟨⟨⟨.inr r,allowed⟩,keep⟩,trivial⟩

theorem flattenAugmented_below (disj : Disjoint kept D) (c : AugmentedSelected Z D t kept) :
    (flattenAugmented Z disj c).val ≤ c := by
  rcases c with ⟨⟨C | r,allowed⟩,keep⟩
  · exact Cell.Face.black (Cube.cutFace_face C allowed)
  · exact Cell.Face.red r.1 (RedCube.Face.refl _)

theorem flattenAugmented_monotone (disj : Disjoint kept D) :
    Monotone (flattenAugmented (t := t) Z disj) := by
  rintro ⟨⟨A,fitA⟩,keepA⟩ ⟨⟨B,fitB⟩,keepB⟩ h
  change Cell.Face Z A B at h
  cases h with
  | black face =>
    exact Cell.Face.black (Cube.cutFace_monotone fitA fitB face)
  | red i face => exact Cell.Face.red i face
  | attach i face => exact Cell.Face.attach i ((Cube.cutFace_face _ fitA).trans face)

def augmentedFlatEquivalence (disj : Disjoint kept D) :
    FreeGroupoid (AugmentedSelected Z D t kept) ≌ FreeGroupoid (AugmentedFlat Z D t kept) :=
  ChamberPaths.twoMaps (flattenAugmented_monotone (t := t) Z disj).functor
    (show Monotone (Subtype.val : AugmentedFlat Z D t kept → AugmentedSelected Z D t kept) from
      fun _ _ h => h).functor (flattenAugmented_below Z disj) (fun c => flattenAugmented_below Z disj c.val)

/-- In the real binary cut, the common black cells are exactly
those retaining the fresh cutting direction. -/
theorem common_side_retains {a : Hyperplane X} (fresh : a ∉ D) (c : Stage Z D t) :
    (side Z a 0 c ∧ side Z a 1 c) ↔ retains Z {a} c.val := by
  have eq := Cell.intermediate_intersection Z fresh c.val c.property
  cases c with
  | mk x fits =>
    cases x with
    | inr _ => exact eq
    | inl C =>
      exact eq.trans Finset.singleton_subset_iff.symm

def commonSideFlattenEquivalence {a : Hyperplane X} (fresh : a ∉ D) :
    FreeGroupoid {c : Stage Z D t // side Z a 0 c ∧ side Z a 1 c} ≌
      FreeGroupoid (AugmentedFlat Z D t {a}) := by
  let f (x : {c : Stage Z D t // side Z a 0 c ∧ side Z a 1 c}) :
      AugmentedSelected Z D t {a} := ⟨x.val,(common_side_retains Z fresh x.val).mp x.property⟩
  let g (x : AugmentedSelected Z D t {a}) :
      {c : Stage Z D t // side Z a 0 c ∧ side Z a 1 c} :=
    ⟨x.val,(common_side_retains Z fresh x.val).mpr x.property⟩
  let e := ChamberPaths.twoMaps (show Monotone f from fun _ _ h => h).functor
      (show Monotone g from fun _ _ h => h).functor (fun _ => le_rfl) (fun _ => le_rfl)
  exact e.trans (augmentedFlatEquivalence Z (Finset.disjoint_singleton_left.mpr fresh))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.commonSideFlattenEquivalence
