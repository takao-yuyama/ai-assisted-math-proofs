import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCutFaces
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRelativeStages

/-! The black part of a partial double-dot chamber retracts onto
the faces with no previously cut axes. The same restriction keeps
the next axis when applied to the black part of an edge space. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotFlatChambers : DecidableEq (Hyperplane X) := Classical.decEq _
variable (D : Finset (Hyperplane X)) (t : Mask X) (kept : Finset (Hyperplane X))

/-- Black cubes in one specified sheet, with a specified set of
axes required to remain present. -/
abbrev Selected := {C : Cube X // PartialSheet C D t ∧ kept ⊆ C.axes}

/-- Cubes in the chamber with all previously cut coordinates fixed. -/
abbrev Flat := {c : Selected D t kept // Disjoint c.val.axes D}

variable {D t kept}

def flatten (disj : Disjoint kept D) (c : Selected D t kept) : Flat D t kept := by
  let C := cutFace c.val c.property.1
  have retains : kept ⊆ C.axes := by
    intro a ha
    change a ∈ c.val.axes \ D
    exact Finset.mem_sdiff.mpr ⟨c.property.2 ha,fun hd => Finset.disjoint_left.mp disj ha hd⟩
  refine ⟨⟨C,cutFace_fits _ _,retains⟩,?_⟩
  change Disjoint (c.val.axes \ D) D
  exact Finset.disjoint_left.mpr (fun _ ha hd => (Finset.mem_sdiff.mp ha).2 hd)

theorem flatten_monotone (disj : Disjoint kept D) :
    Monotone (flatten (t := t) disj) := by
  intro a b order
  exact cutFace_monotone a.property.1 b.property.1 order

theorem flatten_below (disj : Disjoint kept D) (c : Selected D t kept) :
    (flatten disj c).val ≤ c :=
  cutFace_face c.val c.property.1

/-- The retraction preserves the actual groupoids, including their
based groups on every component. -/
def flatEquivalence (disj : Disjoint kept D) :
    FreeGroupoid (Selected D t kept) ≌ FreeGroupoid (Flat D t kept) :=
  ChamberPaths.twoMaps (flatten_monotone (t := t) disj).functor
    (show Monotone (Subtype.val : Flat D t kept → Selected D t kept) from fun _ _ h => h).functor
    (flatten_below disj) (fun x => flatten_below disj x.val)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.flatEquivalence
