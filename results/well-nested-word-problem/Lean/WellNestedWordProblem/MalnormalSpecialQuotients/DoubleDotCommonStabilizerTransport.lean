import WellNestedWordProblem.MalnormalSpecialQuotients.BasedRangeComparison
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotEdgeGroups
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatStabilizer

/-! Transport an edge stabilizer of the actual parent cut to the
physical transverse carrier component in the original deck group. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} (Z : I → Peripheral X)
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}

private abbrev Common (a : Hyperplane X) :=
  fun x : Stage Z D t => side Z a 0 x ∧ side Z a 1 x

def stageAmbientFunctor : FreeGroupoid (Stage Z D t) ⥤ FreeGroupoid (Stage Z ∅ 0) :=
  FreeGroupoid.map (uncut_cell_monotone Z).functor

variable (root : FreeGroupoid (Stage Z D t))
variable (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)

/-- Restrict the ambient deck coordinates to the based subgroup of
the current stage. -/
def stageDeckHom : End root →* End (Cube.Foot (X := X) (o,0)) :=
  (projectedDeckEquiv Z).toMonoidHom.comp (Frames.basedFunctorMap (stageAmbientFunctor Z) start)

variable (fresh : a ∉ D)

/-- The same lifted base cell after flattening and transporting
its route through the comparison of inclusions. -/
def flattenCommonLift (u : Slice (Common (D := D) (t := t) Z a) root) :
    FlatLift (D := D) (t := t) (a := a) (o := o) Z :=
  let mid := FreeGroupoid.mk (projected (Common (D := D) (t := t) Z a) root u)
  let equivalence := realizedCommonEquivalence (t := t) Z fresh
  let σ := commonAmbientComparison (t := t) Z fresh
  pointAt (isFlatCommonFace (D := D) (t := t) (a := a) Z) (AugmentedFoot Z (o,0))
    (equivalence.functor.obj mid) ((start ≫ (stageAmbientFunctor Z).map u.val.route) ≫ σ.inv.app mid)

theorem middle_range_projects (u : Slice (Common (D := D) (t := t) Z a) root) :
    (cutStabilizer root (side Z a 0) (side Z a 1)
      (overlapMiddle root (side Z a 0) (side Z a 1) u)).map (stageDeckHom Z root start) =
    ((basedInclusion (isFlatCommonFace (D := D) (t := t) (a := a) Z) (AugmentedFoot Z (o,0))
      (flattenCommonLift Z root start fresh u)).range).map (projectedDeckEquiv Z).toMonoidHom := by
  let P := side (D := D) (t := t) Z a 0
  let Q := side (D := D) (t := t) Z a 1
  let _ : MulAction (End root) (CutNode root P Q) := deckAction root P Q
  change (MulAction.stabilizer (End root) (overlapMiddle root P Q u)).map (stageDeckHom Z root start) = _
  rw [middle_stabilizer_range,stageDeckHom,←Subgroup.map_map]
  let R := realizedCommonEquivalence (t := t) Z fresh
  let F := fromPart (isFlatCommonFace (D := D) (t := t) (a := a) Z)
  let S := fromPart (Common (D := D) (t := t) Z a)
  let J := stageAmbientFunctor (D := D) (t := t) Z
  let σ : R.functor ⋙ F ≅ S ⋙ J := commonAmbientComparison (t := t) Z fresh
  let mid := FreeGroupoid.mk (projected (Common (D := D) (t := t) Z a) root u)
  have eq := Frames.based_range_comparison R F S J σ (x := mid) u.val.route start
  exact congrArg (fun h => h.map (projectedDeckEquiv Z).toMonoidHom) eq

variable {G : Type} [GroupLaw G] [Fintype L] [Finite V]
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

theorem actual_middle_stabilizer_projects (u : Slice (Common (D := D) (t := t) Z a) root) :
    letI := Cube.edgeLabelAction (D := D) (t := t) o a sy ir
    letI := Cube.redLabelAction o e P
    (cutStabilizer root (side Z a 0) (side Z a 1)
      (overlapMiddle root (side Z a 0) (side Z a 1) u)).map (stageDeckHom Z root start) =
    selectedStabilizer (Cube.transverseGraph (D := D) (t := t) o a e P Z p)
      (Cube.transverse_graph_moves o e P Z p loops_at a sy ir)
      (actualFlatLabel Z sy ir e P p loops_at reach (flattenCommonLift Z root start fresh u)) := by
  let move := projectedDeckEquiv (o := o) Z
  rw [middle_range_projects Z root start fresh u]
  ext g
  obtain ⟨v,rfl⟩ := move.surjective g
  have stable := mem_actual_flat_component_stabilizer Z sy ir e P p loops_at reach
    (flattenCommonLift Z root start fresh u) v
  rw [stable]
  constructor
  · rintro ⟨h,hh,eq⟩
    exact (move.injective eq) ▸ hh
  · intro hh
    exact ⟨v,hh,rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.actual_middle_stabilizer_projects
