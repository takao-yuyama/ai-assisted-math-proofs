import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedHierarchySides

/-! The middle vertex of the subdivided cut has the stabilizer
of either incident edge, which lies in the corresponding side group. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) (o : V) (j : ReachedCut Z o)
private abbrev root := j.stage.val.root
private abbrev lower := side (D := j.stage.val.cuts) (t := j.stage.val.sheet) Z j.wall 0
private abbrev upper := side (D := j.stage.val.cuts) (t := j.stage.val.sheet) Z j.wall 1

theorem middle_stabilizer_incident_side (faithful : OverlapFaithful Z o)
    (k : Overlap (pull (root Z o j) (lower Z o j)) (pull (root Z o j) (upper Z o j))) :
    letI := reachedCutAction Z o j faithful
    ∃ v : ReachedCutVertex Z o j,
      (reachedCutGraph Z o j).Adj v (.middle k) ∧
      (∀ w : Overlap (pull (root Z o j) (lower Z o j)) (pull (root Z o j) (upper Z o j)), v ≠ .middle w) ∧
      MulAction.stabilizer (reachedStageImage Z o j.stage) (.middle k : ReachedCutVertex Z o j) =
        MulAction.stabilizer (reachedStageImage Z o j.stage) v ⊓
          MulAction.stabilizer (reachedStageImage Z o j.stage) (.middle k : ReachedCutVertex Z o j) := by
  let _ := reachedCutAction Z o j faithful
  let v : ReachedCutVertex Z o j :=
    .left (leftSide (pull (root Z o j) (lower Z o j)) (pull (root Z o j) (upper Z o j)) k)
  refine ⟨v,.left k,?_,?_⟩
  · intro w eq
    let color : ReachedCutVertex Z o j → Bool := CutGraph.value (fun _ => false) (fun _ => false) (fun _ => true)
    exact Bool.false_ne_true (congrArg color eq)
  let χ := cutImageEquiv Z o j faithful
  let r := root Z o j
  let U := lower Z o j
  let W := upper Z o j
  ext x
  have same := left_edge_stabilizer r U W k
  have read := congrArg (fun H : Subgroup (End r) => χ.symm x ∈ H) same
  exact ⟨read.mpr,read.mp⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.middle_stabilizer_incident_side
