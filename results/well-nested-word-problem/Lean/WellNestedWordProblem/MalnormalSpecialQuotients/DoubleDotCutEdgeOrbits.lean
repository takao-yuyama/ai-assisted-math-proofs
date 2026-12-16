import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCutOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotEdgeGroups

/-! A finite set of representatives of the common components
supplies representatives of all incidence edges in the cut tree. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph
noncomputable section

variable {C : Type} [Preorder C] (o : FreeGroupoid C) (P Q : C → Prop)

private abbrev choices := Overlap (pull o P) (pull o Q)
private abbrev leftNode (u : choices o P Q) : CutNode o P Q :=
  .left (leftSide (pull o P) (pull o Q) u)
private abbrev rightNode (u : choices o P Q) : CutNode o P Q :=
  .right (rightSide (pull o P) (pull o Q) u)
private abbrev centerNode (u : choices o P Q) : CutNode o P Q := .middle u

private theorem move_left_node (g : End o) (u : choices o P Q) :
    move o P Q g (leftNode o P Q u) =
      leftNode o P Q (movePart o (fun x => P x ∧ Q x) g u) := by
  induction u using Quot.ind with
  | _ x => rfl

private theorem move_right_node (g : End o) (u : choices o P Q) :
    move o P Q g (rightNode o P Q u) =
      rightNode o P Q (movePart o (fun x => P x ∧ Q x) g u) := by
  induction u using Quot.ind with
  | _ x => rfl

private theorem move_center_node (g : End o) (u : choices o P Q) :
    move o P Q g (centerNode o P Q u) =
      centerNode o P Q (movePart o (fun x => P x ∧ Q x) g u) := rfl

private def aroundEdges (u : choices o P Q) : Finset (CutNode o P Q × CutNode o P Q) := by
  classical
  exact {(leftNode o P Q u,centerNode o P Q u),(centerNode o P Q u,leftNode o P Q u),
    (rightNode o P Q u,centerNode o P Q u),(centerNode o P Q u,rightNode o P Q u)}

theorem cut_edge_orbits [Finite C] :
    ∃ A : Finset (CutNode o P Q × CutNode o P Q), ∀ x y, (Cut o P Q).Adj x y →
      ∃ g : End o, (move o P Q g x,move o P Q g y) ∈ A := by
  classical
  obtain ⟨R,reps⟩ := part_orbits o (fun x => P x ∧ Q x)
  refine ⟨R.biUnion (aroundEdges o P Q),?_⟩
  intro x y adjacent
  cases adjacent with
  | left u =>
    obtain ⟨g,hit⟩ := reps u
    refine ⟨g,Finset.mem_biUnion.mpr ⟨_,hit,?_⟩⟩
    change (move o P Q g (leftNode o P Q u),move o P Q g (centerNode o P Q u)) ∈ _
    simp [move_left_node,move_center_node,aroundEdges]
  | right u =>
    obtain ⟨g,hit⟩ := reps u
    refine ⟨g,Finset.mem_biUnion.mpr ⟨_,hit,?_⟩⟩
    change (move o P Q g (rightNode o P Q u),move o P Q g (centerNode o P Q u)) ∈ _
    simp [move_right_node,move_center_node,aroundEdges]
  | fromLeft u =>
    obtain ⟨g,hit⟩ := reps u
    refine ⟨g,Finset.mem_biUnion.mpr ⟨_,hit,?_⟩⟩
    change (move o P Q g (centerNode o P Q u),move o P Q g (leftNode o P Q u)) ∈ _
    simp [move_left_node,move_center_node,aroundEdges]
  | fromRight u =>
    obtain ⟨g,hit⟩ := reps u
    refine ⟨g,Finset.mem_biUnion.mpr ⟨_,hit,?_⟩⟩
    change (move o P Q g (centerNode o P Q u),move o P Q g (rightNode o P Q u)) ∈ _
    simp [move_right_node,move_center_node,aroundEdges]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover.cut_edge_orbits
