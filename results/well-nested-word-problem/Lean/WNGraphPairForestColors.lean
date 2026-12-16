import WNGraphPairMonochromeAxes
import WNGraphPairCrossingForest

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
variable {B V:Type} [DecidableEq B] (b:B→Bool) (t:Rooted V)
variable [MulAction (FreeGroup B) (Upper t)] (z:Upper t→FreeGroup B)
variable (cyclic:∀e,MulAction.stabilizer (FreeGroup B) e=Subgroup.zpowers (z e))
variable (infinite:∀e,¬IsOfFinOrder (z e))

theorem same_along_parent (v:V→Bool)
    (edge:∀e:Upper t,v e.val=v (t.parent e.val)):∀p,v p=v t.root:=by
  intro p
  induction h:t.height p using Nat.strong_induction_on generalizing p with
  | h n ih=>
    by_cases root:p=t.root
    · rw [root]
    · have lower:=t.lower p root
      exact (edge ⟨p,root⟩).trans (ih (t.height (t.parent p)) (by omega) _ rfl)

include cyclic infinite in
/-- Once each vertex sees just one colour at the ends of all its
incident edge groups, connectedness propagates this colour to every
translate of one edge. Thus the ambient basis has only one colour. -/
theorem forest_color [Finite B] (e₀:Upper t)
    (atVertex:∀v:V,∃c,∀e:Upper t,incident t e v →
      PositiveEnd b (z e) c ∧ PositiveEnd b (z e)⁻¹ c):
    ∃c,∀d:B,b d=c:=by
  classical
  choose c prop using atVertex
  have same:=same_along_parent t c (fun e=>end_unique ((prop _ e (Or.inl rfl)).1) ((prop _ e (Or.inr rfl)).1))
  refine ⟨c t.root,color_of_conjugates b (z e₀) (fun eq=>infinite e₀ (by rw [eq];simp)) _ ?_⟩
  intro g
  let y:=g•e₀
  have ends:=prop y.val y (Or.inl rfl)
  rw [same y.val] at ends
  rcases generators_move z cyclic infinite e₀ g with eq|eq
  · exact eq ▸ ends.1
  · exact eq ▸ ends.2

#print axioms forest_color
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
