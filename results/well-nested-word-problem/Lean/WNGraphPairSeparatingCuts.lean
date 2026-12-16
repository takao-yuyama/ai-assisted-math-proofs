import WNGraphPairPivotDichotomy
import WNGraphPairTwoEdgeCuts

namespace WellNestedWordProblem.GraphPair.Whitehead
variable {I E:Type} [Fintype I] [DecidableEq E] [Nontrivial E]

omit [DecidableEq E] [Nontrivial E] in
/-- The size of a cut counts turn occurrences separately, including
parallel edges and repeated turns in the same boundary circuit. -/
theorem turn_cut_card (w:Multiword I E) (c:Direction E→Bool) :
    cutSize w c=(Finset.univ.filter (fun u:TurnIndex w=>c (endpoints w u).1≠c (endpoints w u).2)).card := by
  classical
  calc
    _ = ∑u:TurnIndex w,crosses c (endpoints w u) := by rw [indexed_sum]; simp [cutSize,edge_mass]
    _ = _ := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro u _
      by_cases eq:c (endpoints w u).1=c (endpoints w u).2 <;> simp [crosses,eq]

/-- Every nontrivial cut of size at most two in a shortest Whitehead
graph of a freely indecomposable pair yields an actual relative cyclic
splitting or the pants pattern. -/
theorem separating_two_turns {w:Multiword I E} (min:Minimal w) (unsplit:¬HasFreeSplitting w)
    (c:Direction E→Bool) (yes:∃d,c d=true) (no:∃d,c d=false) (small:cutSize w c≤2) :
    RelativeAmalgam w ∨ RelativeHNN w ∨ PantsRows w := by
  rcases sparse_cut min c small with ⟨a,ha⟩|⟨inv,_⟩
  · exact rare_pivot w unsplit a ha
  · have oncolour (d:Direction E):sideColor c d.1=c d := by
      obtain ⟨e,s⟩:=d
      cases s with
      | false => exact inv (e,false)
      | true => rfl
    obtain ⟨p,hp⟩:=yes
    obtain ⟨q,hq⟩:=no
    exact (amalgam_or_pants w unsplit c inv small ⟨p.1,(oncolour p).trans hp⟩ ⟨q.1,(oncolour q).trans hq⟩).elim
      Or.inl (fun pants=>Or.inr (Or.inr pants))

/-- Removing one vertex and one indexed edge disconnects the
Whitehead graph. Choose the side avoiding the inverse vertex. -/
theorem separating_vertex_and_edge {w:Multiword I E} (min:Minimal w) (unsplit:¬HasFreeSplitting w)
    (a:Direction E) (K:Direction E→Bool) (present:∃d,K d=true) (out:K a=false) (op:K (opposite a)=false)
    (edge:TurnIndex w) (apart:∀u:TurnIndex w,u≠edge → (endpoints w u).1≠a → (endpoints w u).2≠a →
      K (endpoints w u).1=K (endpoints w u).2) :
    RelativeAmalgam w ∨ RelativeHNN w ∨ PantsRows w := by
  apply separating_two_turns min unsplit K present ⟨a,out⟩
  rw [turn_cut_card]
  exact two_edge_cut min a K out op edge apart

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.separating_vertex_and_edge
