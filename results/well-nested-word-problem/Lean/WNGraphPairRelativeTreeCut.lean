import WNGraphPairStarCharts
import WNGraphPairForestColors

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
variable {B V:Type} [DecidableEq B] [Finite B] (b:B→Bool) (t:Rooted V)
variable [MulAction (FreeGroup B) (Upper t)] (z:Upper t→FreeGroup B)
variable (P:V→Type) (p:∀v,P v→FreeGroup B)

abbrev VertexStar (v:V):= {e:Upper t // incident t e v} ⊕ P v
def starLabel (v:V):VertexStar t P v→FreeGroup B:=Sum.elim (fun e=>z e.val) (p v)

/-- Relative one-endedness in a free marking. Each noncyclic star is
a finite irreducible free group pair with its actual incidence action.
Cyclic stars have at least two flags. Marked external peripherals may
be present, and the edge action has finitely many infinite cyclic edge
orbits. Under these conditions no nonconstant partition of the ambient
free basis can leave all external peripherals uncut. -/
theorem relative_tree_cut {I:Type} [Finite I] (o:I→Upper t)
    (orbits:∀e,∃(i:I)(x:FreeGroup B),x•o i=e) (e₀:Upper t)
    (cyclic:∀e,MulAction.stabilizer (FreeGroup B) e=Subgroup.zpowers (z e))
    (infinite:∀e,¬IsOfFinOrder (z e))
    (charts:∀v,FreeStar (starLabel t z P p v) ∨ CyclicStar (starLabel t z P p v))
    (outside:∀v u,EqualEnds b 1 (p v u)):∃c,∀d:B,b d=c:=by
  classical
  have rule (v:V):StarRule b (starLabel t z P p v):=by
    rcases charts v with f|h
    · exact free_star_rule _ f b
    · exact cyclic_star_rule _ h b
  let red: Set (Upper t):={e|¬EqualEnds b 1 (z e)}
  have finite:red.Finite:=crossing_set_finite b z cyclic o orbits infinite
  have empty:red=∅:=empty_forest t red finite (by
    intro e cut
    let flag:VertexStar t P e.val:=Sum.inl ⟨e,Or.inl rfl⟩
    obtain ⟨u,diff,other⟩:=(rule e.val).another flag cut
    rcases u with d|u
    · refine ⟨d.val,other,fun eq=>diff (congrArg Sum.inl (Subtype.ext eq)),d.property⟩
    · exact (other (outside e.val u)).elim)
  have flat (e:Upper t):EqualEnds b 1 (z e):=by
    by_contra bad
    have mem:e∈red:=bad
    rw [empty] at mem
    exact mem
  apply forest_color b t z cyclic infinite e₀
  intro v
  have all:∀u,EqualEnds b 1 (starLabel t z P p v u):=by rintro (d|u);exact flat d.val;exact outside v u
  obtain ⟨c,cc⟩:=(rule v).constant all
  refine ⟨c,fun e he=>cc (Sum.inl ⟨e,he⟩) ?_⟩
  change z e≠1
  intro one
  exact infinite e (by rw [one];simp)

#print axioms relative_tree_cut
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
