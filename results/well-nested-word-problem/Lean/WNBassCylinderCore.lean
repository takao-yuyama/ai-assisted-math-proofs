import WNBassCylinderOrbits
import WNBassCylinderGerms
import WNBassPrunedTerminal
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors WellNestedWordProblem.BassSerre.Pruning
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.VirtuallyFreeWords
attribute [local instance] WNPlane.projectInstance
variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G}
variable (live:LiveEdges a) (cyclic:CyclicEdges a) (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
local notation "A" => cylinderAction live cyclic m wp
local notation "D" => Cylinders.tree t (direction live)

include cyclic m wp in
theorem surviving_vertex (tf:∀x:G,IsOfFinOrder x→x=1) (bad:¬IsVirtuallyFree G) (nf:¬∃v,∀g,a.act g v=v)
    (v:V) (non:¬IsMulCommutative (Fix a v)) : ¬Terminal D (.inl v):=by
  intro terminal
  obtain ⟨w,edge⟩:=Pruning.neighbor A (Cylinders.no_point live cyclic m wp tf bad nf) (.inl v)
  obtain ⟨_,c,_,rfl⟩|⟨_,_,abs,_⟩:=bipartite _ _ edge
  · let K:=Fix A (.inr c)
    have le:Fix a v≤K:=by
      intro g hg
      have fx:(A).act g (.inl v)=.inl v:=congrArg Sum.inl hg
      have next:=(A).edge g edge
      rw [fx] at next
      exact terminal _ _ next edge
    let _ : IsCyclic K:=center_cyclic live cyclic m wp tf c
    let _ : IsCyclic (Fix a v):=Subgroup.isCyclic_of_le le
    let _ : CommGroup (Fix a v):=IsCyclic.commGroup
    exact non (.of_comm (fun x y=>mul_comm x y))
  · cases abs

abbrev LeafNode:=Node t (direction live)
def keepOld : Set (LeafNode live)
  | .inl v => ¬Terminal D (.inl v)
  | .inr _ => True
theorem cutOld (w:LeafNode live) (h:w∉keepOld live):Terminal D w:=by
  rcases w with v|c
  · exact Classical.not_not.mp h
  · exact (h trivial).elim
theorem stableOld : Stable A (keepOld live):=by
  intro g w h
  rcases w with v|c
  · exact fun t'=>(h ((terminal_move A g (.inl v)).mp t'))
  · trivial
theorem occupiedOld (v:V) (branch:¬Terminal (Cylinders.tree t (direction live)) (.inl v)) : (keepOld live).Nonempty:=⟨.inl v,branch⟩
variable (v:V) (branch:¬Terminal (Cylinders.tree t (direction live)) (.inl v))
noncomputable abbrev trimmed:=Pruning.tree (keepOld live) (occupiedOld live v branch) (cutOld live)
noncomputable abbrev trimmedAction:=Pruning.action A (keepOld live) (occupiedOld live v branch) (cutOld live) (stableOld live cyclic m wp)
local notation "U" => trimmed live v branch
local notation "B" => trimmedAction live cyclic m wp v branch

def keepCenter (w:keepOld live) : Prop:=match w.val with
  | .inl _ => True
  | .inr _ => ¬Terminal U w
theorem cutCenter (w:keepOld live) (bad:¬keepCenter live v branch w):Terminal U w:=by
  cases eq:w.val with
  | inl x=>exact (bad (by simp [keepCenter,eq])).elim
  | inr c=>exact Classical.not_not.mp (by simpa only [keepCenter,eq] using bad)
theorem stableCenter : Stable B (keepCenter live v branch):=by
  intro g w h
  rcases w with ⟨w,hw⟩
  rcases w with x|c
  · trivial
  · exact fun h'=>h ((terminal_move B g _).mp h')
theorem occupiedCenter : Set.Nonempty (keepCenter live v branch):=⟨⟨.inl v,branch⟩,trivial⟩
noncomputable abbrev core:=Pruning.tree (keepCenter live v branch) (occupiedCenter live v branch) (cutCenter live v branch)
noncomputable abbrev coreAction:=Pruning.action B (keepCenter live v branch) (occupiedCenter live v branch) (cutCenter live v branch) (stableCenter live cyclic m wp v branch)

#print axioms surviving_vertex
#print axioms coreAction
end WellNestedWordProblem.BassSerre.Cylinders
