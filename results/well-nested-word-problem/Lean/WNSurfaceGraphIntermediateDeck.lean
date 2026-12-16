import WNSurfaceGraphIntermediateGraph
import WNSurfaceGraphFoldedPaths
import WNSurfaceGraphCyclicRead
namespace WellNestedWordProblem.GraphPair.SplitPattern
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Spanning Function
variable {S E T:Type} (B:SplitPattern S E T) {x:S→ℕ} [Finite (Vertices x)] (g:Gluing B.ordinary.table x)

noncomputable def deck : FreeGroup E→*Equiv.Perm (Vertices x) := FreeGroup.lift (move (B.middle_folded g))

theorem deck_across (e:B.MiddleEdge x) : B.deck g (FreeGroup.of e.1) (B.lastSite g e)=B.firstSite e := by
  rw [deck,FreeGroup.lift_apply_of]; exact ((B.middle_folded g).moves e.1).choose_spec e rfl

theorem deck_dart (d:Darts (B.MiddleEdge x)) :
    B.deck g (lit FreeGroup.of (Sum.elim (fun e:B.MiddleEdge x=>(e.1,true)) (fun e=>(e.1,false)) d))
      (B.middleSite g d.swap)=B.middleSite g d := by
  cases d with
  | inl e=>exact B.deck_across g e
  | inr e=>
    change B.deck g (FreeGroup.of e.1)⁻¹ (B.firstSite e)=B.lastSite g e
    rw [map_inv]; exact (B.deck g (FreeGroup.of e.1)).symm_apply_eq.mpr (B.deck_across g e).symm

theorem deck_turn (q:B.Corner x) :
    B.deck g (lit FreeGroup.of (B.dir q.1)) ((B.ordinary.cycles g q).2.val)=q.2.val := by
  have eq:=B.deck_dart g ((B.middleDiagram g).dart q true)
  rw [(B.middleDiagram g).follows,B.middle_corner g,B.middle_corner g,B.middle_label g] at eq
  exact eq

theorem deck_walk (n:ℕ) (q:B.Corner x) :
    B.deck g (read B.next (fun t=>lit FreeGroup.of (B.dir t)) q.1 n)
      (((B.ordinary.cycles g)^[n] q).2.val)=q.2.val := by
  induction n generalizing q with
  | zero=>rw [Ribbon.read,map_one]; rfl
  | succ n ih=>
    rw [Ribbon.read,map_mul,Equiv.Perm.mul_apply,iterate_succ_apply]
    have tail:=ih ((B.ordinary.cycles g) q)
    exact (congrArg (B.deck g (lit FreeGroup.of (B.dir q.1))) tail).trans (B.deck_turn g q)

#print axioms deck_walk
end WellNestedWordProblem.GraphPair.SplitPattern
