import WNSurfaceGraphIntermediateGraph
import WNSurfaceGraphSpineWalks
import WNSurfaceGraphCyclePowers
namespace WellNestedWordProblem.GraphPair.SplitPattern
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Spanning Function
variable {S E T:Type} (B:SplitPattern S E T) {x:S→ℕ} (g:Gluing B.ordinary.table x)
def dartLetter {L:Type} : Darts L→Lit L:=Sum.elim (fun e=>(e,true)) (fun e=>(e,false))
noncomputable def physical (q:B.Corner x) := dartLetter ((B.middleDiagram g).dart q true)
noncomputable def journey (q:B.Corner x) (n:ℕ) := List.ofFn (fun i:Fin n=>B.physical g ((B.ordinary.cycles g)^[i.val] q))
theorem at_first (d:Darts (B.MiddleEdge x)) :
    initialEnd B.firstSite (B.lastSite g) (dartLetter d)=B.middleSite g d := by cases d <;> rfl
theorem at_last (d:Darts (B.MiddleEdge x)) :
    initialEnd B.firstSite (B.lastSite g) (Polygon.flip (dartLetter d))=B.middleSite g d.swap := by cases d <;> rfl

theorem traced (q:B.Corner x) (n:ℕ) : Trace B.firstSite (B.lastSite g) q.2.val (B.journey g q n) (((B.ordinary.cycles g)^[n] q).2.val) := by
  apply read_path B.firstSite (B.lastSite g) (B.ordinary.cycles g) (B.physical g) (fun p=>p.2.val)
  · intro p; exact (B.at_first g _).trans (B.middle_corner g _ _)
  · intro p; rw [physical,B.at_last g,(B.middleDiagram g).follows,B.middle_corner g]; rfl

theorem raw_label (q:B.Corner x) :
    ((B.physical g q).1.1,(B.physical g q).2)=B.dir q.1 := by
  have h:=B.middle_label g q true
  change _=B.dir q.1 at h
  rw [←h]
  unfold physical; cases (B.middleDiagram g).dart q true <;> rfl

theorem spelling_read (q:B.Corner x) (n:ℕ) :
    value (fun e:B.MiddleEdge x=>FreeGroup.of e.1) (B.journey g q n)=Ribbon.read B.next (fun t=>lit FreeGroup.of (B.dir t)) q.1 n := by
  induction n generalizing q with
  | zero=>rfl
  | succ n ih=>
    have list : B.journey g q (n+1)=B.physical g q :: B.journey g ((B.ordinary.cycles g) q) n := by
      simp only [journey,List.ofFn_succ,Fin.val_succ,iterate_succ_apply,Fin.val_zero,iterate_zero_apply]
    rw [list,val_cons,ih,Ribbon.read]
    exact congrArg₂ (·*·) (congrArg (lit FreeGroup.of) (B.raw_label g q)) rfl

#print axioms spelling_read
end WellNestedWordProblem.GraphPair.SplitPattern
