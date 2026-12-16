import WNSurfaceGraphWhiteheadAtlas
namespace WellNestedWordProblem.GraphPair.SplitPattern
open WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Polygon
variable {S E T:Type} (B:SplitPattern S E T) {x:S→ℕ} (g:Gluing B.ordinary.table x)
def readGerm : Darts (B.Edge x)→Direction E := Sum.elim (fun e=>(e.1,true)) (fun e=>(e.1,false))

theorem actual_labels (d:Darts (B.Edge x)) : B.rawLabel (B.rawGerms g d)=B.readGerm d := by
  cases d with
  | inl e=>exact e.2.2.property
  | inr e=>
    let b:=((B.reverseGerms g) e).2.2
    exact b.property

theorem corner_label (t:B.Corner x) (side:Bool) :
    B.readGerm ((B.cornerDiagram g).dart t side)=turnGerm B.next B.dir (t.1,side) := by
  rw [←B.actual_labels g]
  change B.rawLabel (B.rawGerms g ((B.rawGerms g).symm (B.rawTurn t.2 side)))=_
  rw [Equiv.apply_symm_apply]
  exact ((B.core t.2.val.1).property (t.1,side) t.2.property).2.2

variable (o:OrientedLinks (B.cornerDiagram g))
theorem crossing_label (p:B.Corner x×Bool) :
    let s:=crossing (B.cornerDiagram g) o p
    (s.1.1.1,s.2)=turnGerm B.next B.dir (p.1.1,p.2) := by
  rw [←B.corner_label g]
  change ((label _ _ ((B.cornerDiagram g).dart p.1 p.2,_)).1.1.1,(label _ _ ((B.cornerDiagram g).dart p.1 p.2,_)).2)=_
  cases (B.cornerDiagram g).dart p.1 p.2 <;> rfl

theorem step_lies_over (p:B.Corner x×Bool) :
    ((step (B.cornerDiagram g) p).1.1,(step (B.cornerDiagram g) p).2)=
      ((if p.2 then B.next p.1.1 else B.next.symm p.1.1),p.2) := by
  obtain ⟨t,b⟩:=p
  cases b <;> rfl

#print axioms crossing_label
end WellNestedWordProblem.GraphPair.SplitPattern
