import WNSurfaceGraphFoldedExtensions
import WNSurfaceGraphWhiteheadLabels
namespace WellNestedWordProblem.GraphPair.SplitPattern
open WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Spanning
variable {S E T:Type} (B:SplitPattern S E T) {x:S→ℕ} (g:Gluing B.ordinary.table x)

/-- Edges of the immersed intermediate graph Δ. The additional block
coordinate of an edge of the source Λ has been forgotten. -/
abbrev MiddleEdge (x:S→ℕ) := (e:E) × B.ordinary.Sockets x e true
def projection (e:B.Edge x) : B.MiddleEdge x := ⟨e.1,e.2.1⟩
def firstSite (e:B.MiddleEdge x) : Vertices x:=e.2.val
noncomputable def lastSite (e:B.MiddleEdge x) : Vertices x:=((B.ordinary.across g e.1) e.2).val
def dartProjection : Darts (B.Edge x)→Darts (B.MiddleEdge x) := Sum.map B.projection B.projection
noncomputable def middleSite : Darts (B.MiddleEdge x)→Vertices x:=Sum.elim B.firstSite (B.lastSite g)
noncomputable def middleDiagram : Turns (B.Corner x) (B.MiddleEdge x) where
  next:=B.ordinary.cycles g
  dart t b:=B.dartProjection ((B.cornerDiagram g).dart t b)
  follows t:=by
    change _=B.dartProjection ((B.cornerDiagram g).dart ((B.cornerDiagram g).next t) false)
    rw [←(B.cornerDiagram g).follows t]
    cases (B.cornerDiagram g).dart t true <;> rfl

theorem projection_site (q:Darts (B.Edge x)) : B.middleSite g (B.dartProjection q)=(B.incident g q).1 := by cases q <;> rfl

theorem middle_corner (q:B.Corner x) (b:Bool) :
    B.middleSite g ((B.middleDiagram g).dart q b)=q.2.val :=
  (B.projection_site g _).trans (congrArg Sigma.fst (B.turn_at_vertex g q.2 b))

theorem middle_folded : Folded (B.firstSite (x:=x)) (B.lastSite g) Sigma.fst := by
  constructor
  · rintro ⟨e,u⟩ ⟨f,v⟩ rfl eq
    exact congrArg (Sigma.mk e) (Subtype.ext eq)
  · rintro ⟨e,u⟩ ⟨f,v⟩ rfl eq
    exact congrArg (Sigma.mk e) ((B.ordinary.across g e).injective (Subtype.ext eq))

theorem middle_label (q:B.Corner x) (b:Bool) :
    Sum.elim (fun e:B.MiddleEdge x=>(e.1,true)) (fun e=>(e.1,false)) ((B.middleDiagram g).dart q b)=
      turnGerm B.next B.dir (q.1,b) := by
  rw [←B.corner_label g q b]
  change Sum.elim _ _ (B.dartProjection ((B.cornerDiagram g).dart q b))=B.readGerm ((B.cornerDiagram g).dart q b)
  cases (B.cornerDiagram g).dart q b <;> rfl

theorem middle_crossing (o:OrientedLinks (B.middleDiagram g)) (p:B.Corner x×Bool) :
    let s:=crossing (B.middleDiagram g) o p
    (s.1.1.1,s.2)=turnGerm B.next B.dir (p.1.1,p.2) := by
  rw [←B.middle_label g]
  change ((label _ _ ((B.middleDiagram g).dart p.1 p.2,_)).1.1.1,(label _ _ ((B.middleDiagram g).dart p.1 p.2,_)).2)=_
  cases (B.middleDiagram g).dart p.1 p.2 <;> rfl

#print axioms middle_folded
#print axioms middle_crossing
end WellNestedWordProblem.GraphPair.SplitPattern
