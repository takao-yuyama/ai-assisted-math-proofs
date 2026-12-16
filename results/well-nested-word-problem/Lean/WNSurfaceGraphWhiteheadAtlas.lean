import WNSurfaceGraphCircularWhitehead
import WNSurfaceGraphRibbonQuadratic
import WNGraphPairAdmissibleMaximum
namespace WellNestedWordProblem.GraphPair.SplitPattern
open WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {S E T:Type} (B:SplitPattern S E T) {x:S→ℕ} (g:Gluing B.ordinary.table x)
variable (circle:∀v,Nonempty (B.LinkCircle g v))

/-- The orientation double of the assembled graph has boundary cycles
in which each signed lifted edge occurs exactly once. -/
theorem lifted_quadratic [Finite (B.Corner x)] :
    Function.Bijective (letterAt (boundaries (B.cornerDiagram g) (B.orientLinks g circle))) :=
  quadratic _ _

/-- The lifted word is continuous in the assembled graph, also in its
sheet coordinate. This compares actual endpoints of successive edges. -/
theorem lifted_tracks (p:B.Corner x×Bool) :
    let C:=B.cornerDiagram g
    let o:=B.orientLinks g circle
    (B.incident g (reverseDart C o (departing C o p)).1,(reverseDart C o (departing C o p)).2)=
    (B.cornerSite (step C p).1,(departing C o (step C p)).2) :=
  tracks _ _ _ _ (fun t b=>B.turn_at_vertex g t.2 b) p

end WellNestedWordProblem.GraphPair.SplitPattern
namespace WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Schreier
variable {I E:Type} [Fintype I] [Fintype E] {w:Multiword I E}

theorem Maximum.quadratic (h:Maximum w) (circle:∀v,Nonempty ((system w).LinkCircle h.gluing v)) :
    Function.Bijective (letterAt (boundaries ((system w).cornerDiagram h.gluing)
      ((system w).orientLinks h.gluing circle))) :=
  (system w).lifted_quadratic h.gluing circle

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.Maximum.quadratic
