import WNSurfaceGraphIntermediateGraph
import WNSurfaceGraphFoldedComponents
namespace WellNestedWordProblem.GraphPair.SplitPattern
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
variable {S E T:Type} (B:SplitPattern S E T) {x:S→ℕ} (g:Gluing B.ordinary.table x)

abbrev MiddleComponent := Cluster (B.firstSite (x:=x)) (B.lastSite g)
noncomputable def middleEmbedding (p:B.MiddleComponent g) : FreeGroup (Basis B.firstSite (B.lastSite g) p)→*FreeGroup E :=
  embedding (l:=fun e=>e.1.1) (localTree _ _ p)

theorem middle_injective [Finite (Vertices x)] (p:B.MiddleComponent g) : Function.Injective (B.middleEmbedding g p) :=
  component_injective (B.middle_folded g) p

variable (o:OrientedLinks (B.middleDiagram g))
noncomputable def fromSite := Ribbon.origin (B.middleSite g)
noncomputable def toSite := Ribbon.destination (B.middleDiagram g) o (B.middleSite g)
noncomputable def atTurn (p:B.Corner x×Bool) := (p.1.2.val,(departing (B.middleDiagram g) o p).2)
noncomputable def atBoundary [Finite (B.Corner x)] (c:Cycles (step (B.middleDiagram g))) := B.atTurn g o (Ribbon.base _ c)
theorem paths_in_middle [Finite (B.Corner x)] (c:Cycles (step (B.middleDiagram g))) :
    Trace (B.fromSite g) (B.toSite g o) (B.atBoundary g o c) (boundaries (B.middleDiagram g) o c) (B.atBoundary g o c) := by
  have path:=along (B.middleDiagram g) o (B.middleSite g) (fun q=>q.2.val) (B.middle_corner g)
  exact rows_trace _ _ _ _ (B.atTurn g o) (fun q=>(path q).1) (fun q=>(path q).2) c

abbrev CoverComponent := Cluster (B.fromSite g) (B.toSite g o)
abbrev CoverAlphabet (c:B.CoverComponent g o) := Basis (B.fromSite g) (B.toSite g o) c
noncomputable def chartHom (c:B.CoverComponent g o) : FreeGroup (B.CoverAlphabet g o c)→*FreeGroup E :=
  embedding (l:=fun e=>e.1.1.1) (localTree _ _ c)

theorem chart_injective [Finite (Vertices x)] (p:B.CoverComponent g o) : Function.Injective (B.chartHom g o p) := by
  have base:Folded (fun e=>B.middleSite g (.inl e)) (fun e=>B.middleSite g (.inr e)) Sigma.fst:=B.middle_folded g
  exact component_injective (Folded.double (B.middleDiagram g) o (B.middleSite g) base) p

#print axioms middle_injective
#print axioms chart_injective
end WellNestedWordProblem.GraphPair.SplitPattern
