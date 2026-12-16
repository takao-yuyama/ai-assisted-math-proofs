import WNSurfaceGraphMaximumReturns
import WNSurfaceGraphIntermediateWords
import WNSurfaceGraphIntermediateSpines
import WNSurfaceGraphBasedCurves
import WNSurfaceGraphReturnPaths
namespace WellNestedWordProblem.GraphPair.Whitehead.Maximum
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning Function
variable {I E:Type} [Fintype I] [Fintype E] {w:Multiword I E} (M:Realization w) (positive:∀j,0<(w j).length)

abbrev BasePieces := (system w).MiddleComponent M.gluing
abbrev BaseBasis (p:BasePieces M) := Basis (system w).firstSite ((system w).lastSite M.gluing) p
abbrev OrbitNames := (j:I)×PeripheralOrbits M j (positive j)
noncomputable def home (q:OrbitNames M positive) := component (system w).firstSite ((system w).lastSite M.gluing) (elevationSite M q.2)
abbrev InPiece (p:BasePieces M) := {q:OrbitNames M positive // home M positive q=p}
noncomputable def basedAt {p:BasePieces M} (q:InPiece M positive p) : p := ⟨elevationSite M q.val.2,q.property⟩
noncomputable def toPeripheral {p:BasePieces M} (q:InPiece M positive p) :=
  stem (system w).firstSite ((system w).lastSite M.gluing) Sigma.fst p (basedAt M positive q)

theorem realizes {p:BasePieces M} (q:InPiece M positive p) :
    ∃g:FreeGroup (BaseBasis M p),(system w).middleEmbedding M.gluing p g=
      toPeripheral M positive q*(value FreeGroup.of (w q.val.1))^(elevationDegree M q.val.2)*(toPeripheral M positive q)⁻¹ := by
  let B:=system w
  let j:=q.val.1
  let c:=q.val.2
  let r:=positiveLap M j (positive j)
  let start:=Ribbon.base r.symm c
  let n:=(w j).length
  let k:=clock r.symm c
  have closed:(forward M)^[n*k] start.val=start.val:=
    return_closes (forward M) (cyclicNext w) Sigma.fst (B.ordinary.cycles_lift M.gluing) (firstTag w j (positive j)) n (row_closes w j (positive j)) c
  let W:=B.journey M.gluing start.val (n*k)
  have path:=B.traced M.gluing start.val (n*k)
  change Trace _ _ start.val.2.val W (((forward M)^[n*k] start.val).2.val) at path
  rw [closed] at path
  obtain ⟨y,hy⟩:=loop_realization B.firstSite (B.lastSite M.gluing) Sigma.fst p (basedAt M positive q) W path
  refine ⟨y,hy.trans ?_⟩
  have word : value (fun e:B.MiddleEdge M.count=>FreeGroup.of e.1) W=(value FreeGroup.of (w j))^k := by
    rw [show value _ W=_ from B.spelling_read M.gluing start.val (n*k)]
    change Ribbon.read (cyclicNext w) (fun t=>lit FreeGroup.of (cyclicDir w t)) start.val.1 (n*k)=_
    have first:start.val.1=firstTag w j (positive j):=start.property
    rw [first,read_repetitions _ _ _ _ (row_closes w j (positive j)),pointed_read]
  rw [word]; rfl

#print axioms realizes
end WellNestedWordProblem.GraphPair.Whitehead.Maximum
