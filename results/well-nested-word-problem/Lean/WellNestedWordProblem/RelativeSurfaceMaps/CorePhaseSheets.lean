import WellNestedWordProblem.RelativeSurfaceMaps.CircuitPhases
import WellNestedWordProblem.RelativeSurfaceMaps.GraphSheets
import WellNestedWordProblem.RelativeSurfaceMaps.CorePhaseCensus

/-! The sheet of every position of a marked finite core projects to
the sheet of its exact old position. The marked starting stem and any
whole laps are accounted for before reading the final prefix. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks

open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Sheets
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E J K A : Type} {w : Multiword I E} {G : PeripheralGraph w}
variable (mark : CircuitMarking G J) (t : Choice G.src G.dst)
variable {rim : K → FreeGroup A} {f : Hom (fun j => FreeGroup.mk (mark.word j)) rim}
variable {M : CoreModel f.hom.range} (T : PhaseTracks f mark.word M)

private theorem circuit_in_old_loops (j : J) :
    FreeGroup.mk (mark.word j) ∈ G.loopGroup (mark.vertex j) := by
  refine ⟨mark.word j,mark.trace j,?_⟩
  change value FreeGroup.of (mark.word j) = FreeGroup.mk (mark.word j)
  rw [WellNestedWordProblem.BassSerre.CyclicVertex.value_eq,mk_eval]

private theorem prefix_in_old_paths (a : Tag mark.word) :
    FreeGroup.mk ((mark.word a.1).take a.2.val) ∈
      PathValues G.src G.dst id (mark.vertex a.1) (G.vertex (mark.tagVisit a)) := by
  rcases a with ⟨j,k⟩
  refine ⟨(mark.word j).take k.val,mark.tagVisit_prefix j k,?_⟩
  change value FreeGroup.of ((mark.word j).take k.val) = FreeGroup.mk ((mark.word j).take k.val)
  rw [WellNestedWordProblem.BassSerre.CyclicVertex.value_eq,mk_eval]

private theorem coarsen_lift
    (below : f.hom.range ≤ G.loopGroup t.tree.root)
    (turn : ∀ j, f.turn j ∈ PathValues G.src G.dst id t.tree.root (mark.vertex (f.port j)))
    (a : Tag mark.word) (q : Over (f := f) a.1) :
    coarsen below (M.site (T.vertex (T.lift a q))) = G.vertexSheet t (G.vertex (mark.tagVisit a)) := by
  rcases a with ⟨i,k⟩
  rcases q with ⟨⟨j,eq⟩,n⟩
  cases eq
  rw [T.site_lift (fun _ => rfl),coarsen_at]
  have lap : FreeGroup.mk (mark.word (f.port j)) ^ (n.val : ℤ) ∈ G.loopGroup (mark.vertex (f.port j)) :=
    (G.loopGroup (mark.vertex (f.port j))).zpow_mem (circuit_in_old_loops mark (f.port j)) _
  apply G.path_vertexSheet t
  exact product_paths G.src G.dst id (product_paths G.src G.dst id (turn j) lap)
    (prefix_in_old_paths mark ⟨f.port j,k⟩)

/-- The projected sheet of a marked core visit determines its physical
vertex before the replacement, including its original cyclic position. -/
theorem coarsen_visit
    (below : f.hom.range ≤ G.loopGroup t.tree.root)
    (turn : ∀ j, f.turn j ∈ PathValues G.src G.dst id t.tree.root (mark.vertex (f.port j)))
    (s : T.Visit) :
    coarsen below (M.site (T.vertex s)) = G.vertexSheet t (G.vertex (mark.tagVisit (T.phase s))) := by
  obtain ⟨q,hit⟩ := T.recover_lift s
  exact (congrArg (fun p : T.Visit => coarsen below (M.site (T.vertex p))) hit).symm.trans
    (coarsen_lift mark t T below turn (T.phase s) q)

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.coarsen_visit
