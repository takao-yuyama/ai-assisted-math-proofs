import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfold
import WNGraphPairWhiteheadSeparation

/-! Use the two actual arms of a cut to ensure that both copies of
the duplicated edge are traversed after unfolding. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {G : PeripheralGraph w}

/-- Each geometric edge occurs in the peripheral trace of some visit. -/
def EdgesRead (G : PeripheralGraph w) : Prop := ∀ e : G.E', ∃ s : G.Visit, (G.dart s).1 = e

namespace TurnPartition

variable {a : Lit G.E'} (C : TurnPartition G a)

theorem lift_at_split (f : WellNestedWordProblem.GraphPair.Flag G.Visit) (hit : G.flagDart f = a) (b : Bool)
    (color : C.side (G.flagDart (turnMate f)) = b) :
    (C.liftFlag f).1 = if b then none else some a.1 := by
  classical
  have copy := (C.copyColor_at f hit).trans color
  cases b <;> simp [liftFlag,hit,copy]

theorem lift_away (f : WellNestedWordProblem.GraphPair.Flag G.Visit) (notSplit : (G.flagDart f).1 ≠ a.1) :
    (C.liftFlag f).1 = some (G.flagDart f).1 := by
  classical
  simp [liftFlag,notSplit]

/-- Actual flags of both colours force the old and new copies of the
edge to survive, and every other edge keeps its old visits. -/
theorem reads_graph (read : G.EdgesRead)
    (arms : ∀ b : Bool, ∃ f : WellNestedWordProblem.GraphPair.Flag G.Visit,
      G.flagDart f = a ∧ C.side (G.flagDart (turnMate f)) = b) :
    C.graph.EdgesRead := by
  classical
  have read_copy (b : Bool) : ∃ s : C.graph.Visit,
      (C.graph.dart s).1 = (if b then none else some a.1 : Option G.E') := by
    obtain ⟨f, hit, color⟩ := arms b
    obtain ⟨s, seen⟩ := C.graph.flag_edge f
    rw [C.graph_flag] at seen
    exact ⟨s,seen.trans (C.lift_at_split f hit b color)⟩
  intro e
  change Option G.E' at e
  rcases e with _ | edge
  · exact read_copy true
  · by_cases eq : edge = a.1
    · subst edge
      exact read_copy false
    · obtain ⟨s,seen⟩ := read edge
      refine ⟨s,?_⟩
      change (C.liftFlag (s,true)).1 = some edge
      rw [C.lift_away (s,true) (fun hit => eq (seen.symm.trans hit))]
      exact congrArg some seen

section

variable [Fintype I] {v : G.V} {q : G.Darts v}

noncomputable def localSide (cut : (G.localPiece v).Cut q) (d : Lit G.E') : Bool := by
  classical
  exact if h : ∃ f : WellNestedWordProblem.GraphPair.Flag G.Visit, G.vertex f.1 = v ∧ G.flagDart f = d
    then cut.side ⟨d,h⟩ else false

theorem localSide_on (cut : (G.localPiece v).Cut q) (d : G.Darts v) :
    localSide cut d.val = cut.side d := by
  classical
  simp [localSide,d.property]

theorem endpoint_visit (t : Tag w) (h : t ∈ (G.localPiece v).used) (b : Bool) :
    ((G.localPiece v).endpoint t h b).val = G.flagDart (G.visitOf v t h,b) := rfl

/-- A cut of a physical Whitehead piece supplies the turn partition
used by the graph move. -/
noncomputable def ofCut (cut : (G.localPiece v).Cut q) : TurnPartition G q.val where
  side := localSide cut
  agrees s site l r := by
    have at_v : G.vertex s = v := site.trans (G.dart_origin v q)
    let t := G.phase s
    let h : t ∈ (G.localPiece v).used := G.mem_used.mpr ⟨s,at_v,rfl⟩
    have owner (b : Bool) : ((G.localPiece v).endpoint t h b).val = G.flagDart (s,b) :=
      (endpoint_visit t h b).trans
        (congrArg (fun u => G.flagDart (u,b)) (G.visit_eq v t h s at_v rfl))
    have without_false : (G.localPiece v).endpoint t h false ≠ q :=
      fun eq => r ((owner false).symm.trans (congrArg Subtype.val eq))
    have without_true : (G.localPiece v).endpoint t h true ≠ q :=
      fun eq => l ((owner true).symm.trans (congrArg Subtype.val eq))
    have getSide (b : Bool) :
        localSide cut (G.flagDart (s,b)) = cut.side ((G.localPiece v).endpoint t h b) :=
      (congrArg (localSide cut) (owner b).symm).trans
        (localSide_on cut ((G.localPiece v).endpoint t h b))
    exact (getSide true).trans
      ((cut.constant t h without_false without_true).symm.trans (getSide false).symm)

theorem ofCut_arms (cut : (G.localPiece v).Cut q) (b : Bool) :
    ∃ f : WellNestedWordProblem.GraphPair.Flag G.Visit, G.flagDart f = q.val ∧
      (ofCut cut).side (G.flagDart (turnMate f)) = b := by
  obtain ⟨t,h,d,hit,_,colored⟩ := cut.arm b
  refine ⟨(G.visitOf v t h,d),(endpoint_visit t h d).symm.trans (congrArg Subtype.val hit),?_⟩
  change localSide cut (G.flagDart (G.visitOf v t h,!d)) = b
  exact (congrArg (localSide cut) (endpoint_visit t h (!d)).symm).trans
    ((localSide_on cut ((G.localPiece v).endpoint t h (!d))).trans colored)

theorem ofCut_reads (cut : (G.localPiece v).Cut q) (read : G.EdgesRead) :
    (ofCut cut).graph.EdgesRead :=
  (ofCut cut).reads_graph read (ofCut_arms cut)

end
end TurnPartition
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.reads_graph
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.ofCut_reads
