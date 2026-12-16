import WellNestedWordProblem.RelativeSurfaceMaps.ComponentEdges
import WellNestedWordProblem.RelativeSurfaceMaps.ReplacementStars

/-! The incidence orbits that survive the replacement come from
actual neighbors in the connected component containing the copy. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable {d : Domain a} {M : PartialMatching d} (B : Placement M) (c : B.Components)

theorem component_lifted_neighbor (v : c) {y : V}
    (h : (B.lifted v.val.val.1).Adj (B.baseVertex c v) y) :
    ∃ w : c, (B.componentTree c).Adj v w ∧ B.baseVertex c w = y := by
  let _ := vertexMulAction a
  let _ := B.sheetAction
  have keep : (v.val.val.1, y) ∈ retained (G := G) B.frame B.keep := by
    rcases h with direct | reverse
    · let e : B.Edges := ⟨(v.val.val.1, v.val.val.2, y), direct⟩
      exact (B.retained_edge_ends e).2
    · let e : B.Edges := ⟨(v.val.val.1, y, v.val.val.2), reverse⟩
      exact (B.retained_edge_ends e).1
  let w : B.Vertices := ⟨(v.val.val.1, y), keep⟩
  have adjacency : B.forest.Adj v.val w := ⟨rfl, h⟩
  have same : B.forest.connectedComponentMk w = c :=
    (SimpleGraph.ConnectedComponent.sound adjacency.symm.reachable).trans v.property
  exact ⟨⟨w, same⟩, (B.component_adj c _ _).mpr adjacency, rfl⟩

theorem component_sheet_coordinate (v : c) :
    ∃ x : M.VertexCopy (orbitOf a (B.baseVertex c v)),
      v.val.val.1 = B.frame (B.baseVertex c v) (B.mark (orbitOf a (B.baseVertex c v)) x) := by
  have mem := v.val.property
  change (B.frame (B.baseVertex c v)).symm v.val.val.1 ∈
    Set.range (B.mark (orbitOf a (B.baseVertex c v))) at mem
  obtain ⟨x, eq⟩ := mem
  exact ⟨x, (B.frame (B.baseVertex c v)).symm.injective
    ((B.frame (B.baseVertex c v)).symm_apply_apply (B.mark _ x) |>.trans eq).symm⟩

/-- At any vertex of the actual component the retained port is
represented by the translate of its based germ. -/
theorem component_germ (no : NoInversion a) (v : c) (x : M.VertexCopy (orbitOf a (B.baseVertex c v)))
    (sheet : v.val.val.1 = B.frame (B.baseVertex c v) (B.mark _ x))
    (p : Ports d (orbitOf a (B.baseVertex c v))) :
    x ∈ M.retainedAt p ↔
      ∃ w : c, (B.componentTree c).Adj v w ∧
        B.baseVertex c w = a.act (coord d (B.baseVertex c v)) (germ d (orbitOf a (B.baseVertex c v)) p).dst := by
  letI := vertexMulAction a
  letI := B.sheetAction
  let y := B.baseVertex c v
  let o := orbitOf a y
  let g := coord d y
  let s := B.frame (d.point o) (B.mark o x)
  have base : a.act g (d.point o) = y := locates d y
  have sheet_move : B.action g s = v.val.val.1 := by
    exact (B.frame_move g (d.point o) (B.mark o x)).trans
      (((congrArg (fun u => B.frame u (B.mark o x)) base).trans sheet.symm))
  have travel := B.lifted_move_iff g s (d.point o) (germ d o p).dst
  rw [base, sheet_move] at travel
  have keep := travel.trans (B.keeps_germ no o p x)
  constructor
  · intro mem
    exact B.component_lifted_neighbor c v (keep.mpr mem)
  · rintro ⟨w, hw, eq⟩
    apply keep.mp
    rw [← eq]
    have adj : B.forest.Adj v.val w.val := (B.component_adj c _ _).mp hw
    exact adj.2

theorem component_has_edge (no : NoInversion a)
    (atLeastOne : ∀ o (x : M.VertexCopy o), ∃ p : Ports d o, x ∈ M.retainedAt p) :
    Nonempty (Upper (B.componentTree c)) := by
  let v := B.componentRoot c
  obtain ⟨x, sheet⟩ := B.component_sheet_coordinate c v
  obtain ⟨p, keep⟩ := atLeastOne (orbitOf a (B.baseVertex c v)) x
  obtain ⟨w, adj, _⟩ := (B.component_germ c no v x sheet p).mp keep
  obtain ⟨e, _⟩ := endpoints (B.componentTree c) adj
  exact ⟨e⟩

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.component_germ
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.component_has_edge
