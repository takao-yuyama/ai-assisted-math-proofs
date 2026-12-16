import WellNestedWordProblem.RelativeSurfaceMaps.MatchedForest

/-! Edge and incidence data of a partial matching realized over an
actual Bass--Serre tree. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

open Function MullerSchupp.GroupTree WellNestedWordProblem.BassSerre
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable {d : Domain a} {M : PartialMatching d} (B : Placement M)

private abbrev sourcePoint (d : Domain a) (q : EdgeClass a) := (representative d q).src
private abbrev targetPoint (d : Domain a) (q : EdgeClass a) := (representative d q).dst
local notation "leftEnd" => sourcePoint d
local notation "rightEnd" => targetPoint d
local notation "Tree" => WellNestedWordProblem.Geometry.TreeSplitting.graph t

/-- Each retained edge uses exactly one of the prescribed lifts at
the chosen base representative. -/
theorem adjacency_at_representative (no : NoInversion a) (q : EdgeClass a) (s : B.Sheet) :
    (B.lifted s).Adj (representative d q).src (representative d q).dst ↔ s ∈ B.allowed q := by
  letI := vertexMulAction a
  letI := B.sheetAction
  have preserve : WNPlane.TreeAction.Preserves G Tree := fun g _ _ adj => a.edge g adj
  exact exact_lift leftEnd rightEnd B.allowed Tree preserve (fun r => (representative d r).edge)
    (representatives_same_orbit d) (representatives_no_reverse d no)
    (fun r g fixed => B.sheet_fixed (representative d r).src g fixed) q s

/-- A copied vertex keeps precisely the incidences listed in the
partial matching at the initial end of the edge. -/
theorem left_retains (no : NoInversion a) (q : EdgeClass a) (c : M.VertexCopy (sourceOrbit d q)) :
    (B.lifted (B.frame (representative d q).src (B.mark _ c))).Adj
      (representative d q).src (representative d q).dst ↔ c ∈ Set.range (M.left q) := by
  rw [B.adjacency_at_representative no]
  constructor
  · rintro ⟨i, eq⟩
    exact ⟨i, B.unique _ ((B.frame (representative d q).src).injective eq)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

/-- The same criterion at the terminal end, using the other half of
the matching. The statement also applies to base loops. -/
theorem right_retains (no : NoInversion a) (q : EdgeClass a) (c : M.VertexCopy (targetOrbit d q)) :
    (B.lifted (B.frame (representative d q).dst (B.mark _ c))).Adj
      (representative d q).dst (representative d q).src ↔ c ∈ Set.range (M.right q) := by
  rw [SimpleGraph.adj_comm, B.adjacency_at_representative no]
  constructor
  · rintro ⟨i, eq⟩
    have same := (B.glued q i).symm.trans eq
    exact ⟨i, B.unique _ ((B.frame (representative d q).dst).injective same)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, B.glued q i⟩

abbrev Edges : Type :=
  letI := vertexMulAction a
  letI := B.sheetAction
  RetainedEdge (G := G) leftEnd rightEnd B.allowed

@[instance_reducible] def edgeAction : MulAction G B.Edges :=
  letI := vertexMulAction a
  letI := B.sheetAction
  retainedEdgeAction (G := G) leftEnd rightEnd B.allowed

/-- The edge orbits are indexed by the base edges and their prescribed
copies, even when the two ends lie in the same vertex orbit. -/
def edgeOrbits :
    letI := B.edgeAction
    (Σ q, M.EdgeCopy q) ≃ MulAction.orbitRel.Quotient G B.Edges := by
  letI := vertexMulAction a
  letI := B.sheetAction
  exact retainedEdgeOrbits leftEnd rightEnd B.edgeSheet B.edgeSheet_injective
    (representatives_same_orbit d) (fun q g fixed => B.sheet_fixed (representative d q).src g fixed)

/-- The selected orientations describe the actual undirected edges
of the retained forest. -/
def edgeGeometry (no : NoInversion a) : B.Edges ≃ B.forest.edgeSet := by
  letI := vertexMulAction a
  letI := B.sheetAction
  have preserve : WNPlane.TreeAction.Preserves G Tree := fun g _ _ adj => a.edge g adj
  exact retainedEdgeGeometry leftEnd rightEnd B.allowed (representatives_no_reverse d no)
    Tree preserve (fun q => (representative d q).edge) B.frame B.keep B.retained_edge_ends

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.left_retains
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.edgeOrbits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.edgeGeometry
