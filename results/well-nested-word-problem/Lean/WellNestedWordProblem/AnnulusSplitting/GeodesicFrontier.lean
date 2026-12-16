import WellNestedWordProblem.AnnulusSplitting.GeodesicClosed
import WNGraphFiniteCutReplacement

/-! Compactness of a positioned trace can be read from the vertices on
the frontier of its cut. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGeodesicFrontier {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {A : Set (V × Geometry.Schreier.Vertex a)}

/-- The positioned trace is compact exactly when the graph frontier is finite. -/
theorem isCompact_cutGeodesicTrace_iff_frontier_finite (p : CutEdge v a A → EdgePosition) :
    IsCompact (cutGeodesicTrace v a p) ↔ (frontier (liftedGraph v a) A).Finite := by
  constructor
  · intro compact
    let _ := graphLocallyFinite v a
    obtain ⟨F,cover⟩ := finite_active_vertices v a compact
    apply (closedNeighborhood_finite (D := liftedGraph v a) F.finite_toSet).subset
    intro y boundary
    obtain ⟨x,hit,active⟩ := (mem_frontier_iff_active_on_cutGeodesicTrace v a p y).mp boundary
    obtain ⟨z,hz,atZ⟩ := cover x hit
    by_cases same : z.1 = y.1
    · exact (activeVertex_injective v a atZ active same) ▸ mem_closedNeighborhood_of_mem hz
    · exact mem_closedNeighborhood_of_adj hz (activeVertex_adj v a atZ active same)
  · intro finite
    simpa only [inter_self] using isCompact_cutGeodesicTrace_inter_of_finite_frontier v a p p
      (by simpa only [inter_self] using finite)

variable {S : Set (V × Geometry.Schreier.Vertex a)}

omit [Fintype V] in
theorem infinite_frontier_regularCutSide
    (live : Function.Injective (fun z : ℤ => a^z)) (e : RegularCutEdge v a S) :
    (frontier (liftedGraph v 1) (regularCutSide v a S)).Infinite := by
  let y : ℤ → V × Geometry.Schreier.Vertex (1 : G) := fun n => translateVertex (a^n) e.val.1
  have injective : Function.Injective y := by
    intro n m same
    have free (s : Geometry.Schreier.Vertex (1 : G))
        (sheets : translateIdentity (a^n) s = translateIdentity (a^m) s) : n = m := by
      induction s using Quotient.inductionOn with
      | _ t =>
        change Geometry.Schreier.vertex 1 (a^n*t) = Geometry.Schreier.vertex 1 (a^m*t) at sheets
        exact live (mul_right_cancel (identityCoset_injective sheets))
    exact free e.val.1.2 (congrArg Prod.snd same)
  apply (infinite_range_of_injective injective).mono
  rintro _ ⟨n,rfl⟩
  let edge := translateRegularMidpointGraph v a S n e
  exact ⟨edge.val.2,edge.property.1,fun iff => edge.property.2.2 (iff.mp edge.property.2.1)⟩

theorem not_isCompact_regularCutGeodesicTrace
    (live : Function.Injective (fun z : ℤ => a^z)) (e : RegularCutEdge v a S)
    (p : RegularCutEdge v a S → EdgePosition) :
    ¬ IsCompact (cutGeodesicTrace v 1 p) :=
  fun compact => infinite_frontier_regularCutSide v a live e
    ((isCompact_cutGeodesicTrace_iff_frontier_finite v 1 p).mp compact)

/-- Two regular cuts with independent periods cannot have coincident
geodesic traces, since their intersection is compact. -/
theorem regularCutGeodesicTraces_ne_of_trivial_common_period (b : G)
    (live : Function.Injective (fun z : ℤ => a^z)) (e : RegularCutEdge v a S)
    (trivial : ∀ i j : ℤ, a^i = b^j → a^i = 1) {T : Set (V × Geometry.Schreier.Vertex b)}
    (left : FiniteCut (liftedGraph v a) S) (right : FiniteCut (liftedGraph v b) T)
    (p : RegularCutEdge v a S → EdgePosition) (q : RegularCutEdge v b T → EdgePosition) :
    cutGeodesicTrace v 1 p ≠ cutGeodesicTrace v 1 q := by
  intro same
  have compact := isCompact_regularCutGeodesicTraces_inter v a b trivial left right p q
  rw [← same,inter_self] at compact
  exact not_isCompact_regularCutGeodesicTrace v a live e p compact

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.isCompact_cutGeodesicTrace_iff_frontier_finite
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regularCutGeodesicTraces_ne_of_trivial_common_period
