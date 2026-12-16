import WellNestedWordProblem.AnnulusSplitting.GeometricStripWeight

/-! If a regular cut trace is periodic, its marked positions descend
to the cyclic cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPeriodicCutPositions {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {b : G}
variable {S : Set (V × Geometry.Schreier.Vertex b)}

/-- Periodicity of the placed trace forces its positions to be constant
on every fibre of regular cut edges. -/
theorem exists_cutPositions_of_periodic_trace
    (q : RegularCutEdge v b S → EdgePosition)
    (stable : ∀ k : ℤ, v.mapTotalSheet (translateIdentity (b ^ k)) ⁻¹' cutGeodesicTrace v 1 q =
      cutGeodesicTrace v 1 q) :
    ∃ p : CutEdge v b S → EdgePosition, q = p ∘ projectRegularCutEdge v b := by
  have same {e f : RegularCutEdge v b S}
      (projects : projectRegularCutEdge v b e = projectRegularCutEdge v b f) : q e = q f := by
    obtain ⟨k, rfl⟩ := exists_translate_of_projectRegularCutEdge_eq v b projects
    let d := translateRegularMidpointGraph v b S k e
    let t : unitInterval := ⟨sideParameter (q e).val, (sideParameter_mem (q e).property).1.le,
      (sideParameter_mem (q e).property).2.le⟩
    have moved : v.mapTotalSheet (translateIdentity (b ^ k)) (cutEdgePoint q e) =
        liftedEdgePoint v 1 d.property.1 t :=
      mapTotalSheet_liftedEdgePoint_deck (b ^ k) e.property.1 t (sideParameter_mem (q e).property).2
    have hit : liftedEdgePoint v 1 d.property.1 t ∈ cutGeodesicTrace v 1 q := by
      rw [← moved]
      change cutEdgePoint q e ∈ v.mapTotalSheet (translateIdentity (b ^ k)) ⁻¹' cutGeodesicTrace v 1 q
      rw [stable]
      exact cutEdgePoint_mem_trace q e
    have equal := (liftedEdgePoint_mem_cutGeodesicTrace_iff v 1 q d t).mp hit
    exact Subtype.ext (sideParameter_strictMonoOn.injOn (q e).property (q d).property equal)
  choose lift projects using (projectRegularCutEdge_surjective v b (S := S))
  refine ⟨q ∘ lift, funext fun e => ?_⟩
  exact same (projects (projectRegularCutEdge v b e)).symm

end WellNestedWordProblem.AnnulusSplitting.Tracks
