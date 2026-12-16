import WellNestedWordProblem.AnnulusSplitting.GeodesicOverlap
import WellNestedWordProblem.AnnulusSplitting.TrackProperLine

/-! On each vertex star the positioned trace is the restriction of a
compact union of pieces from the incident edges and triangles. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.Geometry.NormalPattern.NormalType
open WNExternal.OpenAI.Polyhedron
open scoped Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGeodesicClosed {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {A : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a A → EdgePosition)

local notation "T" => cutNormalType v a A
local notation "P" => projectivePositions (fun e => cutCoordinate v a e (p e))

theorem hasVertex_of_active_in_chart {k : ℕ} {f : CoverCell v a k} (hk : 0 < k)
    {q : simplex f.base.val} {u : V × Geometry.Schreier.Vertex a} (active : activeVertex v a (f.realization hk q) u) :
    f.HasVertex u := by
  have mem : u.1 ∈ f.base.val := mem_face_of_openStar active.1 q.property
  exact ⟨mem,(f.sheetAt_realization hk q ⟨u.1,mem⟩).symm.trans active.2⟩

/-- The part of the trace meeting a lifted open vertex star is covered by
a compact subset of the trace. This also covers edges incident to no face. -/
theorem exists_compact_cutGeodesicTrace_on_star (u : V × Geometry.Schreier.Vertex a) :
    ∃ C : Set (CosetCover v a), IsCompact C ∧ C ⊆ cutGeodesicTrace v a p ∧
      ∀ x ∈ cutGeodesicTrace v a p, activeVertex v a x u → x ∈ C := by
  let _ := graphLocallyFinite v a
  let F : Set (V × Geometry.Schreier.Vertex a) := {u}
  let edges : Set (CutEdge v a A) := {e | e.val ∈ touchingEdges (liftedGraph v a) F}
  let edgePoints := (T).realizeVertex P '' edges
  let faces := touchingFaces v a F
  let region (f : CoverCell v a 3) := cutGeodesicTrace v a p ∩ range (f.realization (by decide))
  have finiteEdges : edges.Finite :=
    (touchingEdges_finite (liftedGraph v a) (finite_singleton u)).of_injOn
      (f := fun e : CutEdge v a A => e.val) (fun _ h => h) Subtype.val_injective.injOn
  have finiteFaces : faces.Finite := touchingFaces_finite v a (finite_singleton u)
  have faceCompact (f : CoverCell v a 3) : IsCompact (region f) := by
    simpa only [inter_self] using isCompact_cutGeodesicTrace_inter_face v a p p f
  refine ⟨edgePoints ∪ ⋃ f ∈ faces, region f, (finiteEdges.image _).isCompact.union
    (finiteFaces.isCompact_biUnion fun f _ => faceCompact f), ?_, ?_⟩
  · rintro _ (⟨e,_,rfl⟩ | someFace)
    · rw [cutGeodesicTrace_eq_projective_trace]
      exact Or.inl ⟨e,rfl⟩
    · obtain ⟨_,_,hit⟩ := mem_iUnion₂.mp someFace
      exact hit.1
  · intro x onTrace active
    have locate := onTrace
    rw [cutGeodesicTrace_eq_projective_trace] at locate
    rcases locate with ⟨e,rfl⟩ | ⟨g,t,_,rfl⟩
    · let t : unitInterval := ⟨(P e).val,(P e).property.1.le,(P e).property.2.le⟩
      have hit : (cutEdgeCell v a A e).HasVertex u :=
        hasVertex_of_active_in_chart v a (by decide) (q := edgeParameter (cutEdgeCell v a A e).base t) active
      obtain ⟨first,last⟩ := cutEdgeEnds v a A e
      have atEnd := LiftedCell.eq_end_of_hasVertex first last hit e.property.1.1.ne
      have touches : e ∈ edges := ⟨e.property.1,atEnd.imp (fun h => h.symm) (fun h => h.symm)⟩
      exact Or.inl ⟨e,touches,rfl⟩
    · obtain ⟨q,hq⟩ := (T).realizeArc_mem_realization P g rfl t
      have atFace : g.face.HasVertex u := hasVertex_of_active_in_chart v a (by decide) (q := q) (hq ▸ active)
      exact Or.inr (mem_iUnion₂.mpr ⟨g.face,⟨u,rfl,atFace⟩,onTrace,⟨q,hq⟩⟩)

/-- The positioned trace is closed even when it has infinitely many
arcs and vertices. -/
theorem isClosed_cutGeodesicTrace : IsClosed (cutGeodesicTrace v a p) := by
  let _ := t2Space_cover v a
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x outside
  obtain ⟨i,positive⟩ := exists_positive K x.1
  let u := vertexAt v a x i
  obtain ⟨C,compact,inside,covers⟩ := exists_compact_cutGeodesicTrace_on_star v a p u
  have openNear : IsOpen ({z | activeVertex v a z u} ∩ Cᶜ) :=
    (isOpen_activeVertex v a u).inter compact.isClosed.isOpen_compl
  have memNear : x ∈ {z | activeVertex v a z u} ∩ Cᶜ :=
    ⟨activeVertex_at v a positive,fun h => outside (inside h)⟩
  exact Filter.mem_of_superset (openNear.mem_nhds memNear) (fun z hz h => hz.2 (covers z h hz.1))

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.isClosed_cutGeodesicTrace
