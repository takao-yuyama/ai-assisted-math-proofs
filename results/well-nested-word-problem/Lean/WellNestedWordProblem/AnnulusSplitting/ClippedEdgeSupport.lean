import WellNestedWordProblem.AnnulusSplitting.GeometricStripWeight

/-! An edge meeting the projection of a clipped positioned trace is
the image of a cut edge whose actual cut point lies in the fragment. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusClippedEdgeSupport {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a b : G}

/-- A compact range contains the cut points of only finitely many
oriented cut edges. -/
theorem finite_cutEdges_with_point_in_compact {U : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a U → EdgePosition) {B : Set (CosetCover v a)} (compact : IsCompact B) :
    {e : CutEdge v a U | cutEdgePoint p e ∈ B}.Finite := by
  let _ := graphLocallyFinite v a
  obtain ⟨F, covers⟩ := finite_active_vertices v a compact
  apply (touchingEdges_finite (liftedGraph v a) F.finite_toSet).of_injOn
    (f := fun e : CutEdge v a U => e.val) _ Subtype.val_injective.injOn
  intro e inside
  obtain ⟨u, member, active⟩ := covers _ inside
  let t : unitInterval := ⟨sideParameter (p e).val,
    (sideParameter_mem (p e).property).1.le, (sideParameter_mem (p e).property).2.le⟩
  have endpoint : u = e.val.1 ∨ u = e.val.2 :=
    CutChart.hasVertex_of_active (c := CutChart.edge e.property.1) (t := t) active
  refine ⟨e.property.1, ?_⟩
  rcases endpoint with rfl | rfl
  · exact Or.inl member
  · exact Or.inr member

set_option maxHeartbeats 1100000 in
/-- A trace point mapping into a lifted edge cell is the cut point
of an edge above that cell. This includes nontransverse contacts. -/
theorem exists_cutEdgePoint_of_projected_trace_in_edge {U : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a U → EdgePosition) (φ : Geometry.Schreier.Vertex a → Geometry.Schreier.Vertex b)
    (action : ∀ (g : G) (x : Geometry.Schreier.Vertex a), φ (Voltage.rightAct g x) = Voltage.rightAct g (φ x))
    {z : CosetCover v a} (onTrace : z ∈ cutGeodesicTrace v a p)
    {c : CoverCell v b 2} (inside : v.mapTotalSheet φ z ∈ range (c.realization (by decide))) :
    ∃ e : CutEdge v a U, cutEdgePoint p e = z ∧
      (cutEdgeCell v a U e).mapSheet φ action = c := by
  obtain ⟨e, active₁, active₂⟩ := exists_activeEdge_of_mem_cutGeodesicTrace v a p onTrace
  obtain ⟨q, realized⟩ := inside
  have atCell (x : V × Geometry.Schreier.Vertex a) (active : activeVertex v a z x) : c.HasVertex (x.1, φ x.2) := by
    have carried : activeVertex v b (v.mapTotalSheet φ z) (x.1, φ x.2) :=
      ⟨active.1, (v.sheetAt_mapTotalSheet φ action z x.1).trans (congrArg φ active.2)⟩
    exact hasVertex_of_active_in_chart v b (by decide) (realized.symm ▸ carried)
  let d := cutEdgeCell v a U e
  have first := (cutEdgeEnds v a U e).1
  have firstC := atCell e.val.1 active₁
  have lastC := atCell e.val.2 active₂
  have included : d.base.val ⊆ c.base.val := by
    rw [show d.base.val = {e.val.1.1, e.val.2.1} from cutEdgeCell_vertices v a U e]
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact firstC.member
    · obtain rfl := Finset.mem_singleton.mp hi
      exact lastC.member
  have baseEq : d.base = c.base :=
    Subtype.ext (Finset.eq_of_subset_of_card_le included (by rw [d.base.property.2, c.base.property.2]))
  have project : d.mapSheet φ action = c :=
    LiftedCell.eq_of_base_and_sheet baseEq first.member firstC.member
      ((congrArg φ first.sheet).trans firstC.sheet.symm)
  have allActive (x : V × Geometry.Schreier.Vertex a) (active : activeVertex v a z x) :
      (CutChart.edge e.property.1).HasVertex x := by
    have member : x.1 ∈ c.base.val := (atCell x active).member
    rw [← baseEq, show d.base.val = {e.val.1.1, e.val.2.1} from cutEdgeCell_vertices v a U e] at member
    rcases Finset.mem_insert.mp member with h | h
    · exact Or.inl (activeVertex_injective v a active active₁ h)
    · exact Or.inr (activeVertex_injective v a active active₂ (Finset.mem_singleton.mp h))
  obtain ⟨r, hr⟩ := (CutChart.edge e.property.1).mem_range_of_has_active allActive
  change liftedEdgePoint v a e.property.1 r = z at hr
  have param := (liftedEdgePoint_mem_cutGeodesicTrace_iff v a p e r).mp (hr.symm ▸ onTrace)
  let t : unitInterval := ⟨sideParameter (p e).val,
    (sideParameter_mem (p e).property).1.le, (sideParameter_mem (p e).property).2.le⟩
  have equal : t = r := Subtype.ext param.symm
  exact ⟨e, (congrArg (liftedEdgePoint v a e.property.1) equal).trans hr, project⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_cutEdgePoint_of_projected_trace_in_edge
