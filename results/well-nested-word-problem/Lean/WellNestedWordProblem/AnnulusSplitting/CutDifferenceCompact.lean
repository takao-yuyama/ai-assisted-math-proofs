import WellNestedWordProblem.AnnulusSplitting.CutDifferenceGraph
import WellNestedWordProblem.AnnulusSplitting.TrackProperLine

/-! The incidence component of a transverse crossing cannot be confined
to the cells meeting a compact set of the regular cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutDifferenceCompact {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) {A B : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (pA : CutEdge v 1 A → EdgePosition) (pB : CutEdge v 1 B → EdgePosition)

local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "Face" => CoverCell v (1 : G) 3
local notation "D" => liftedGraph v (1 : G)
local notation "CellCode" => (Vertex ⊕ ((Vertex × Vertex) ⊕ Face))

private def cutDifferenceCellCode : CutDifferenceCell v pA pB → CellCode
  | .vertex x _ => .inl x
  | .edge e _ => .inr (.inl e.val)
  | .triangle f => .inr (.inr f)

omit [Fintype V] in
private theorem cutDifferenceCellCode_injective : Function.Injective (cutDifferenceCellCode v pA pB) := by
  intro c d
  cases c <;> cases d <;> intro equality
  case vertex.vertex x hx y hy =>
    have same : x = y := Sum.inl.inj equality
    subst y
    rfl
  case edge.edge x hx y hy =>
    have same : x = y := Subtype.ext (Sum.inl.inj (Sum.inr.inj equality))
    subst y
    rfl
  case triangle.triangle f g =>
    exact congrArg CutDifferenceCell.triangle (Sum.inr.inj (Sum.inr.inj equality))
  all_goals cases equality

private theorem finite_cutDifferenceCells_touching_vertices {F : Set Vertex} (finite : F.Finite) :
    {cell : CutDifferenceCell v pA pB | ∃ x ∈ F, x ∈ cell.vertices v pA pB}.Finite := by
  let _ := graphLocallyFinite v (1 : G)
  let faceOrEdge : Set ((Vertex × Vertex) ⊕ Face) :=
    Sum.inl '' touchingEdges D F ∪ Sum.inr '' touchingFaces v 1 F
  let codes : Set CellCode := Sum.inl '' F ∪ Sum.inr '' faceOrEdge
  have small : faceOrEdge.Finite :=
    ((touchingEdges_finite D finite).image _).union ((touchingFaces_finite v 1 finite).image _)
  have covers : codes.Finite := (finite.image _).union (small.image _)
  apply covers.of_injOn _ (cutDifferenceCellCode_injective v pA pB).injOn
  rintro cell ⟨x,hx,inside⟩
  cases cell with
  | vertex y hy =>
    have hit : x = y := inside
    exact Or.inl ⟨y,hit ▸ hx,rfl⟩
  | edge e he =>
    have hit : x = e.val.1 ∨ x = e.val.2 := inside
    have endpoint : e.val.1 ∈ F ∨ e.val.2 ∈ F := by
      rcases hit with first | last
      · exact Or.inl (first ▸ hx)
      · exact Or.inr (last ▸ hx)
    have touches : e.val ∈ touchingEdges D F := ⟨e.property.1,endpoint⟩
    exact Or.inr ⟨.inl e.val,Or.inl ⟨e.val,touches,rfl⟩,rfl⟩
  | triangle f =>
    obtain ⟨i,rfl⟩ := (show x ∈ Set.range (liftedCellVertex v 1 f) from inside)
    exact Or.inr ⟨.inr f,Or.inr ⟨f,mem_touchingFaces_of_vertex v 1 i hx,rfl⟩,rfl⟩

/-- A compact set can meet only finitely many of these simplices. A
point in a closed simplex has all its active vertices in that simplex. -/
theorem finite_cutDifferenceCells_meeting_compact {P : Set (CosetCover v (1 : G))} (compact : IsCompact P) :
    {cell : CutDifferenceCell v pA pB | ∃ x ∈ P,
      ∀ z, activeVertex v 1 x z → z ∈ cell.vertices v pA pB}.Finite := by
  obtain ⟨F,subcover⟩ := finite_active_vertices v (1 : G) compact
  apply (finite_cutDifferenceCells_touching_vertices v pA pB F.finite_toSet).subset
  rintro cell ⟨x,hx,inside⟩
  obtain ⟨z,hz,active⟩ := subcover x hx
  exact ⟨z,hz,inside z active⟩

/-- At a transverse crossing of two locally shortest cuts, the region's
incidence component has no compact set meeting all its closed simplices. -/
theorem LocallyShortestRegularCut.no_compact_set_meets_crossing_component
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {f : Face} (cross : cutFaceChordsCross v 1 pA pB f)
    {P : Set (CosetCover v (1 : G))} (compact : IsCompact P) :
    ¬ ∀ cell ∈ ((cutDifferenceGraph v pA pB).connectedComponentMk (.triangle f)).supp,
      ∃ x ∈ P, ∀ z, activeVertex v 1 x z → z ∈ cell.vertices v pA pB := by
  intro meets
  exact LocallyShortestRegularCut.infinite_cutDifference_component v pA pB minA minB cross
    ((finite_cutDifferenceCells_meeting_compact v pA pB compact).subset meets)

/-- The ambient closed simplex represented by a cell of the difference. -/
def CutDifferenceCell.carrier : CutDifferenceCell v pA pB → Set (CosetCover v (1 : G))
  | .vertex x _ => {(fiberAtVertex v (1 : G) x.1 x.2).val}
  | .edge e _ => Set.range ((cutEdgeCell v 1 A e).realization (by decide))
  | .triangle f => Set.range (f.realization (by decide))

private theorem hasVertex_of_active_realization {k : ℕ} (f : CoverCell v (1 : G) k) (positive : 0 < k)
    (p : simplex f.base.val) {z : Vertex} (active : activeVertex v (1 : G) (f.realization positive p) z) :
    f.HasVertex z := by
  have mem : z.1 ∈ f.base.val := mem_face_of_openStar active.1 p.property
  exact ⟨mem,(f.sheetAt_realization positive p ⟨z.1,mem⟩).symm.trans active.2⟩

theorem CutDifferenceCell.activeVertices_mem_vertices (c : CutDifferenceCell v pA pB)
    {x : CosetCover v (1 : G)} (hx : x ∈ c.carrier v pA pB)
    {z : Vertex} (active : activeVertex v (1 : G) x z) : z ∈ c.vertices v pA pB := by
  cases c with
  | vertex y hy =>
    have same : x = (fiberAtVertex v (1 : G) y.1 y.2).val := hx
    subst x
    exact activeVertex_at_liftedVertex v 1 active
  | edge e he =>
    obtain ⟨p,rfl⟩ := (show x ∈ Set.range ((cutEdgeCell v 1 A e).realization (by decide)) from hx)
    have atEdge := hasVertex_of_active_realization v (cutEdgeCell v 1 A e) (by decide) p active
    exact LiftedCell.eq_end_of_hasVertex (cutEdgeEnds v 1 A e).1 (cutEdgeEnds v 1 A e).2
      atEdge e.property.1.1.ne
  | triangle f =>
    obtain ⟨p,rfl⟩ := (show x ∈ Set.range (f.realization (by decide)) from hx)
    have atFace := hasVertex_of_active_realization v f (by decide) p active
    exact ⟨⟨z.1,atFace.member⟩,Prod.ext rfl atFace.sheet⟩

/-- No compact set meets the closed simplices of an infinite incidence
component. -/
theorem no_compact_set_intersects_infinite_difference_carriers
    {component : (cutDifferenceGraph v pA pB).ConnectedComponent} (infinite : component.supp.Infinite)
    {P : Set (CosetCover v (1 : G))} (compact : IsCompact P) :
    ¬ ∀ cell ∈ component.supp, (P ∩ cell.carrier v pA pB).Nonempty := by
  intro hits
  apply infinite
  apply (finite_cutDifferenceCells_meeting_compact v pA pB compact).subset
  intro cell inside
  obtain ⟨x,hP,hCell⟩ := hits cell inside
  exact ⟨x,hP,fun _ active => cell.activeVertices_mem_vertices v pA pB hCell active⟩

/-- No compact set meets the closed simplices of an entire difference
component containing a transverse crossing of two locally shortest cuts. -/
theorem LocallyShortestRegularCut.no_compact_set_intersects_crossing_carriers
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {f : Face} (cross : cutFaceChordsCross v 1 pA pB f)
    {P : Set (CosetCover v (1 : G))} (compact : IsCompact P) :
    ¬ ∀ cell ∈ ((cutDifferenceGraph v pA pB).connectedComponentMk (.triangle f)).supp,
      (P ∩ cell.carrier v pA pB).Nonempty :=
  no_compact_set_intersects_infinite_difference_carriers v pA pB
    (LocallyShortestRegularCut.infinite_cutDifference_component v pA pB minA minB cross) compact

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.no_compact_set_meets_crossing_component
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.no_compact_set_intersects_crossing_carriers
