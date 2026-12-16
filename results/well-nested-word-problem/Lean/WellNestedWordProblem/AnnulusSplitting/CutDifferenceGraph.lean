import WellNestedWordProblem.AnnulusSplitting.FiniteCornerUncrossing

/-! Record the cells through which the difference of two positioned cuts
can pass. A transverse face cannot lie in a finite component of this
incidence graph when both cuts are locally shortest. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutDifferenceGraph {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) {A B : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (pA : CutEdge v 1 A → EdgePosition) (pB : CutEdge v 1 B → EdgePosition)

local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "Face" => CoverCell v (1 : G) 3
local notation "D" => liftedGraph v (1 : G)

/-- A common crossed edge has an interval in the difference when the
endpoint of the second cut occurs before the endpoint of the first. -/
def spansCutDifference (e : CutEdge v 1 A) : Prop :=
  ∃ d : CutEdge v 1 B, e.val = d.val ∧ pB d < pA e

/-- Vertices and common edge intervals in the difference, together with
the triangles that can meet them. -/
inductive CutDifferenceCell where
  | vertex (x : Vertex) (belongs : x ∈ A \ B)
  | edge (e : CutEdge v 1 A) (belongs : spansCutDifference v pA pB e)
  | triangle (f : Face)

/-- Join adjacent vertices of the difference and join each triangle to
the vertices and common edge intervals of the difference on its boundary. -/
def cutDifferenceGraph : SimpleGraph (CutDifferenceCell v pA pB) where
  Adj
    | .vertex x _, .vertex y _ => (liftedGraph v (1 : G)).Adj x y
    | .vertex x _, .triangle f => f.HasVertex x
    | .triangle f, .vertex x _ => f.HasVertex x
    | .edge e _, .triangle f => (cutEdgeCell v 1 A e).Incidence f
    | .triangle f, .edge e _ => (cutEdgeCell v 1 A e).Incidence f
    | _, _ => False
  symm := ⟨by
    intro x y
    cases x <;> cases y <;> intro h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    intro x
    cases x with
    | vertex x hx => exact fun adj => (show (liftedGraph v (1 : G)).Adj x x from adj).ne rfl
    | edge _ _ => exact id
    | triangle _ => exact id⟩

/-- The ambient vertices of the simplex represented by a cell. -/
def CutDifferenceCell.vertices : CutDifferenceCell v pA pB → Set Vertex
  | .vertex x _ => {x}
  | .edge e _ => {e.val.1,e.val.2}
  | .triangle f => Set.range (liftedCellVertex v 1 f)

theorem CutDifferenceCell.finite_vertices (cell : CutDifferenceCell v pA pB) :
    (cell.vertices v pA pB).Finite := by
  cases cell with
  | vertex x _ => exact Set.finite_singleton x
  | edge e _ => exact (Set.finite_singleton e.val.2).insert e.val.1
  | triangle f => exact Set.finite_range (liftedCellVertex v 1 f)

variable [Fintype V]

omit [Fintype V] in
/-- If a root triangle's incidence component were finite, it would
give exactly the vertex and edge data for a finite corner replacement. -/
theorem cutDifferenceComponent_infinite_of_corner_impossible {f : Face}
    (impossible : ∀ {F C : Set Vertex} {L : Set (Vertex × Vertex)} {faces : Set Face}, F.Finite →
      C ⊆ F → L ⊆ touchingEdges D F → C ⊆ A \ B →
      (∀ ⦃x y : Vertex⦄, x ∈ C → (liftedGraph v (1 : G)).Adj x y → y ∈ A \ B → y ∈ C) →
      (∀ (g : Face) (i : g.base.val),
        liftedCellVertex v 1 g i ∈ C ↔ g ∈ faces ∧ liftedCellVertex v 1 g i ∈ A \ B) →
      (∀ g ∈ faces, ∀ (e : CutEdge v 1 A) (d : CutEdge v 1 B),
        e.val = d.val → (cutEdgeCell v 1 A e).Incidence g → pB d < pA e → e.val ∈ L) →
      (∀ g ∉ faces, ∀ i j : g.base.val, (liftedCellVertex v 1 g i,liftedCellVertex v 1 g j) ∉ L) →
      f ∈ faces → (∀ i : f.base.val, liftedCellVertex v 1 f i ∈ F) → False) :
    ((cutDifferenceGraph v pA pB).connectedComponentMk (.triangle f)).supp.Infinite := by
  let H := cutDifferenceGraph v pA pB
  let c := H.connectedComponentMk (.triangle f)
  intro small
  let C : Set Vertex := {x | ∃ h : x ∈ A \ B, CutDifferenceCell.vertex x h ∈ c.supp}
  let L : Set (Vertex × Vertex) := {x | ∃ (e : CutEdge v 1 A) (h : spansCutDifference v pA pB e),
    e.val = x ∧ CutDifferenceCell.edge e h ∈ c.supp}
  let faces : Set Face := {g | CutDifferenceCell.triangle g ∈ c.supp}
  let F : Set Vertex := ⋃ cell ∈ c.supp, cell.vertices v pA pB
  have finite : F.Finite := small.biUnion (fun cell _ => cell.finite_vertices v pA pB)
  have vertexSupport : C ⊆ F := by
    rintro x ⟨hx,inside⟩
    exact mem_iUnion₂.mpr ⟨.vertex x hx,inside,rfl⟩
  have edgeSupport : L ⊆ touchingEdges D F := by
    rintro x ⟨e,h,rfl,inside⟩
    have inF : e.val.1 ∈ F := mem_iUnion₂.mpr ⟨.edge e h,inside,Or.inl rfl⟩
    exact ⟨e.property.1,Or.inl inF⟩
  have subset : C ⊆ A \ B := fun _ hx => hx.choose
  have closed : ∀ ⦃x y⦄, x ∈ C → (liftedGraph v (1 : G)).Adj x y → y ∈ A \ B → y ∈ C := by
    rintro x y ⟨hx,inC⟩ adjacent hy
    have link : H.Adj (.vertex x hx) (.vertex y hy) := adjacent
    exact ⟨hy,(c.mem_supp_congr_adj link).mp inC⟩
  have whichVertices (g : Face) (i : g.base.val) :
      liftedCellVertex v 1 g i ∈ C ↔ g ∈ faces ∧ liftedCellVertex v 1 g i ∈ A \ B := by
    constructor
    · rintro ⟨hi,inC⟩
      have link : H.Adj (.vertex (liftedCellVertex v 1 g i) hi) (.triangle g) := ⟨i.property,rfl⟩
      exact ⟨(c.mem_supp_congr_adj link).mp inC,hi⟩
    · rintro ⟨inC,hi⟩
      have link : H.Adj (.vertex (liftedCellVertex v 1 g i) hi) (.triangle g) := ⟨i.property,rfl⟩
      exact ⟨hi,(c.mem_supp_congr_adj link).mpr inC⟩
  have sort_on_face (g : Face) (hg : g ∈ faces) (e : CutEdge v 1 A) (d : CutEdge v 1 B) (same : e.val = d.val)
      (incident : (cutEdgeCell v 1 A e).Incidence g) (less : pB d < pA e) : e.val ∈ L := by
    let he : spansCutDifference v pA pB e := ⟨d,same,less⟩
    have link : H.Adj (.edge e he) (.triangle g) := incident
    exact ⟨e,he,rfl,(c.mem_supp_congr_adj link).mpr hg⟩
  have keep_off_faces (g : Face) (hg : g ∉ faces) (i j : g.base.val) :
      (liftedCellVertex v 1 g i,liftedCellVertex v 1 g j) ∉ L := by
    rintro ⟨e,he,eq,inC⟩
    have incident := (cutEdgeCell_incident_iff v 1 A (e := e) (f := g)).mpr
      ⟨i,j,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
    have link : H.Adj (.edge e he) (.triangle g) := incident
    exact hg ((c.mem_supp_congr_adj link).mp inC)
  have inFaces : f ∈ faces := rfl
  have inF (j : f.base.val) : liftedCellVertex v 1 f j ∈ F :=
    mem_iUnion₂.mpr ⟨.triangle f,inFaces,⟨j,rfl⟩⟩
  exact impossible finite vertexSupport edgeSupport subset closed whichVertices sort_on_face keep_off_faces inFaces inF

/-- An edge between opposite corners forces the incidence component of
its first vertex to be infinite, by the edge-weight comparison. -/
theorem LocallyShortestRegularCut.infinite_cutDifference_component_of_opposed_edge
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {x y : Vertex} (hx : x ∈ A \ B) (hy : y ∈ B \ A) (adj : (liftedGraph v 1).Adj x y) :
    ((cutDifferenceGraph v pA pB).connectedComponentMk (.vertex x hx)).supp.Infinite := by
  let _ := graphLocallyFinite v (1 : G)
  let H := cutDifferenceGraph v pA pB
  let c := H.connectedComponentMk (.vertex x hx)
  intro small
  let C : Set Vertex := {u | ∃ hu : u ∈ A \ B, CutDifferenceCell.vertex u hu ∈ c.supp}
  let F : Set Vertex := ⋃ d ∈ c.supp, d.vertices v pA pB
  have finite : F.Finite := small.biUnion (fun d _ => d.finite_vertices v pA pB)
  have support : C ⊆ F := by
    rintro u ⟨hu,inC⟩
    exact mem_iUnion₂.mpr ⟨.vertex u hu,inC,rfl⟩
  have subset : C ⊆ A \ B := fun _ h => h.choose
  have closed : ∀ ⦃u w : Vertex⦄, u ∈ C → (liftedGraph v 1).Adj u w → w ∈ A \ B → w ∈ C := by
    rintro u w ⟨hu,inC⟩ uw hw
    have link : H.Adj (.vertex u hu) (.vertex w hw) := uw
    exact ⟨hw,(c.mem_supp_congr_adj link).mp inC⟩
  have weightA := LocallyShortestRegularCut.weight_le v minA finite (W := A \ C)
    (fun u hu => ⟨fun inA => ⟨inA,fun inC => hu (support inC)⟩,And.left⟩)
  have weightB := LocallyShortestRegularCut.weight_le v minB finite (W := B ∪ C)
    (fun u hu => ⟨Or.inl,fun h => h.elim id (fun inC => (hu (support inC)).elim)⟩)
  obtain ⟨_,_,noOpposed⟩ :=
    localCutWeight_uncross_difference_component (liftedGraph v 1) finite support subset closed weightA weightB
  exact noOpposed (show x ∈ C from ⟨hx,rfl⟩) hy adj

/-- The incidence component at a transverse crossing contains infinitely
many cells of the difference between the two locally shortest cuts. -/
theorem LocallyShortestRegularCut.infinite_cutDifference_component
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {f : Face} (cross : cutFaceChordsCross v 1 pA pB f) :
    ((cutDifferenceGraph v pA pB).connectedComponentMk (.triangle f)).supp.Infinite := by
  apply cutDifferenceComponent_infinite_of_corner_impossible v pA pB
  intro F C L faces finite vertexSupport edgeSupport subset closed whichVertices sort_on_face keep_off_faces inFaces inF
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (f.base.property.2.symm ▸ (by decide : 0 < 3))
  let j : f.base.val := ⟨i,hi⟩
  exact LocallyShortestRegularCut.not_cross_in_finite_corner v pA pB minA minB finite vertexSupport edgeSupport
    subset closed whichVertices sort_on_face keep_off_faces inFaces (mem_touchingFaces_of_vertex v 1 j (inF j)) cross

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.infinite_cutDifference_component
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.infinite_cutDifference_component_of_opposed_edge
