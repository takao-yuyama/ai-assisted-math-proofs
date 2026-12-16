import WellNestedWordProblem.AnnulusSplitting.GeometricSideOrbit

/-! Use the actual cut points on edges to compute the weight in a
half-open geometric strip. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGeometricStripWeight {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "Cover" => CosetCover v (1 : G)

/-- Deck maps transport the interior points of a lifted oriented edge
with the same parameter. -/
theorem mapTotalSheet_liftedEdgePoint_deck (g : G) {x y : Vertex}
    (edge : (liftedGraph v (1 : G)).Adj x y) (t : unitInterval) (inside : (t : ℝ) < 1) :
    v.mapTotalSheet (translateIdentity g) (liftedEdgePoint v 1 edge t) =
      liftedEdgePoint v 1 (translateVertex_adj g edge) t := by
  let z := liftedEdgePoint v 1 edge t
  let w := liftedEdgePoint v 1 (translateVertex_adj g edge) t
  have base : z.1 = w.1 := by
    apply Subtype.ext
    funext j
    change (liftedEdgePoint v 1 edge t).1.val j = (liftedEdgePoint v 1 (translateVertex_adj g edge) t).1.val j
    rw [liftedEdgePoint_coord, liftedEdgePoint_coord]
    rfl
  have positive : 0 < z.1.val x.1 := by
    change 0 < (liftedEdgePoint v 1 edge t).1.val x.1
    rw [liftedEdgePoint_coord, vertex_coordinate_self]
    have off : (vertex K y.1).val x.1 = 0 := by simp [vertex, edge.1.1]
    rw [off, mul_one, mul_zero, add_zero]
    exact sub_pos.mpr inside
  have activeZ : activeVertex v 1 z x :=
    (CutChart.edge edge).active_of_hasVertex t (Or.inl rfl) positive
  have activeW : activeVertex v 1 w (translateVertex g x) :=
    (CutChart.edge (translateVertex_adj g edge)).active_of_hasVertex t (Or.inl rfl) (base ▸ positive)
  have carried := (activeVertex_map_deck_iff v g z x).mpr activeZ
  exact v.eq_of_base_and_sheet carried.1 base (carried.2.trans activeW.2.symm)

/-- The geodesic cut meets the edge at the associated projective
parameter, measured from the inside endpoint. -/
noncomputable def cutEdgePoint {b : G} {S : Set (V × Geometry.Schreier.Vertex b)}
    (p : CutEdge v b S → EdgePosition) (e : CutEdge v b S) : CosetCover v b :=
  let t := sideParameter (p e).val
  let inside := sideParameter_mem (p e).property
  liftedEdgePoint v b e.property.1 ⟨t, inside.1.le, inside.2.le⟩

theorem cutEdgePoint_mem_trace {b : G} {S : Set (V × Geometry.Schreier.Vertex b)}
    (p : CutEdge v b S → EdgePosition) (e : CutEdge v b S) :
    cutEdgePoint p e ∈ cutGeodesicTrace v b p :=
  (liftedEdgePoint_mem_cutGeodesicTrace_iff v b p e _).mpr rfl

/-- A trace lifted from a cyclic cover remains periodic for the
conjugate generator after deck translation. -/
theorem LocallyShortestAxis.period_invariant_of_deck_translate {a g : G} (A : LocallyShortestAxis v a)
    (B : LocallyShortestAxis v (MulAut.conj g a))
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (trace : B.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace) (k : ℤ) :
    v.mapTotalSheet (translateIdentity ((MulAut.conj g a) ^ k)) ⁻¹' B.trace = B.trace := by
  have commutation : g⁻¹ * ((MulAut.conj g) a) ^ k = a ^ k * g⁻¹ := by
    rw [← map_zpow]
    change g⁻¹ * (g * a ^ k * g⁻¹) = a ^ k * g⁻¹
    group
  have deckEq :
      v.mapTotalSheet (translateIdentity g⁻¹) ∘ v.mapTotalSheet (translateIdentity (((MulAut.conj g) a) ^ k)) =
      v.mapTotalSheet (translateIdentity (a ^ k)) ∘ v.mapTotalSheet (translateIdentity g⁻¹) := by
    calc
      _ = v.mapTotalSheet (translateIdentity (g⁻¹ * ((MulAut.conj g) a) ^ k)) :=
        (mapTotalSheet_deck_mul v _ _).symm
      _ = _ := by rw [commutation, mapTotalSheet_deck_mul]
  rw [trace]
  change (v.mapTotalSheet (translateIdentity g⁻¹) ∘
      v.mapTotalSheet (translateIdentity (((MulAut.conj g) a) ^ k))) ⁻¹' A.trace = _
  rw [deckEq]
  change v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹'
      (v.mapTotalSheet (translateIdentity (a ^ k)) ⁻¹' cutGeodesicTrace v 1 A.positions) =
    v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' cutGeodesicTrace v 1 A.positions
  rw [positions, cutGeodesicTrace_lift_period_preimage]

/-- Each edge point follows the same deck power as its edge if the
positioned trace is invariant under the cyclic period. -/
theorem cutEdgePoint_translate_regular {b : G} {S : Set (V × Geometry.Schreier.Vertex b)}
    (p : RegularCutEdge v b S → EdgePosition) (e : RegularCutEdge v b S) (k : ℤ)
    (stable : v.mapTotalSheet (translateIdentity (b ^ k)) ⁻¹' cutGeodesicTrace v 1 p = cutGeodesicTrace v 1 p) :
    cutEdgePoint p (translateRegularMidpointGraph v b S k e) =
      v.mapTotalSheet (translateIdentity (b ^ k)) (cutEdgePoint p e) := by
  let f := translateRegularMidpointGraph v b S k e
  let t : unitInterval := ⟨sideParameter (p e).val, (sideParameter_mem (p e).property).1.le,
    (sideParameter_mem (p e).property).2.le⟩
  have moved : v.mapTotalSheet (translateIdentity (b ^ k)) (cutEdgePoint p e) = liftedEdgePoint v 1 f.property.1 t :=
    mapTotalSheet_liftedEdgePoint_deck (b ^ k) e.property.1 t (sideParameter_mem (p e).property).2
  have onTrace : liftedEdgePoint v 1 f.property.1 t ∈ cutGeodesicTrace v 1 p := by
    rw [← moved]
    change cutEdgePoint p e ∈ v.mapTotalSheet (translateIdentity (b ^ k)) ⁻¹' cutGeodesicTrace v 1 p
    rw [stable]
    exact cutEdgePoint_mem_trace p e
  have param := (liftedEdgePoint_mem_cutGeodesicTrace_iff v 1 p f t).mp onTrace
  have equal : (⟨sideParameter (p f).val, (sideParameter_mem (p f).property).1.le,
      (sideParameter_mem (p f).property).2.le⟩ : unitInterval) = t := Subtype.ext param.symm
  exact (congrArg (liftedEdgePoint v 1 f.property.1) equal).trans moved.symm

set_option maxHeartbeats 950000 in
/-- The actual intersections with regular cut edges in a geometric
period strip give exactly one lift of each downstairs cut edge. -/
theorem project_cutEdges_in_geometricDeckOrbit_strip_bijective {b : G}
    (O : Set Cover) {S : Set (V × Geometry.Schreier.Vertex b)}
    (p : RegularCutEdge v b S → EdgePosition)
    (stable : ∀ k : ℤ, v.mapTotalSheet (translateIdentity (b ^ k)) ⁻¹' cutGeodesicTrace v 1 p =
      cutGeodesicTrace v 1 p)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ geometricDeckOrbit b O n ↔ n ≤ last) :
    Function.Bijective
      (fun e : {e : RegularCutEdge v b S | cutEdgePoint p e ∈
        geometricDeckOrbit b O 0 \ geometricDeckOrbit b O 1} => projectRegularCutEdge v b e.val) := by
  let strip := geometricDeckOrbit b O 0 \ geometricDeckOrbit b O 1
  have acts (e : RegularCutEdge v b S) :
      ∃! k : ℤ, cutEdgePoint p (translateRegularMidpointGraph v b S k e) ∈ strip := by
    simp only [cutEdgePoint_translate_regular p e _ (stable _)]
    exact existsUnique_deck_power_in_geometricDeckOrbit_strip b O (cutEdgePoint p e) (threshold (cutEdgePoint p e))
  have zero (e : RegularCutEdge v b S) : translateRegularMidpointGraph v b S 0 e = e := by
    apply Subtype.ext
    change (translateVertex (b ^ (0 : ℤ)) e.val.1, translateVertex (b ^ (0 : ℤ)) e.val.2) = e.val
    rw [zpow_zero, translateVertex_one, translateVertex_one]
  constructor
  · intro e f same
    obtain ⟨k, move⟩ := exists_translate_of_projectRegularCutEdge_eq v b same
    obtain ⟨last, _, unique⟩ := acts e.val
    have zeroIn : cutEdgePoint p (translateRegularMidpointGraph v b S 0 e.val) ∈ strip := by
      rw [zero]
      exact e.property
    have kIn : cutEdgePoint p (translateRegularMidpointGraph v b S k e.val) ∈ strip := by
      rw [move]
      exact f.property
    have kZero : k = 0 := (unique k kIn).trans (unique 0 zeroIn).symm
    subst k
    exact Subtype.ext ((zero e.val).symm.trans move)
  · intro q
    obtain ⟨e, eq⟩ := projectRegularCutEdge_surjective v b q
    obtain ⟨k, inside, _⟩ := acts e
    exact ⟨⟨translateRegularMidpointGraph v b S k e, inside⟩,
      (projectRegularCutEdge_translate v b e k).trans eq⟩

/-- Count the cut edges in the half-open strip of a positioned axis. -/
theorem LocallyShortestAxis.project_cutEdges_in_geometric_period_strip_bijective {a b : G}
    (A : LocallyShortestAxis v a) {S : Set (V × Geometry.Schreier.Vertex b)}
    (p : RegularCutEdge v b S → EdgePosition) (i : Bool)
    (stable : ∀ k : ℤ, v.mapTotalSheet (translateIdentity (b ^ k)) ⁻¹' cutGeodesicTrace v 1 p =
      cutGeodesicTrace v 1 p)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ A.geometricSideOrbit b i n ↔ n ≤ last) :
    Function.Bijective
      (fun e : {e : RegularCutEdge v b S | cutEdgePoint p e ∈
        A.geometricSideOrbit b i 0 \ A.geometricSideOrbit b i 1} => projectRegularCutEdge v b e.val) :=
  project_cutEdges_in_geometricDeckOrbit_strip_bijective (A.side i) p stable threshold

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutEdgePoint_translate_regular
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.period_invariant_of_deck_translate
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.project_cutEdges_in_geometric_period_strip_bijective
