import WellNestedWordProblem.AnnulusSplitting.GeometricAlternationDescent
import WellNestedWordProblem.AnnulusSplitting.PowerDeckCuts
import WNGraphSwappedCuts

/-! A compact geometric separator can be tightened on the lifted
vertex graph without adding edges outside its support. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGeometricPatternCut {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

local notation "Cover" => CosetCover v (1 : G)

private theorem not_mem_geometricDeckOrbit_clipped_boundary_at_base_vertex
    {U : Set (V × Geometry.Schreier.Vertex (1 : G))} (p : CutEdge v 1 U → EdgePosition)
    (g : G) (s : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {z : Cover} {j : V} (baseEq : z.1 = vertex K j) (i : ℤ) :
    z ∉ clippedShoreBoundary (geometricDeckOrbit g (cutGeodesicSide v 1 p s)) i := by
  let S := geometricDeckOrbit g (cutGeodesicSide v 1 p s)
  intro hit
  let f := regularDeckHomeomorph v (g ^ (-i))
  have move (k : ℤ) (x : Cover) : f x ∈ S (k + -i) ↔ x ∈ S k :=
    geometricDeckOrbit_shift g (cutGeodesicSide v 1 p s) k (-i) x
  have brought := (clippedShoreBoundary_move S f move i z).mpr hit
  rw [add_neg_cancel] at brought
  have boundary := brought.1
  change f z ∈ closure (geometricDeckOrbit g (cutGeodesicSide v 1 p s) 0) \ geometricDeckOrbit g (cutGeodesicSide v 1 p s) 0 at boundary
  rw [geometricDeckOrbit_zero, closure_cutGeodesicSide_sdiff_eq_trace p dim] at boundary
  have atVertex : (f z).1 = vertex K j := baseEq
  have asFiber : f z = (fiberAtVertex v 1 j (f z).2).val :=
    congrArg (fun p => (⟨p, (f z).2⟩ : Cover)) atVertex
  rw [cutGeodesicTrace_eq_projective_trace] at boundary
  have outside := (cutNormalType v 1 U).vertexFiber_not_mem_trace
    (projectivePositions (fun e => cutCoordinate v 1 e (p e))) j (f z).2
  exact outside (asFiber ▸ boundary)

set_option maxHeartbeats 2100000 in
/-- The compact clipped separator yields a tight exchanged cut in the
square cover. Every crossing edge of the tight cut still meets that
separator geometrically. -/
theorem exists_tight_cut_supported_by_positioned_alternation {g : G}
    {U₀ : Set (V × Geometry.Schreier.Vertex (1 : G))} (p : CutEdge v 1 U₀ → EdgePosition) (s : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (connected : (liftedGraph v (g ^ 2)).Preconnected) [Infinite (V × Geometry.Schreier.Vertex (g ^ 2))]
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ geometricDeckOrbit g (cutGeodesicSide v 1 p s) (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ geometricDeckOrbit g (cutGeodesicSide v 1 p s) (2 * n + 1) ↔ n ≤ o))
    (compact : IsCompact (clippedShoreBoundary (geometricDeckOrbit g (cutGeodesicSide v 1 p s)) 0)) :
    let π := v.mapTotalSheet (identityCosetToCoset (g ^ 2))
    let S := geometricDeckOrbit g (cutGeodesicSide v 1 p s)
    let B := π '' (clippedShoreBoundary S 0 ∪ clippedShoreBoundary S 1)
    let D := liftedGraph v (g ^ 2)
    ∃ U : Set (V × Geometry.Schreier.Vertex (g ^ 2)), FiniteCut D U ∧
      powerDeckVertex g 2 ⁻¹' U = Uᶜ ∧ (D.induce U).Preconnected ∧ (D.induce Uᶜ).Preconnected ∧
      ∀ {x y} (e : D.Adj x y), ¬ (x ∈ U ↔ y ∈ U) →
        ∃ t : unitInterval, liftedEdgePoint v (g ^ 2) e t ∈ B := by
  let π := v.mapTotalSheet (identityCosetToCoset (g ^ 2))
  let S := geometricDeckOrbit g (cutGeodesicSide v 1 p s)
  let L := π '' alternatingOpenRegion S 0
  let R := π '' alternatingOpenRegion S 1
  let B := π '' (clippedShoreBoundary S 0 ∪ clippedShoreBoundary S 1)
  let f := v.mapTotalSheet (Geometry.Schreier.powerDeck g (g ^ 2) 2 rfl)
  let D := liftedGraph v (g ^ 2)
  let δ := powerDeckVertex (V := V) g 2
  let vertexPoint (x : V × Geometry.Schreier.Vertex (g ^ 2)) := (fiberAtVertex v (g ^ 2) x.1 x.2).val
  let U := vertexPoint ⁻¹' L
  have compactness := geometricDeckOrbit_alternation_descends _
    (isOpen_cutGeodesicSide v 1 p dim s) last compact
  obtain ⟨compactB, openL, openR, apart, cover, liftCover, swapL, swapR, _⟩ := compactness
  have avoid (x : V × Geometry.Schreier.Vertex (g ^ 2)) : vertexPoint x ∉ B := by
    intro hit
    obtain ⟨w, inside, eq⟩ := hit
    have inLift : w ∈ π ⁻¹' B := ⟨w, inside, rfl⟩
    rw [liftCover] at inLift
    obtain ⟨i, inside⟩ := mem_iUnion.mp inLift
    have base := congrArg (fun z : CosetCover v (g ^ 2) => z.1) eq
    exact not_mem_geometricDeckOrbit_clipped_boundary_at_base_vertex p g s dim base i inside
  have swap : δ ⁻¹' U = Uᶜ := by
    ext x
    have point : vertexPoint (δ x) = f (vertexPoint x) := rfl
    change vertexPoint (δ x) ∈ L ↔ vertexPoint x ∉ L
    rw [point]
    constructor
    · intro moved onL
      have onR : f (vertexPoint x) ∈ R := by
        change f '' L = R at swapL
        rw [← swapL]
        exact mem_image_of_mem f onL
      exact Set.disjoint_left.mp apart moved onR
    · intro off
      have near : vertexPoint x ∈ L ∪ R := cover ▸ (show vertexPoint x ∈ Bᶜ from avoid x)
      change f '' R = L at swapR
      rw [← swapR]
      exact mem_image_of_mem f (near.resolve_left off)
  have exchange : δ '' U = Uᶜ := by
    ext y
    obtain ⟨x, rfl⟩ := δ.surjective y
    rw [δ.injective.mem_set_image, mem_compl_iff, ← mem_preimage, swap, mem_compl_iff, not_not]
  have leftInfinite : U.Infinite := by
    intro finite
    have other : Uᶜ.Finite := exchange ▸ finite.image δ
    exact Set.infinite_univ (by simpa only [union_compl_self] using finite.union other)
  have hitEdges {x y : V × Geometry.Schreier.Vertex (g ^ 2)} (edge : D.Adj x y) (cross : ¬ (x ∈ U ↔ y ∈ U)) :
      ∃ t : unitInterval, liftedEdgePoint v (g ^ 2) edge t ∈ B := by
    let w := liftedGraphEdgePath v (g ^ 2) edge
    by_contra noHit
    have covers : range w ⊆ L ∪ R := by
      rintro _ ⟨r, rfl⟩
      have off : w r ∉ B := fun here => noHit ⟨r, here⟩
      exact cover ▸ off
    have separate : range w ∩ (L ∩ R) = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ h => Set.disjoint_left.mp apart h.2.1 h.2.2)
    have inStart : vertexPoint x ∈ range w := ⟨0, w.source⟩
    have inFinish : vertexPoint y ∈ range w := ⟨1, w.target⟩
    rcases (isPreconnected_iff_subset_of_disjoint.mp (isPreconnected_range w.continuous))
        L R openL openR covers separate with allL | allR
    · exact cross (iff_of_true (allL inStart) (allL inFinish))
    · exact cross (iff_of_false (fun h => Set.disjoint_left.mp apart h (allR inStart))
        (fun h => Set.disjoint_left.mp apart h (allR inFinish)))
  let _ := graphLocallyFinite v (g ^ 2)
  obtain ⟨F, starCover⟩ := finite_active_vertices v (g ^ 2) compactB
  have small : (frontier D U).Finite := by
    apply ((touchingEdges_finite D F.finite_toSet).image Prod.fst).subset
    rintro x ⟨y, edge, cross⟩
    obtain ⟨t, hit⟩ := hitEdges edge cross
    obtain ⟨u, member, active⟩ := starCover _ hit
    have endpoint : u = x ∨ u = y :=
      CutChart.hasVertex_of_active (c := CutChart.edge edge) (t := t) active
    have endpointIn : x ∈ F ∨ y ∈ F := by
      rcases endpoint with rfl | rfl
      · exact Or.inl member
      · exact Or.inr member
    exact ⟨(x, y), ⟨edge, endpointIn⟩, rfl⟩
  have cut : FiniteCut D U := ⟨leftInfinite, exchange ▸ leftInfinite.image δ.injective.injOn, small⟩
  have twice (x : V × Geometry.Schreier.Vertex (g ^ 2)) : δ (δ x) = x := by
    change (δ ^ (2 : ℕ)) x = x
    rw [powerDeckVertex_period, Equiv.Perm.one_apply]
  obtain ⟨W, tight, moves, within, outside, subset⟩ := exists_swapped_connected_cut_within
    connected δ twice (powerDeckVertex_adj v g 2) cut swap
  exact ⟨W, tight, moves, within, outside, fun {x y} edge cross =>
    hitEdges edge (subset (show (x, y) ∈ crossingPairs D W from ⟨edge, cross⟩)).2⟩

/-- The positioned tightening applied to the original locally shortest cut. -/
theorem LocallyShortestAxis.exists_tight_cut_supported_by_geometric_alternation {a g : G}
    (A : LocallyShortestAxis v a) (s : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (connected : (liftedGraph v (g ^ 2)).Preconnected) [Infinite (V × Geometry.Schreier.Vertex (g ^ 2))]
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g s (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g s (2 * n + 1) ↔ n ≤ o))
    (compact : IsCompact (clippedShoreBoundary (A.geometricSideOrbit g s) 0)) :
    let π := v.mapTotalSheet (identityCosetToCoset (g ^ 2))
    let S := A.geometricSideOrbit g s
    let B := π '' (clippedShoreBoundary S 0 ∪ clippedShoreBoundary S 1)
    let D := liftedGraph v (g ^ 2)
    ∃ U : Set (V × Geometry.Schreier.Vertex (g ^ 2)), FiniteCut D U ∧
      powerDeckVertex g 2 ⁻¹' U = Uᶜ ∧ (D.induce U).Preconnected ∧ (D.induce Uᶜ).Preconnected ∧
      ∀ {x y} (e : D.Adj x y), ¬ (x ∈ U ↔ y ∈ U) →
        ∃ t : unitInterval, liftedEdgePoint v (g ^ 2) e t ∈ B :=
  exists_tight_cut_supported_by_positioned_alternation A.positions s dim connected last compact

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.exists_tight_cut_supported_by_geometric_alternation

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_tight_cut_supported_by_positioned_alternation
