import WellNestedWordProblem.AnnulusSplitting.TrackTriangles
import WNContinuousIntegerLine
import WNGraphCutRays
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Realization of proper graph lines as continuous proper maps in the coset cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Filter Set WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open scoped Topology

noncomputable section

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTrackProperLine : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

/-- The lifted simplicial cover is Hausdorff. -/
theorem t2Space_cover : T2Space (CosetCover v a) := by
  refine ⟨fun {p q} different => ?_⟩
  by_cases base : projection v a p = projection v a q
  · exact (isCoveringMap v a).isSeparatedMap p q base different
  obtain ⟨U, W, hU, hW, hp, hq, disjoint⟩ := t2_separation base
  have continuous := (isCoveringMap v a).continuous
  exact ⟨_, _, hU.preimage continuous, hW.preimage continuous, hp, hq, disjoint.preimage _⟩

private theorem weaklyLocallyCompactSpace_cover : WeaklyLocallyCompactSpace (CosetCover v a) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨e, hp, _⟩ := (isCoveringMap v a).isLocalHomeomorph p
  let _ : LocallyCompactSpace e.target := e.open_target.locallyCompactSpace
  let _ : LocallyCompactSpace e.source := e.toHomeomorphSourceTarget.isOpenEmbedding.locallyCompactSpace
  obtain ⟨C, compact, nearby⟩ := exists_compact_mem_nhds (⟨p, hp⟩ : e.source)
  refine ⟨Subtype.val '' C, compact.image continuous_subtype_val, ?_⟩
  rw [← e.open_source.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨p, hp⟩ : e.source)]
  exact image_mem_map nearby

variable {x y : V × Geometry.Schreier.Vertex a}

private theorem continuous_liftedEdgePoint (edge : (liftedGraph v a).Adj x y) :
    Continuous (liftedEdgePoint v a edge) :=
  (v.liftFace edge.1.2 (Finset.mem_insert_self x.1 _) x.2).continuous.comp
    (simplexPath (faceVertex (K := K) (a := x.1) (by simp))
      (faceVertex (K := K) (a := y.1) (by simp))).continuous

private theorem liftedEdgePoint_zero (edge : (liftedGraph v a).Adj x y) :
    liftedEdgePoint v a edge 0 = (fiberAtVertex v a x.1 x.2).val := by
  rw [liftedEdgePoint, Path.source, v.liftFace_vertex, v.self, Voltage.rightAct_one]

private theorem liftedEdgePoint_one (edge : (liftedGraph v a).Adj x y) :
    liftedEdgePoint v a edge 1 = (fiberAtVertex v a y.1 y.2).val := by
  rw [liftedEdgePoint, Path.target, v.liftFace_vertex]
  have arrives : Voltage.rightAct (A := Geometry.Schreier.Vertex a) (v.value x.1 y.1) x.2 = y.2 := edge.2
  rw [arrives]

private theorem activeVertex_liftFace {F : Finset V} (face : F ∈ K.faces) {root : V}
    (hr : root ∈ F) (s : Geometry.Schreier.Vertex a) (p : simplex F) {z : V × Geometry.Schreier.Vertex a}
    (hz : activeVertex v a (v.liftFace face hr s p) z) :
    z.1 ∈ F ∧ z.2 = Voltage.rightAct (v.value root z.1) s := by
  have member : z.1 ∈ F := mem_face_of_openStar hz.1 p.property
  exact ⟨member, hz.2.symm.trans (v.sheetAt_liftFace face hr member s p)⟩

private theorem activeVertex_at_liftedEdge (edge : (liftedGraph v a).Adj x y) (t : unitInterval)
    {z : V × Geometry.Schreier.Vertex a} (active : activeVertex v a (liftedEdgePoint v a edge t) z) :
    z = x ∨ z = y := by
  unfold liftedEdgePoint at active
  obtain ⟨member, sheet⟩ := activeVertex_liftFace v a _ _ _ _ active
  rcases Finset.mem_insert.mp member with hx | hy
  · exact Or.inl (Prod.ext hx (by simpa only [hx, v.self, Voltage.rightAct_one] using sheet))
  · have hy := Finset.mem_singleton.mp hy
    have arrives : Voltage.rightAct (A := Geometry.Schreier.Vertex a) (v.value x.1 y.1) x.2 = y.2 := edge.2
    exact Or.inr (Prod.ext hy (by simpa only [hy, arrives] using sheet))

/-- A lifted vertex has just one active vertex. -/
theorem activeVertex_at_liftedVertex {z : V × Geometry.Schreier.Vertex a}
    (active : activeVertex v a (fiberAtVertex v a x.1 x.2).val z) : z = x := by
  have h := Finset.mem_singleton_self x.1
  have point : v.liftFace (K.singleton_mem x.1) h x.2 (faceVertex (K := K) h) =
      (fiberAtVertex v a x.1 x.2).val := by
    rw [v.liftFace_vertex, v.self, Voltage.rightAct_one]
  rw [← point] at active
  obtain ⟨member, sheet⟩ := activeVertex_liftFace v a _ _ _ _ active
  have hx := Finset.mem_singleton.mp member
  exact Prod.ext hx (by simpa only [hx, v.self, Voltage.rightAct_one] using sheet)

variable (line : ProperLine (liftedGraph v a))

private def lineSegment (i : ℤ) : C(unitInterval, CosetCover v a) := by
  classical
  exact if same : line.atV i = line.atV (i+1) then
    ContinuousMap.const _ (fiberAtVertex v a (line.atV i).1 (line.atV i).2).val
  else
    ⟨liftedEdgePoint v a ((line.step i).resolve_left same), continuous_liftedEdgePoint v a _⟩

private theorem lineSegment_zero (i : ℤ) :
    lineSegment v a line i 0 = (fiberAtVertex v a (line.atV i).1 (line.atV i).2).val := by
  unfold lineSegment
  split
  · rfl
  · rename_i different
    exact liftedEdgePoint_zero v a ((line.step i).resolve_left different)

private theorem lineSegment_one (i : ℤ) :
    lineSegment v a line i 1 = (fiberAtVertex v a (line.atV (i+1)).1 (line.atV (i+1)).2).val := by
  unfold lineSegment
  split
  · rename_i same
    exact congrArg (fun x : V × Geometry.Schreier.Vertex a => (fiberAtVertex v a x.1 x.2).val) same
  · rename_i different
    exact liftedEdgePoint_one v a ((line.step i).resolve_left different)

private theorem lineSegment_matching (i : ℤ) :
    lineSegment v a line i 1 = lineSegment v a line (i+1) 0 :=
  (lineSegment_one v a line i).trans (lineSegment_zero v a line (i+1)).symm

/-- Traverse the lifted graph line affinely on each unit interval, allowing stationary steps. -/
def realizeLine : C(ℝ, CosetCover v a) :=
  Geometry.IntegerLine.glue (lineSegment v a line) (lineSegment_matching v a line)

theorem realizeLine_int (i : ℤ) :
    realizeLine v a line (i : ℝ) = (fiberAtVertex v a (line.atV i).1 (line.atV i).2).val :=
  (Geometry.IntegerLine.glue_int _ _ i).trans (lineSegment_zero v a line i)

private theorem activeVertex_on_realizeLine {i : ℤ} {t : ℝ} (ht : t ∈ Geometry.IntegerLine.cell i)
    {z : V × Geometry.Schreier.Vertex a} (active : activeVertex v a (realizeLine v a line t) z) :
    z = line.atV i ∨ z = line.atV (i+1) := by
  rw [realizeLine, Geometry.IntegerLine.glue_on_cell _ _ i ht] at active
  unfold lineSegment at active
  split at active
  · exact Or.inl (activeVertex_at_liftedVertex v a active)
  · rename_i different
    exact activeVertex_at_liftedEdge v a ((line.step i).resolve_left different) _ active

theorem height_realizeLine_on_cell (S : Set (V × Geometry.Schreier.Vertex a)) {i : ℤ} {t : ℝ}
    (ht : t ∈ Geometry.IntegerLine.cell i) :
    height v a S (realizeLine v a line t) = edgeValue S (line.atV i) (line.atV (i+1)) (t-(i : ℝ)) := by
  rw [realizeLine, Geometry.IntegerLine.glue_on_cell _ _ i ht]
  unfold lineSegment
  split
  · rename_i same
    change height v a S (fiberAtVertex v a (line.atV i).1 (line.atV i).2).val = _
    rw [height_at_vertex v a (S := S) (line.atV i), ← same]
    unfold edgeValue
    ring
  · rename_i different
    exact height_liftedEdgePoint v a ((line.step i).resolve_left different) _

/-- Finitely many of the open vertex stars cover a compact set. -/
theorem finite_active_vertices {C : Set (CosetCover v a)} (compact : IsCompact C) :
    ∃ F : Finset (V × Geometry.Schreier.Vertex a), ∀ p ∈ C, ∃ z ∈ F, activeVertex v a p z := by
  obtain ⟨F, covers⟩ := compact.elim_finite_subcover
    (fun z => {p | activeVertex v a p z}) (isOpen_activeVertex v a) (by
      intro p _
      obtain ⟨i, hi⟩ := exists_positive K p.1
      exact mem_iUnion.mpr ⟨vertexAt v a p i, activeVertex_at v a hi⟩)
  refine ⟨F, fun p hp => ?_⟩
  obtain ⟨z, member, active⟩ := mem_iUnion₂.mp (covers hp)
  exact ⟨z, member, active⟩

private theorem index_bounds {i : ℤ} {N : ℕ} (h : i.natAbs < N) :
    -(N : ℝ) ≤ (i : ℝ) ∧ (i : ℝ) ≤ (N : ℝ) := by
  have lower : -(N : ℤ) ≤ i := by omega
  have upper : i ≤ (N : ℤ) := by omega
  exact ⟨by exact_mod_cast lower, by exact_mod_cast upper⟩

/-- Every compact set in the cover has compact preimage under the realized graph line. -/
theorem isCompact_preimage_realizeLine {C : Set (CosetCover v a)} (compact : IsCompact C) :
    IsCompact (realizeLine v a line ⁻¹' C) := by
  let _ := t2Space_cover v a
  obtain ⟨F, supports⟩ := finite_active_vertices v a compact
  obtain ⟨N, escape⟩ := line.escape F
  refine (isCompact_Icc (a := -(N : ℝ)-2) (b := (N : ℝ)+2)).of_isClosed_subset
    (compact.isClosed.preimage (realizeLine v a line).continuous) ?_
  intro t ht
  let i := ⌊t⌋
  have cell := Geometry.IntegerLine.mem_floor_cell t
  have lower : (i : ℝ) ≤ t := cell.1
  have upper : t ≤ (i : ℝ) + 1 := cell.2
  obtain ⟨z, hz, active⟩ := supports _ ht
  rcases activeVertex_on_realizeLine v a line cell active with left | right
  · have abs : i.natAbs < N := lt_of_not_ge (fun large => escape i large (left ▸ hz))
    obtain ⟨lo, hi⟩ := index_bounds abs
    exact ⟨by linarith, by linarith⟩
  · have abs : (i+1).natAbs < N := lt_of_not_ge (fun large => escape (i+1) large (right ▸ hz))
    obtain ⟨lo, hi⟩ := index_bounds abs
    push_cast at lo hi
    exact ⟨by linarith, by linarith⟩

theorem isProperMap_realizeLine : IsProperMap (realizeLine v a line) := by
  let _ := t2Space_cover v a
  let _ := weaklyLocallyCompactSpace_cover v a
  exact isProperMap_iff_isCompact_preimage.mpr
    ⟨(realizeLine v a line).continuous, fun _ => isCompact_preimage_realizeLine v a line⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
