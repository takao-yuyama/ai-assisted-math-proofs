import WellNestedWordProblem.AnnulusSplitting.GenericCutPositions
import WellNestedWordProblem.AnnulusSplitting.GeometricStripWeight
import WellNestedWordProblem.AnnulusSplitting.CutTraceProjection
import WellNestedWordProblem.AnnulusSplitting.GeodesicDeck

/-! Distinct fixed edge coordinates downstairs rule out contacts on
edges for deck translates outside the specified cyclic subgroup. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTransverseDeckPositions {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "Cover" => CosetCover v (1 : G)

omit [Fintype V] [DecidableEq V] in
private theorem translateVertex_injective_in_deck (x : V × Geometry.Schreier.Vertex (1 : G)) :
    Function.Injective (fun g : G => translateVertex g x) := by
  intro g h same
  have sheets := congrArg Prod.snd same
  change translateIdentity g x.2 = translateIdentity h x.2 at sheets
  generalize x.2 = s at sheets
  induction s using Quotient.inductionOn with
  | _ k =>
    change Geometry.Schreier.vertex 1 (g * k) = Geometry.Schreier.vertex 1 (h * k) at sheets
    exact mul_right_cancel (identityCoset_injective sheets)

/-- An edge cut point has at most two active base vertices, also when
the sheet is changed by a deck map. -/
theorem not_all_active_in_triangle_of_cutEdgePoint {U : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (p : CutEdge v 1 U → EdgePosition) (e : CutEdge v 1 U) {z : Cover} (same : z.1 = (cutEdgePoint p e).1)
    (f : CoverCell v 1 3) : ¬ ∀ i : f.base.val, activeVertex v 1 z (liftedCellVertex v 1 f i) := by
  intro active
  let r : unitInterval := ⟨sideParameter (p e).val, (sideParameter_mem (p e).property).1.le,
    (sideParameter_mem (p e).property).2.le⟩
  have subset : f.base.val ⊆ {e.val.1.1, e.val.2.1} := by
    intro i hi
    have positive : 0 < z.1.val i := (active ⟨i, hi⟩).1
    rw [same] at positive
    change 0 < (liftedEdgePoint v 1 e.property.1 r).1.val i at positive
    rw [liftedEdgePoint_coord] at positive
    by_contra outside
    have first : i ≠ e.val.1.1 := fun h => outside (h.symm ▸ Finset.mem_insert_self _ _)
    have last : i ≠ e.val.2.1 := fun h => outside (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
    simp [vertex, first, last] at positive
  have size := Finset.card_le_card subset
  rw [f.base.property.2, Finset.card_pair e.property.1.1.ne] at size
  omega

omit [Fintype V] in
/-- Two markers on the same lifted edge have distinct periodic indices
when the deck map is outside the given cyclic subgroup. -/
theorem projected_cutEdge_ne_deck_image_of_shared_cell (g : G) (outside : ∀ k : ℤ, a ^ k ≠ g)
    (e : RegularCutEdge v a S) (d : CutEdge v 1 (translateVertex g ⁻¹' regularCutSide v a S))
    (cell : cutEdgeCell v 1 _ e = cutEdgeCell v 1 _ d) :
    let E := sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
      (S := regularCutSide v a S)
    projectRegularCutEdge v a e ≠ projectRegularCutEdge v a (E d) := by
  let U := regularCutSide v a S
  let E := sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g) (S := U)
  change projectRegularCutEdge v a e ≠ projectRegularCutEdge v a (E d)
  intro project
  have base : e.val.1.1 = d.val.1.1 := congrArg (fun r : CutEdge v a S => r.val.1.1) project
  have left := (cutEdgeEnds v 1 U e).1
  have right : (cutEdgeCell v 1 U e).HasVertex d.val.1 :=
    cell.symm ▸ (cutEdgeEnds v 1 _ d).1
  have source : e.val.1 = d.val.1 := Prod.ext base
    (left.sheet.symm.trans (by simpa only [base] using right.sheet))
  obtain ⟨k, equal⟩ := exists_translate_of_projectRegularCutEdge_eq v a project
  have eq : translateVertex (a ^ k) e.val.1 = translateVertex g d.val.1 :=
    congrArg (fun r : RegularCutEdge v a S => r.val.1) equal
  rw [← source] at eq
  exact outside k (translateVertex_injective_in_deck e.val.1 eq)

set_option maxHeartbeats 1400000 in
/-- Distinct canonical cut positions force intersections with
nonperiodic translates into interiors of transverse triangles. In
particular, no marked cut edge point belongs to such a translate. -/
theorem transverse_intersection_of_distinct_canonical_cut_positions
    (p : CutEdge v a S → EdgePosition)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (g : G) (outside : ∀ k : ℤ, a ^ k ≠ g) :
    let U := regularCutSide v a S
    let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a S :=
      sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
    let q := p ∘ projectRegularCutEdge v a
    let Z := cutGeodesicTrace v 1 q
    let W := v.mapTotalSheet (translateIdentity g) ⁻¹' Z
    (∀ z ∈ Z ∩ W, ∃ f : CoverCell v 1 3, cutFaceChordsCross v 1 q (q ∘ E) f ∧
      ∀ i : f.base.val, activeVertex v 1 z (liftedCellVertex v 1 f i)) ∧
    ∀ e : RegularCutEdge v a S, cutEdgePoint q e ∉ W := by
  let U := regularCutSide v a S
  let σ := identityDeckSheet g
  let action := identityDeckSheet_action g
  let E := sheetCutEdgeEquiv v 1 σ action (S := U)
  let q := p ∘ projectRegularCutEdge v a
  let W := v.mapTotalSheet (translateIdentity g) ⁻¹' cutGeodesicTrace v 1 q
  have asTrace : W = cutGeodesicTrace v 1 (q ∘ E) :=
    cutGeodesicTrace_sheetPullback v 1 σ action q
  have coordinates (e : RegularCutEdge v a S) :
      cutCoordinate v 1 e (q e) = cutCoordinate v a (projectRegularCutEdge v a e) (q e) :=
    cutCoordinate_mapSheet v (identityCosetToCoset a) (identityCosetToCoset_equivariant a) e (q e)
  have transverse (z : Cover) (hit : z ∈ cutGeodesicTrace v 1 q ∩ W) :
      ∃ f : CoverCell v 1 3, cutFaceChordsCross v 1 q (q ∘ E) f ∧
        ∀ i : f.base.val, activeVertex v 1 z (liftedCellVertex v 1 f i) := by
    rw [asTrace] at hit
    rcases cutGeodesicTrace_transverse_or_shared_endpoint v 1 q (q ∘ E) hit with crossed | ⟨e, d, cell, coord⟩
    · exact crossed
    have deckCoordinates := cutCoordinate_sheetCutEdgeEquiv v 1 σ action d (q (E d))
    change cutCoordinate v 1 e (q e) = cutCoordinate v 1 d (q (E d)) at coord
    rw [deckCoordinates, coordinates e, coordinates (E d)] at coord
    exact (projected_cutEdge_ne_deck_image_of_shared_cell g outside e d cell (distinct coord)).elim
  refine ⟨transverse, fun e hit => ?_⟩
  obtain ⟨f, _, active⟩ := transverse (cutEdgePoint q e) ⟨cutEdgePoint_mem_trace q e, hit⟩
  exact not_all_active_in_triangle_of_cutEdgePoint q e rfl f active

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.transverse_intersection_of_distinct_canonical_cut_positions
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.not_all_active_in_triangle_of_cutEdgePoint
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.projected_cutEdge_ne_deck_image_of_shared_cell
