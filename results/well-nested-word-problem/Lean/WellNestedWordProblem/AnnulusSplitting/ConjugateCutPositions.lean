import WellNestedWordProblem.AnnulusSplitting.ConjugateAxis
import WellNestedWordProblem.AnnulusSplitting.FragmentArcMarkers

/-! The canonical coordinates of a positioned trace are preserved by
conjugating the cyclic cover, even when the representing cut changes. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusConjugateCutPositions {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a b g : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)} {U : Set (V × Geometry.Schreier.Vertex b)}

private def canonicalArcParameter (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S) : unitInterval :=
  ⟨sideParameter (cutCoordinate v a e (p e)).val,
    (sideParameter_mem (cutCoordinate v a e (p e)).property).1.le,
    (sideParameter_mem (cutCoordinate v a e (p e)).property).2.le⟩

private theorem cutEdgePoint_canonicalArcParameter (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S) :
    cutEdgePoint p e = (cutEdgeCell v a S e).realization (by decide)
      (edgeParameter (cutEdgeCell v a S e).base (canonicalArcParameter p e)) :=
  (geodesicVertex_eq_liftedEdgePoint v p e).symm

/-- The edge cell and the canonical coordinate determine the
marked point, independently of the orientation of the cut edge. -/
theorem cutEdgePoint_eq_of_cell_eq_and_coordinate_eq
    {T : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v a T → EdgePosition)
    {e : CutEdge v a S} {f : CutEdge v a T}
    (cell : cutEdgeCell v a S e = cutEdgeCell v a T f)
    (coord : cutCoordinate v a e (p e) = cutCoordinate v a f (q f)) :
    cutEdgePoint p e = cutEdgePoint q f := by
  have param : canonicalArcParameter p e = canonicalArcParameter q f :=
    Subtype.ext (congrArg (fun t : EdgePosition => sideParameter t.val) coord)
  rw [cutEdgePoint_canonicalArcParameter, cutEdgePoint_canonicalArcParameter, cell, param]

private theorem edgeParameter_last_coord (e : Cell K 2) (t : unitInterval) :
    (edgeParameter e t).val (edgeLast e).val = (t : ℝ) := by
  rw [edgeParameter_coord]
  simp [vertex, (edgeFirst_ne_edgeLast e).symm]

set_option maxHeartbeats 1300000 in
private theorem exists_matching_cut_edge
    (σ : Geometry.Schreier.Vertex b ≃ Geometry.Schreier.Vertex a)
    (action : ∀ (k : G) (x : Geometry.Schreier.Vertex b), σ (Voltage.rightAct k x) = Voltage.rightAct k (σ x))
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v b U → EdgePosition)
    (trace : cutGeodesicTrace v b q = v.mapTotalSheet σ ⁻¹' cutGeodesicTrace v a p)
    (e : CutEdge v b U) : ∃ d : CutEdge v a S,
      cutEdgeCell v a S d = (cutEdgeCell v b U e).mapSheet σ action ∧
        cutCoordinate v a d (p d) = cutCoordinate v b e (q e) := by
  let c := (cutEdgeCell v b U e).mapSheet σ action
  let z := v.mapTotalSheet σ (cutEdgePoint q e)
  have onTrace : z ∈ cutGeodesicTrace v a p :=
    show cutEdgePoint q e ∈ v.mapTotalSheet σ ⁻¹' cutGeodesicTrace v a p from trace ▸ cutEdgePoint_mem_trace q e
  have atB : z = c.realization (by decide) (edgeParameter c.base (canonicalArcParameter q e)) := by
    change v.mapTotalSheet σ (cutEdgePoint q e) = _
    rw [cutEdgePoint_canonicalArcParameter, v.mapTotalSheet_realization σ action]
    rfl
  have equivariant (k : G) (x : Geometry.Schreier.Vertex a) :
      id (Voltage.rightAct k x) = Voltage.rightAct k (id x) := rfl
  obtain ⟨d, point, cell⟩ := exists_cutEdgePoint_of_projected_trace_in_edge p id equivariant
    onTrace (c := c) ⟨_, atB.symm⟩
  have cell' : cutEdgeCell v a S d = c := cell
  refine ⟨d, cell', ?_⟩
  have atA : cutEdgePoint p d = c.realization (by decide) (edgeParameter c.base (canonicalArcParameter p d)) := by
    rw [cutEdgePoint_canonicalArcParameter, cell']
  have agree := congrArg (fun z : CosetCover v a => z.1.val (edgeLast c.base).val)
    (atA.symm.trans (point.trans atB))
  change (edgeParameter c.base (canonicalArcParameter p d)).val (edgeLast c.base).val =
    (edgeParameter c.base (canonicalArcParameter q e)).val (edgeLast c.base).val at agree
  rw [edgeParameter_last_coord, edgeParameter_last_coord] at agree
  exact Subtype.ext (sideParameter_strictMonoOn.injOn (cutCoordinate v a d (p d)).property
    (cutCoordinate v b e (q e)).property agree)

/-- The trace determines the crossed edge cells and their canonical
positions, independently of the choice of vertex shore. -/
theorem exists_cutEdgeEquiv_of_sheet_equiv_trace
    (σ : Geometry.Schreier.Vertex b ≃ Geometry.Schreier.Vertex a)
    (action : ∀ (k : G) (x : Geometry.Schreier.Vertex b), σ (Voltage.rightAct k x) = Voltage.rightAct k (σ x))
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v b U → EdgePosition)
    (trace : cutGeodesicTrace v b q = v.mapTotalSheet σ ⁻¹' cutGeodesicTrace v a p) :
    ∃ E : CutEdge v b U ≃ CutEdge v a S,
      (∀ e, (cutEdgeCell v b U e).mapSheet σ action = cutEdgeCell v a S (E e)) ∧
      ∀ e, cutCoordinate v b e (q e) = cutCoordinate v a (E e) (p (E e)) := by
  let up := LiftedCell.mapSheet (σ : Geometry.Schreier.Vertex b → Geometry.Schreier.Vertex a) action (k := 2) (v := v)
  have undo (k : G) (x : Geometry.Schreier.Vertex a) :
      σ.symm (Voltage.rightAct k x) = Voltage.rightAct k (σ.symm x) := by
    apply σ.injective
    rw [σ.apply_symm_apply, action, σ.apply_symm_apply]
  let back := LiftedCell.mapSheet (σ.symm : Geometry.Schreier.Vertex a → Geometry.Schreier.Vertex b) undo (k := 2) (v := v)
  have left (c : CoverCell v b 2) : back (up c) = c := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < c.base.val.card by rw [c.base.property.2]; decide)
    exact LiftedCell.eq_of_base_and_sheet rfl hx hx (σ.symm_apply_apply (c.sheet ⟨x,hx⟩))
  have right (c : CoverCell v a 2) : up (back c) = c := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < c.base.val.card by rw [c.base.property.2]; decide)
    exact LiftedCell.eq_of_base_and_sheet rfl hx hx (σ.apply_symm_apply (c.sheet ⟨x,hx⟩))
  have reverseTrace : cutGeodesicTrace v a p = v.mapTotalSheet σ.symm ⁻¹' cutGeodesicTrace v b q := by
    rw [trace, ← Set.preimage_comp]
    have inverse : v.mapTotalSheet σ ∘ v.mapTotalSheet σ.symm = id := by
      funext z
      obtain ⟨u, t⟩ := z
      exact congrArg (fun w : Geometry.Schreier.Vertex a => (⟨u, w⟩ : CosetCover v a)) (σ.apply_symm_apply t)
    rw [inverse]
    rfl
  choose d cell coord using exists_matching_cut_edge σ action p q trace
  have inj : Function.Injective d := by
    intro e f eq
    exact cutEdgeCell_injective U ((show Function.Injective up from Function.LeftInverse.injective left)
      ((cell e).symm.trans ((congrArg (cutEdgeCell v a S) eq).trans (cell f))))
  have onto : Function.Surjective d := by
    intro e
    obtain ⟨r, matching, _⟩ := exists_matching_cut_edge σ.symm undo q p reverseTrace e
    exact ⟨r, cutEdgeCell_injective S ((cell r).trans
      ((congrArg up matching).trans (right (cutEdgeCell v a S e))))⟩
  exact ⟨Equiv.ofBijective d ⟨inj, onto⟩, fun e => (cell e).symm, fun e => (coord e).symm⟩

/-- The marked points of an equivariant pullback of the cyclic trace
have the same canonical coordinates on the corresponding edges. -/
theorem canonicalCutPositions_injective_of_sheet_equiv_trace
    (σ : Geometry.Schreier.Vertex b ≃ Geometry.Schreier.Vertex a)
    (action : ∀ (k : G) (x : Geometry.Schreier.Vertex b), σ (Voltage.rightAct k x) = Voltage.rightAct k (σ x))
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v b U → EdgePosition)
    (trace : cutGeodesicTrace v b q = v.mapTotalSheet σ ⁻¹' cutGeodesicTrace v a p)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e))) :
    Function.Injective (fun e => cutCoordinate v b e (q e)) := by
  obtain ⟨E, _, coords⟩ := exists_cutEdgeEquiv_of_sheet_equiv_trace σ action p q trace
  intro e f equal
  exact E.injective (distinct ((coords e).symm.trans (equal.trans (coords f))))

/-- A sheet-equivalent trace has the same weight and total length,
including when the two chosen vertex shores differ. -/
theorem cutComplexity_eq_of_sheet_equiv_trace
    (σ : Geometry.Schreier.Vertex b ≃ Geometry.Schreier.Vertex a)
    (action : ∀ (k : G) (x : Geometry.Schreier.Vertex b), σ (Voltage.rightAct k x) = Voltage.rightAct k (σ x))
    (cut : FiniteCut (liftedGraph v a) S) (test : FiniteCut (liftedGraph v b) U)
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v b U → EdgePosition)
    (trace : cutGeodesicTrace v b q = v.mapTotalSheet σ ⁻¹' cutGeodesicTrace v a p) :
    (crossingEdges (liftedGraph v b) U).ncard = (crossingEdges (liftedGraph v a) S).ncard ∧
      cutTotalLength v b test q = cutTotalLength v a cut p := by
  obtain ⟨E, edge, position⟩ := exists_cutEdgeEquiv_of_sheet_equiv_trace σ action p q trace
  refine ⟨Nat.card_congr E, ?_⟩
  let u := cutNormalType v b U
  let s := cutNormalType v a S
  let σ' := sheetIncidenceCover (σ : Geometry.Schreier.Vertex b → Geometry.Schreier.Vertex a) action v
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  let _ : Finite (CutEdge v b U) := test.finite_crossingEdges.to_subtype
  let _ := (incidenceCover v (Geometry.Schreier.Vertex a)).finite_germs s
  let _ := (incidenceCover v (Geometry.Schreier.Vertex b)).finite_germs u
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (σ'.project u).edge) :=
    Finite.of_injective (σ'.germEquiv u).symm (σ'.germEquiv u).symm.injective
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (s.reindex E).edge) :=
    Finite.of_injective (s.reindexGermEquiv E) (s.reindexGermEquiv E).injective
  let P (e : CutEdge v a S) := cutCoordinate v a e (p e)
  let Q (e : CutEdge v b U) := cutCoordinate v b e (q e)
  have reindexed : σ'.project u = s.reindex E := eq_reindex_cutNormalType_of_edge_eq v a _ E edge
  have coord : Q = P ∘ E := funext position
  change u.totalLength (liftedHyperbolicCost v b) Q = s.totalLength (liftedHyperbolicCost v a) P
  calc
    _ = (σ'.project u).totalLength (liftedHyperbolicCost v a) Q :=
      (σ'.project_totalLength_of_finite_germs u (liftedHyperbolicCost v a) Q).symm
    _ = (s.reindex E).totalLength (liftedHyperbolicCost v a) Q :=
      (σ'.project u).totalLength_of_eq (liftedHyperbolicCost v a) reindexed Q
    _ = _ := coord.symm ▸ s.totalLength_reindex (liftedHyperbolicCost v a) E P

set_option maxHeartbeats 1200000 in
private theorem LocallyShortestAxis.exists_sheet_equiv_trace_of_deck_translate
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v (MulAut.conj g a))
    {p : CutEdge v a A.shore → EdgePosition}
    {q : CutEdge v (MulAut.conj g a) B.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (positionsB : B.positions = q ∘ projectRegularCutEdge v (MulAut.conj g a))
    (trace : B.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace) :
    ∃ σ : Geometry.Schreier.Vertex (MulAut.conj g a) ≃ Geometry.Schreier.Vertex a,
      (∀ (k : G) (x : Geometry.Schreier.Vertex (MulAut.conj g a)),
        σ (Voltage.rightAct k x) = Voltage.rightAct k (σ x)) ∧
      cutGeodesicTrace v (MulAut.conj g a) q = v.mapTotalSheet σ ⁻¹' cutGeodesicTrace v a p := by
  let b := MulAut.conj g a
  have conjugate : MulAut.conj g⁻¹ b = a := by
    change g⁻¹ * (g * a * g⁻¹) * (g⁻¹)⁻¹ = a
    group
  have compatible : (Subgroup.zpowers b).map (MulAut.conj g⁻¹).toMonoidHom = Subgroup.zpowers a := by
    rw [MonoidHom.map_zpowers]
    exact congrArg Subgroup.zpowers conjugate
  let σ := Geometry.Schreier.conjugateSheetEquiv g⁻¹ compatible
  have action (k : G) (x : Geometry.Schreier.Vertex b) :
      σ (Voltage.rightAct k x) = Voltage.rightAct k (σ x) :=
    Geometry.Schreier.conjugateSheetEquiv_rightTranslate g⁻¹ compatible k x
  let πB := v.mapTotalSheet (identityCosetToCoset b)
  let πA := v.mapTotalSheet (identityCosetToCoset a)
  let shift := v.mapTotalSheet (translateIdentity g⁻¹)
  have commutes (x : CosetCover v (1 : G)) : v.mapTotalSheet σ (πB x) = πA (shift x) := by
    obtain ⟨u,s⟩ := x
    induction s using Quotient.inductionOn
    rfl
  have transformed : cutGeodesicTrace v b q = v.mapTotalSheet σ ⁻¹' cutGeodesicTrace v a p := by
    ext z
    obtain ⟨x,rfl⟩ := (mapTotalSheet_identityCosetToCoset_properties (v := v) b).2.2 z
    change x ∈ πB ⁻¹' cutGeodesicTrace v b q ↔ v.mapTotalSheet σ (πB x) ∈ cutGeodesicTrace v a p
    rw [commutes]
    change x ∈ πB ⁻¹' cutGeodesicTrace v b q ↔ shift x ∈ πA ⁻¹' cutGeodesicTrace v a p
    change x ∈ v.mapTotalSheet (identityCosetToCoset b) ⁻¹' cutGeodesicTrace v b q ↔
      shift x ∈ v.mapTotalSheet (identityCosetToCoset a) ⁻¹' cutGeodesicTrace v a p
    rw [cutGeodesicTrace_preimage_identity, cutGeodesicTrace_preimage_identity, ← positions, ← positionsB]
    rw [show cutGeodesicTrace v 1 B.positions = shift ⁻¹' cutGeodesicTrace v 1 A.positions from trace]
    rfl
  exact ⟨σ, action, transformed⟩

/-- Moving an axis by a deck map preserves distinct canonical cut
positions after descending to the conjugate period. -/
theorem LocallyShortestAxis.distinct_cutCoordinates_of_deck_translate
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v (MulAut.conj g a))
    {p : CutEdge v a A.shore → EdgePosition}
    {q : CutEdge v (MulAut.conj g a) B.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (positionsB : B.positions = q ∘ projectRegularCutEdge v (MulAut.conj g a))
    (trace : B.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e))) :
    Function.Injective (fun e => cutCoordinate v (MulAut.conj g a) e (q e)) := by
  obtain ⟨σ, action, transformed⟩ := A.exists_sheet_equiv_trace_of_deck_translate B positions positionsB trace
  exact canonicalCutPositions_injective_of_sheet_equiv_trace σ action p q transformed distinct

/-- Passing to the conjugate periodic axis preserves both components
of its positioned cyclic cut complexity. -/
theorem LocallyShortestAxis.cutComplexity_eq_of_deck_translate
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v (MulAut.conj g a))
    {p : CutEdge v a A.shore → EdgePosition}
    {q : CutEdge v (MulAut.conj g a) B.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (positionsB : B.positions = q ∘ projectRegularCutEdge v (MulAut.conj g a))
    (trace : B.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace) :
    (crossingEdges (liftedGraph v (MulAut.conj g a)) B.shore).ncard =
      (crossingEdges (liftedGraph v a) A.shore).ncard ∧
    cutTotalLength v (MulAut.conj g a) B.finiteCut q = cutTotalLength v a A.finiteCut p := by
  obtain ⟨σ, action, transformed⟩ := A.exists_sheet_equiv_trace_of_deck_translate B positions positionsB trace
  exact cutComplexity_eq_of_sheet_equiv_trace σ action A.finiteCut B.finiteCut p q transformed

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.cutComplexity_eq_of_deck_translate
