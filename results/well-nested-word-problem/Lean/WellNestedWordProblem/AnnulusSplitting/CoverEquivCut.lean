import WellNestedWordProblem.AnnulusSplitting.CutTraceProjection

/-! Equivalent cyclic covers have the same minimum cut complexity,
with all transverse endpoint positions transported. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCoverEquivCut {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) {a b : G} (σ : Geometry.Schreier.Vertex b ≃ Geometry.Schreier.Vertex a)
variable (action : ∀ (k : G) (x : Geometry.Schreier.Vertex b), σ (Voltage.rightAct k x) = Voltage.rightAct k (σ x))
variable {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "H" => (Equiv.prodCongr (Equiv.refl V) σ)
local notation "U" => (H ⁻¹' S)

include action in
private theorem sheetEquiv_adj_iff {x y : V × Geometry.Schreier.Vertex b} :
    (liftedGraph v a).Adj (H x) (H y) ↔ (liftedGraph v b).Adj x y := by
  change ((baseGraph K).Adj x.1 y.1 ∧ Voltage.rightAct (v.value x.1 y.1) (σ x.2) = σ y.2) ↔
    ((baseGraph K).Adj x.1 y.1 ∧ Voltage.rightAct (v.value x.1 y.1) x.2 = y.2)
  rw [← action,σ.injective.eq_iff]

include action in
/-- Taking the inverse image under an equivariant sheet equivalence
preserves finite cuts. -/
theorem finiteCut_sheetEquivPreimage (cut : FiniteCut (liftedGraph v a) S) :
    FiniteCut (liftedGraph v b) U :=
  cut.pullback_of_finite_fibers H (H).surjective
    (fun _ finite => finite.preimage (H).injective.injOn)
    (fun e => Or.inr ((sheetEquiv_adj_iff v σ action).mpr e))

def mapSheetCutEdgeEquiv : CutEdge v b U ≃ CutEdge v a S :=
  Equiv.ofBijective (mapSheetCutEdge v σ action) ⟨by
    intro e d same
    apply Subtype.ext
    exact Prod.ext ((H).injective (congrArg (fun t : CutEdge v a S => t.val.1) same))
      ((H).injective (congrArg (fun t : CutEdge v a S => t.val.2) same)),
    mapSheetCutEdge_surjective v σ action σ.surjective⟩

include action in
private theorem weight_sheetEquivPreimage :
    (crossingEdges (liftedGraph v b) U).ncard = (crossingEdges (liftedGraph v a) S).ncard :=
  Nat.card_congr (mapSheetCutEdgeEquiv v σ action)

private theorem project_cutNormalType_sheetEquivPreimage :
    (LiftedCell.sheetIncidenceCover (σ : Geometry.Schreier.Vertex b → Geometry.Schreier.Vertex a) action v).project
      (cutNormalType v b U) = (cutNormalType v a S).reindex (mapSheetCutEdgeEquiv v σ action) :=
  eq_reindex_cutNormalType_of_edge_eq v a _ _ (mapSheet_cutEdgeCell v σ action)

include action in
theorem arcGraph_preconnected_sheetEquivPreimage (connected : (cutNormalType v a S).arcGraph.Preconnected) :
    (cutNormalType v b U).arcGraph.Preconnected := by
  rw [← IncidenceCover.project_arcGraph (LiftedCell.sheetIncidenceCover
    (σ : Geometry.Schreier.Vertex b → Geometry.Schreier.Vertex a) action v),project_cutNormalType_sheetEquivPreimage]
  exact ((cutNormalType v a S).preconnected_reindex_iff _).mpr connected

variable [Fintype V]

private theorem cutTotalLength_sheetEquivPreimage (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) :
    cutTotalLength v b (finiteCut_sheetEquivPreimage v σ action cut) (p ∘ mapSheetCutEdge v σ action) =
      cutTotalLength v a cut p := by
  let E := mapSheetCutEdgeEquiv v σ action (S := S)
  let s := cutNormalType v b U
  let r := cutNormalType v a S
  let con := LiftedCell.sheetIncidenceCover (σ : Geometry.Schreier.Vertex b → Geometry.Schreier.Vertex a) action v
  let P (e : CutEdge v a S) := cutCoordinate v a e (p e)
  let Q (e : CutEdge v b U) := cutCoordinate v b e (p (E e))
  have positions : Q = P ∘ E := funext fun e => cutCoordinate_mapSheet v σ action e (p (E e))
  let _ : Finite (CutEdge v b U) := (finiteCut_sheetEquivPreimage v σ action cut).finite_crossingEdges.to_subtype
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex b)) s.edge) :=
    (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex b)).finite_germs s
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) r.edge) :=
    (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).finite_germs r
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (con.project s).edge) :=
    Finite.of_injective (con.germEquiv s).symm (con.germEquiv s).symm.injective
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (r.reindex E).edge) :=
    Finite.of_injective (r.reindexGermEquiv E) (r.reindexGermEquiv E).injective
  have normal : con.project s = r.reindex E :=
    project_cutNormalType_sheetEquivPreimage v σ action
  have cost : (con.project s).totalLength (liftedHyperbolicCost v a) Q =
      s.totalLength (liftedHyperbolicCost v b) Q :=
    con.project_totalLength_of_finite_germs s (liftedHyperbolicCost v a) Q
  change s.totalLength (liftedHyperbolicCost v b) Q = r.totalLength (liftedHyperbolicCost v a) P
  calc
    _ = (con.project s).totalLength (liftedHyperbolicCost v a) Q := cost.symm
    _ = (r.reindex E).totalLength (liftedHyperbolicCost v a) Q :=
      (con.project s).totalLength_of_eq (liftedHyperbolicCost v a) normal Q
    _ = _ := positions.symm ▸ r.totalLength_reindex (liftedHyperbolicCost v a) E P

/-- A shortest cut transfers along an equivariant equivalence of the sheets,
even when the covers use different cyclic generators. -/
theorem ShortestCut.exists_equivSheetPullback (p : ShortestCut v a S) :
    ∃ q : ShortestCut v b U, q.positions = p.positions ∘ mapSheetCutEdge v σ action := by
  have undo (g : G) (x : Geometry.Schreier.Vertex a) :
      σ.symm (Voltage.rightAct g x) = Voltage.rightAct g (σ.symm x) := by
    apply σ.injective
    rw [σ.apply_symm_apply,action,σ.apply_symm_apply]
  refine ⟨⟨finiteCut_sheetEquivPreimage v σ action p.cut,p.positions ∘ mapSheetCutEdge v σ action,?_,?_⟩,rfl⟩
  · intro T cut
    rw [weight_sheetEquivPreimage v σ action,← weight_sheetEquivPreimage v σ.symm undo (S := T)]
    exact p.weight _ (finiteCut_sheetEquivPreimage v σ.symm undo cut)
  · intro T cut q equal
    rw [weight_sheetEquivPreimage v σ action (S := S),← weight_sheetEquivPreimage v σ.symm undo (S := T)] at equal
    rw [cutTotalLength_sheetEquivPreimage v σ action p.cut,
      ← cutTotalLength_sheetEquivPreimage v σ.symm undo cut q]
    exact p.shortest _ (finiteCut_sheetEquivPreimage v σ.symm undo cut)
      (q ∘ mapSheetCutEdge v σ.symm undo) equal

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.exists_equivSheetPullback
