import WellNestedWordProblem.AnnulusSplitting.MinimizerCutLength
import WNNormalPatternMarkedDescent

/-! A sheet permutation commuting with right translations preserves
the edge weight and hyperbolic length of a positioned cut. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSheetCutTransport {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G)
variable (σ : Equiv.Perm (Geometry.Schreier.Vertex a))
variable (action : ∀ g : G, ∀ x, σ (Geometry.Schreier.rightTranslate a g x) = Geometry.Schreier.rightTranslate a g (σ x))
variable {S : Set (V × Geometry.Schreier.Vertex a)}

abbrev sheetVertexEquiv : Equiv.Perm (V × Geometry.Schreier.Vertex a) :=
  (Equiv.refl V).prodCongr σ

include action

theorem sheetVertexEquiv_adj_iff {x y : V × Geometry.Schreier.Vertex a} :
    (liftedGraph v a).Adj (sheetVertexEquiv a σ x) (sheetVertexEquiv a σ y) ↔
      (liftedGraph v a).Adj x y := by
  change ((baseGraph K).Adj x.1 y.1 ∧ Geometry.Schreier.rightTranslate a (v.value x.1 y.1) (σ x.2) = σ y.2) ↔
    ((baseGraph K).Adj x.1 y.1 ∧ Geometry.Schreier.rightTranslate a (v.value x.1 y.1) x.2 = y.2)
  rw [← action,σ.injective.eq_iff]

theorem finiteCut_sheetPullback (cut : FiniteCut (liftedGraph v a) S) :
    FiniteCut (liftedGraph v a) (sheetVertexEquiv a σ ⁻¹' S) :=
  cut.pullback_of_finite_fibers (sheetVertexEquiv a σ) (sheetVertexEquiv a σ).surjective
    (fun _ finite => finite.preimage (sheetVertexEquiv a σ).injective.injOn)
    (fun e => Or.inr ((sheetVertexEquiv_adj_iff v a σ action).mpr e))

def sheetCutEdgeEquiv : CutEdge v a (sheetVertexEquiv a σ ⁻¹' S) ≃ CutEdge v a S where
  toFun e := ⟨(sheetVertexEquiv a σ e.val.1,sheetVertexEquiv a σ e.val.2),
    (sheetVertexEquiv_adj_iff v a σ action).mpr e.property.1,e.property.2⟩
  invFun e := by
    let E := sheetVertexEquiv (V := V) a σ
    let x := E.symm e.val.1
    let y := E.symm e.val.2
    have xeq : E x = e.val.1 := E.apply_symm_apply e.val.1
    have yeq : E y = e.val.2 := E.apply_symm_apply e.val.2
    have edge : (liftedGraph v a).Adj (E x) (E y) := by rw [xeq,yeq]; exact e.property.1
    have hx : E x ∈ S := xeq.symm ▸ e.property.2.1
    have hy : E y ∉ S := yeq.symm ▸ e.property.2.2
    exact ⟨(x,y),(sheetVertexEquiv_adj_iff v a σ action).mp edge,hx,hy⟩
  left_inv e := Subtype.ext (Prod.ext ((sheetVertexEquiv a σ).symm_apply_apply e.val.1)
    ((sheetVertexEquiv a σ).symm_apply_apply e.val.2))
  right_inv e := Subtype.ext (Prod.ext ((sheetVertexEquiv a σ).apply_symm_apply e.val.1)
    ((sheetVertexEquiv a σ).apply_symm_apply e.val.2))

theorem sheetCutEdgeEquiv_map_cell (e : CutEdge v a (sheetVertexEquiv a σ ⁻¹' S)) :
    (cutEdgeCell v a _ e).mapSheet (σ : Geometry.Schreier.Vertex a → Geometry.Schreier.Vertex a) action =
      cutEdgeCell v a S (sheetCutEdgeEquiv v a σ action e) := by
  let U := sheetVertexEquiv a σ ⁻¹' S
  let E := sheetCutEdgeEquiv v a σ action (S := S)
  have base : (cutEdgeCell v a U e).base = (cutEdgeCell v a S (E e)).base := by
    apply Subtype.ext
    rw [cutEdgeCell_vertices,cutEdgeCell_vertices]
    rfl
  have before := (cutEdgeEnds v a U e).1
  have left : ((cutEdgeCell v a U e).mapSheet (σ : Geometry.Schreier.Vertex a → Geometry.Schreier.Vertex a) action).HasVertex
      (sheetVertexEquiv a σ e.val.1) :=
    ⟨before.member,congrArg (σ : Geometry.Schreier.Vertex a → Geometry.Schreier.Vertex a) before.sheet⟩
  have right := (cutEdgeEnds v a S (E e)).1
  exact LiftedCell.eq_of_base_and_sheet base left.member right.member (left.sheet.trans right.sheet.symm)

theorem cutCoordinate_sheetCutEdgeEquiv (e : CutEdge v a (sheetVertexEquiv a σ ⁻¹' S)) (t : EdgePosition) :
    cutCoordinate v a e t = cutCoordinate v a (sheetCutEdgeEquiv v a σ action e) t := by
  have projected := congrArg (fun cell : CoverCell v a 2 => cell.base) (sheetCutEdgeEquiv_map_cell v a σ action e)
  have base : (cutEdgeCell v a _ e).base = (cutEdgeCell v a S (sheetCutEdgeEquiv v a σ action e)).base := projected
  unfold cutCoordinate
  rw [base]
  rfl

/-- Projection along a sheet automorphism renumbers the cut pattern
by the corresponding bijection of cut edges. -/
theorem sheetProject_cutNormalType_pullback :
    (LiftedCell.sheetIncidenceCover (σ : Geometry.Schreier.Vertex a → Geometry.Schreier.Vertex a) action v).project
        (cutNormalType v a (sheetVertexEquiv a σ ⁻¹' S)) =
      (cutNormalType v a S).reindex (sheetCutEdgeEquiv v a σ action) :=
  eq_reindex_cutNormalType_of_edge_eq v a _ _ (sheetCutEdgeEquiv_map_cell v a σ action)

theorem weight_sheetPullback :
    (crossingEdges (liftedGraph v a) (sheetVertexEquiv a σ ⁻¹' S)).ncard =
      (crossingEdges (liftedGraph v a) S).ncard :=
  Nat.card_congr (sheetCutEdgeEquiv v a σ action)

variable [Fintype V]

theorem cutTotalLength_sheetPullback (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) :
    cutTotalLength v a (finiteCut_sheetPullback v a σ action cut) (p ∘ sheetCutEdgeEquiv v a σ action) =
      cutTotalLength v a cut p := by
  let U := sheetVertexEquiv a σ ⁻¹' S
  let cutU := finiteCut_sheetPullback v a σ action cut
  let E := sheetCutEdgeEquiv v a σ action (S := S)
  let up := cutNormalType v a U
  let down := cutNormalType v a S
  let π := LiftedCell.sheetIncidenceCover (σ : Geometry.Schreier.Vertex a → Geometry.Schreier.Vertex a) action v
  let upPos (e : CutEdge v a U) := cutCoordinate v a e (p (E e))
  let downPos (e : CutEdge v a S) := cutCoordinate v a e (p e)
  have positions : upPos = downPos ∘ E := funext fun e => cutCoordinate_sheetCutEdgeEquiv v a σ action e (p (E e))
  let _ : Finite (CutEdge v a U) := cutU.finite_crossingEdges.to_subtype
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) up.edge) :=
    (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).finite_germs up
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) down.edge) :=
    (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).finite_germs down
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (π.project up).edge) :=
    Finite.of_injective (π.germEquiv up).symm (π.germEquiv up).symm.injective
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (down.reindex E).edge) :=
    Finite.of_injective (down.reindexGermEquiv E) (down.reindexGermEquiv E).injective
  have types : π.project up = down.reindex E :=
    sheetProject_cutNormalType_pullback v a σ action
  have cost : (π.project up).totalLength (liftedHyperbolicCost v a) upPos =
      up.totalLength (liftedHyperbolicCost v a) upPos :=
    π.project_totalLength_of_finite_germs up (liftedHyperbolicCost v a) upPos
  change up.totalLength (liftedHyperbolicCost v a) upPos = down.totalLength (liftedHyperbolicCost v a) downPos
  calc
    _ = (π.project up).totalLength (liftedHyperbolicCost v a) upPos := cost.symm
    _ = (down.reindex E).totalLength (liftedHyperbolicCost v a) upPos :=
      (π.project up).totalLength_of_eq (liftedHyperbolicCost v a) types upPos
    _ = _ := positions.symm ▸ down.totalLength_reindex (liftedHyperbolicCost v a) E downPos

/-- A sheet automorphism preserves the minimum cut complexity, with
endpoints transported along the projected crossing edges. -/
theorem ShortestCut.exists_sheetPullback (m : ShortestCut v a S) :
    ∃ pulled : ShortestCut v a (sheetVertexEquiv a σ ⁻¹' S),
      pulled.positions = m.positions ∘ sheetCutEdgeEquiv v a σ action := by
  have invAction (g : G) (x : Geometry.Schreier.Vertex a) :
      σ.symm (Geometry.Schreier.rightTranslate a g x) = Geometry.Schreier.rightTranslate a g (σ.symm x) := by
    apply σ.injective
    rw [σ.apply_symm_apply,action,σ.apply_symm_apply]
  let cut := finiteCut_sheetPullback v a σ action m.cut
  refine ⟨⟨cut,m.positions ∘ sheetCutEdgeEquiv v a σ action,?_,?_⟩,rfl⟩
  · intro T test
    rw [weight_sheetPullback v a σ action,
      ← weight_sheetPullback v a σ.symm invAction (S := T)]
    exact m.weight _ (finiteCut_sheetPullback v a σ.symm invAction test)
  · intro T test q equalWeight
    rw [weight_sheetPullback v a σ action (S := S),
      ← weight_sheetPullback v a σ.symm invAction (S := T)] at equalWeight
    rw [cutTotalLength_sheetPullback v a σ action m.cut,
      ← cutTotalLength_sheetPullback v a σ.symm invAction test q]
    exact m.shortest _ (finiteCut_sheetPullback v a σ.symm invAction test)
      (q ∘ sheetCutEdgeEquiv v a σ.symm invAction) equalWeight

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.exists_sheetPullback
