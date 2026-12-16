import WellNestedWordProblem.AnnulusSplitting.LocalMinimumDeck
import WellNestedWordProblem.AnnulusSplitting.CoverEquivCut
import WellNestedWordProblem.AnnulusSplitting.IdealDeck
import WNGeometrySchreierConjugate

/-! Moving a periodic trace by a deck transformation identifies it
with a locally shortest trace of the conjugate cyclic cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusConjugateAxis {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G)

omit [Fintype V] in
/-- The midpoint graph is connected after taking the inverse image of
the vertex cut by a deck transformation. -/
theorem midpointGraph_preconnected_deckPullback (g : G) {U : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (joined : (midpointGraph v 1 U).Preconnected) : (midpointGraph v 1 (translateVertex g ⁻¹' U)).Preconnected := by
  let E := sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g) (S := U)
  let f : midpointGraph v 1 U →g midpointGraph v 1 (translateVertex g ⁻¹' U) :=
    ⟨E.symm, fun adj => adj.elim
      (fun ⟨same, edge, face⟩ => Or.inl ⟨congrArg (translateVertex g⁻¹) same,
        translateVertex_adj _ edge, translate_liftedTriangle v _ face⟩)
      (fun ⟨same, edge, face⟩ => Or.inr ⟨congrArg (translateVertex g⁻¹) same,
        translateVertex_adj _ edge, translate_liftedTriangle v _ face⟩)⟩
  exact joined.map f E.symm.surjective

omit [Fintype V] in
/-- The regular lift of the conjugate cut is the inverse image of the
original regular cut by the deck transformation. -/
theorem exists_finiteCut_conjugate_deckPullback (a g : G) {S : Set (V × Geometry.Schreier.Vertex a)}
    (cut : FiniteCut (liftedGraph v a) S) :
    let b := (MulAut.conj g).symm a
    ∃ T : Set (V × Geometry.Schreier.Vertex b), FiniteCut (liftedGraph v b) T ∧
      regularCutSide v b T = translateVertex g ⁻¹' regularCutSide v a S := by
  let b := (MulAut.conj g).symm a
  have gen : MulAut.conj g b = a := (MulAut.conj g).apply_symm_apply a
  have compatible : (Subgroup.zpowers b).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers a := by
    rw [MonoidHom.map_zpowers]
    exact congrArg Subgroup.zpowers gen
  let σ := Geometry.Schreier.conjugateSheetEquiv g compatible
  have action (k : G) (x : Geometry.Schreier.Vertex b) :
      σ (Voltage.rightAct k x) = Voltage.rightAct k (σ x) :=
    Geometry.Schreier.conjugateSheetEquiv_rightTranslate g compatible k x
  refine ⟨Equiv.prodCongr (Equiv.refl V) σ ⁻¹' S, finiteCut_sheetEquivPreimage v σ action cut, ?_⟩
  ext x
  obtain ⟨i, s⟩ := x
  induction s using Quotient.inductionOn
  rfl

/-- Transport the placement when the target cyclic cut is already
specified by the pullback of its regular shore. -/
theorem exists_locallyShortest_regularCut_deckPullback_of_shore {T : Type} {ev : T → G} (m : Marking ev)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (a g : G) {S : Set (V × Geometry.Schreier.Vertex a)} (e : RegularCutEdge v a S)
    (p : RegularCutEdge v a S → EdgePosition) (joined : (regularMidpointGraph v a S).Preconnected)
    (minimal : LocallyShortestRegularCut v (regularCutSide v a S) p)
    {b : G} {W : Set (V × Geometry.Schreier.Vertex b)}
    (same : regularCutSide v b W = translateVertex g ⁻¹' regularCutSide v a S) :
    ∃ q : RegularCutEdge v b W → EdgePosition, Nonempty (RegularCutEdge v b W) ∧
      (regularMidpointGraph v b W).Preconnected ∧ LocallyShortestRegularCut v (regularCutSide v b W) q ∧
      cutGeodesicTrace v 1 q = v.mapTotalSheet (translateIdentity g) ⁻¹' cutGeodesicTrace v 1 p ∧
      ∀ i, boundaryAction m δ hyp g '' regionIdealBoundary v m (cutGeodesicSide v 1 q i) =
        regionIdealBoundary v m (cutGeodesicSide v 1 p i) := by
  change
      ∃ q : CutEdge v 1 (regularCutSide v b W) → EdgePosition,
        Nonempty (CutEdge v 1 (regularCutSide v b W)) ∧ (midpointGraph v 1 (regularCutSide v b W)).Preconnected ∧
        LocallyShortestRegularCut v (regularCutSide v b W) q ∧
        cutGeodesicTrace v 1 q = v.mapTotalSheet (translateIdentity g) ⁻¹' cutGeodesicTrace v 1 p ∧
        ∀ i, boundaryAction m δ hyp g '' regionIdealBoundary v m (cutGeodesicSide v 1 q i) =
          regionIdealBoundary v m (cutGeodesicSide v 1 p i)
  rw [same]
  let E := sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g) (S := regularCutSide v a S)
  refine ⟨p ∘ E, ⟨E.symm e⟩, midpointGraph_preconnected_deckPullback v g joined, minimal.deckPullback v g, ?_, ?_⟩
  · exact (cutGeodesicTrace_sheetPullback v 1 (identityDeckSheet g) (identityDeckSheet_action g) p).symm
  · intro i
    exact regionIdealBoundary_cutGeodesicSide_translate v m δ hyp dim g p (p ∘ E) i

/-- The pullback of an arbitrary locally shortest periodic placement
has a presentation in the conjugate cover with the pulled-back signed
ideal sides. -/
theorem exists_locallyShortest_regularCut_deckPullback {T : Type} {ev : T → G} (m : Marking ev)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (a g : G) {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S)
    (p : RegularCutEdge v a S → EdgePosition) (joined : (regularMidpointGraph v a S).Preconnected)
    (minimal : LocallyShortestRegularCut v (regularCutSide v a S) p) :
    let b := (MulAut.conj g).symm a
    ∃ W : Set (V × Geometry.Schreier.Vertex b), ∃ q : RegularCutEdge v b W → EdgePosition,
      FiniteCut (liftedGraph v b) W ∧ Nonempty (RegularCutEdge v b W) ∧
      (regularMidpointGraph v b W).Preconnected ∧ LocallyShortestRegularCut v (regularCutSide v b W) q ∧
      cutGeodesicTrace v 1 q = v.mapTotalSheet (translateIdentity g) ⁻¹' cutGeodesicTrace v 1 p ∧
      ∀ i, boundaryAction m δ hyp g '' regionIdealBoundary v m (cutGeodesicSide v 1 q i) =
        regionIdealBoundary v m (cutGeodesicSide v 1 p i) := by
  obtain ⟨W, cutW, same⟩ := exists_finiteCut_conjugate_deckPullback v a g cut
  obtain ⟨q, hasEdge, joinedW, minW, trace, sides⟩ :=
    exists_locallyShortest_regularCut_deckPullback_of_shore v m δ hyp dim a g e p joined minimal same
  exact ⟨W, q, cutW, hasEdge, joinedW, minW, trace, sides⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_locallyShortest_regularCut_deckPullback
