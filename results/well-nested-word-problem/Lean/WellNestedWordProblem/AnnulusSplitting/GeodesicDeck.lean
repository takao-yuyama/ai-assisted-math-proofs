import WellNestedWordProblem.AnnulusSplitting.GeodesicCompatibility
import WellNestedWordProblem.AnnulusSplitting.GeodesicSheetMap
import WellNestedWordProblem.AnnulusSplitting.SheetCutTransport

/-! Deck translation of the regular cover commutes with the geodesic
placement of a cut and its transverse edge parameters. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.CyclicStabilizers WellNestedWordProblem.AnnulusSplitting.Presentation

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology deckAction
local instance instDiscreteTopologyVertex_wNAnnulusGeodesicDeck {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

/-- Transport of the parameter on each crossed edge commutes with
pullback by an equivariant sheet permutation. -/
theorem cutGeodesicTrace_sheetPullback (σ : Equiv.Perm (Geometry.Schreier.Vertex a))
    (action : ∀ (g : G) (x : Geometry.Schreier.Vertex a), σ (Voltage.rightAct g x) = Voltage.rightAct g (σ x))
    (p : CutEdge v a S → EdgePosition) :
    v.mapTotalSheet (σ : Geometry.Schreier.Vertex a → Geometry.Schreier.Vertex a) ⁻¹' cutGeodesicTrace v a p =
      cutGeodesicTrace v a (p ∘ sheetCutEdgeEquiv v a σ action) := by
  let U := sheetVertexEquiv a σ ⁻¹' S
  let lift := v.mapTotalSheet (σ : Geometry.Schreier.Vertex a → Geometry.Schreier.Vertex a)
  let E := sheetCutEdgeEquiv v a σ action (S := S)
  let P := projectivePositions (fun e : CutEdge v a S => cutCoordinate v a e (p e))
  let Q := projectivePositions (fun e : CutEdge v a U => cutCoordinate v a e (p (E e)))
  have transported : Q = P ∘ E := by
    funext e
    exact congrArg (projectivePositions (fun t : EdgePosition => t))
      (cutCoordinate_sheetCutEdgeEquiv v a σ action e (p (E e)))
  have image : lift '' cutGeodesicTrace v a (p ∘ E) = cutGeodesicTrace v a p := by
    rw [cutGeodesicTrace_eq_projective_trace,cutGeodesicTrace_eq_projective_trace]
    change lift '' (cutNormalType v a U).trace Q = (cutNormalType v a S).trace P
    rw [NormalType.mapTotalSheet_image_trace (σ : Geometry.Schreier.Vertex a → Geometry.Schreier.Vertex a) action,
      sheetProject_cutNormalType_pullback v a σ action,transported]
    exact (cutNormalType v a S).trace_reindex P E
  have injective : Function.Injective lift := by
    rintro ⟨x,s⟩ ⟨y,t⟩ eq
    have base : x = y := congrArg (fun z : CosetCover v a => z.1) eq
    have sheet : s = t := σ.injective (congrArg (fun z : CosetCover v a => z.2) eq)
    subst y t
    rfl
  change lift ⁻¹' cutGeodesicTrace v a p = cutGeodesicTrace v a (p ∘ E)
  rw [← image,preimage_image_eq _ injective]

/-- The sheet permutation induced by left multiplication in the regular cover. -/
def identityDeckSheet (g : G) : Equiv.Perm (Geometry.Schreier.Vertex (1 : G)) where
  toFun := translateIdentity g
  invFun := translateIdentity g⁻¹
  left_inv x := Quotient.inductionOn x fun y => by
    change Geometry.Schreier.vertex 1 (g⁻¹ * (g * y)) = Geometry.Schreier.vertex 1 y
    rw [← mul_assoc,inv_mul_cancel,one_mul]
  right_inv x := Quotient.inductionOn x fun y => by
    change Geometry.Schreier.vertex 1 (g * (g⁻¹ * y)) = Geometry.Schreier.vertex 1 y
    rw [← mul_assoc,mul_inv_cancel,one_mul]

theorem identityDeckSheet_action (g k : G) (x : Geometry.Schreier.Vertex (1 : G)) :
    identityDeckSheet g (Voltage.rightAct k x) = Voltage.rightAct k (identityDeckSheet g x) :=
  translateIdentity_rightAct g k x

/-- The geometric translation in the identity-subgroup model agrees
with the deck action on the regular cover. -/
theorem regularToCoset_deck_mapTotalSheet (g : G) (z : RegularCover v) :
    regularToCoset v 1 (g • z) = v.mapTotalSheet (translateIdentity g) (regularToCoset v 1 z) := by
  rcases z with ⟨_,⟨s⟩⟩
  rfl

variable {T : Type} {ev : T → G} (m : Marking ev)

include m in
/-- A connected positioned regular track with a disjoint-or-coincident
deck orbit gives a cyclic splitting. -/
theorem cyclicSplitting_of_regular_geodesic_track_translates
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (baseConnected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ w : (baseGraph K).Walk b b, walkValue v w = ev t)
    (live : Function.Injective (fun z : ℤ => a^z)) (torsionFree : ∀ g : G, IsOfFinOrder g → g = 1)
    (cut : FiniteCut (liftedGraph v a) S)
    (joined : (regularMidpointGraph v a S).Preconnected) (C : (regularMidpointGraph v a S).ConnectedComponent)
    (p : RegularCutEdge v a S → EdgePosition)
    (orbit : ∀ g : G, let Z := cutGeodesicTrace v 1 p
      let moved := v.mapTotalSheet (translateIdentity g) ⁻¹' Z
      Disjoint Z moved ∨ Z = moved) : CyclicSplitting G := by
  apply cyclicSplitting_of_compatible_regularCut_placements v a m dim baseConnected loops live torsionFree cut joined C p
  intro g
  let U := regularCutSide v a S
  let σ := identityDeckSheet g
  let action := identityDeckSheet_action g
  let E := sheetCutEdgeEquiv v 1 σ action (S := U)
  let E' : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a S := E
  have preimage : v.mapTotalSheet (translateIdentity g) ⁻¹' cutGeodesicTrace v 1 p =
      cutGeodesicTrace v 1 (p ∘ E') := cutGeodesicTrace_sheetPullback v 1 σ action p
  have arcs : (cutNormalType v 1 U).arcGraph.Preconnected :=
    preconnected_arcGraph_of_cut_numbering (Equiv.refl _) (fun _ => rfl) joined
  let π := LiftedCell.sheetIncidenceCover (σ : Geometry.Schreier.Vertex (1 : G) → Geometry.Schreier.Vertex (1 : G)) action v
  let upper := cutNormalType v 1 (sheetVertexEquiv 1 σ ⁻¹' U)
  have upArcs : upper.arcGraph.Preconnected := by
    rw [← IncidenceCover.project_arcGraph π upper,show π.project upper = (cutNormalType v 1 U).reindex E from
      sheetProject_cutNormalType_pullback v 1 σ action]
    exact ((cutNormalType v 1 U).preconnected_reindex_iff E).mpr arcs
  obtain ⟨e,_⟩ := C.nonempty_supp
  have upConnected : IsPathConnected (cutGeodesicTrace v 1 (p ∘ E')) := by
    rw [cutGeodesicTrace_eq_projective_trace]
    exact NormalType.isPathConnected_trace _ _ ⟨E'.symm e⟩ upArcs
  refine ⟨p ∘ E',upConnected.isConnected.2,?_⟩
  rw [← preimage]
  exact orbit g

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutGeodesicTrace_sheetPullback
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cyclicSplitting_of_regular_geodesic_track_translates
