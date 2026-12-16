import WellNestedWordProblem.AnnulusSplitting.PreservingWeight
import WellNestedWordProblem.AnnulusSplitting.PreservingGlobalMinimum
import WellNestedWordProblem.AnnulusSplitting.PreservingData
import WellNestedWordProblem.AnnulusSplitting.SurfaceReversing
import WellNestedWordProblem.AnnulusSplitting.MultibandBoundary

/-! The preserving and reversing cases give the surface-type
splitting. The multiband case then uses the independent boundary
hypothesis already present in the classification. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open WellNestedWordProblem.Geometry.CyclicStabilizers (CyclicSplitting)
open WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSurfaceType {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

set_option maxHeartbeats 3600000 in
/-- A globally least essential axis has no independent preserving
crossing. Each of the two new cuts would separately be at least as
heavy as the original axis, although their sum fits one period. -/
theorem disjoint_independent_translate_of_global_shortest_preserving_axis
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ b : G, IsOfFinOrder b → b = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ b : G, Function.Injective (fun j : ℤ => b ^ j) → ¬ ThreeRelativeEnds m b)
    (preserving : ∀ b : G, Function.Injective (fun j : ℤ => b ^ j) →
      (∃ k : ℕ, 0 < k ∧ Nontrivial (Schreier.graph m (b ^ k)).end) →
      Nontrivial (Schreier.graph m b).end)
    {a : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a)
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (least : ∀ b : G, Function.Injective (fun j : ℤ => b ^ j) → Nontrivial (Schreier.graph m b).end →
      ∀ (n : ℕ) (S : NormalType (LiftIncidence v (Schreier.Vertex b)) (Fin n)),
        EssentialForEdgePaths v b S → (crossingEdges (liftedGraph v a) A.shore).ncard ≤ n)
    {g : G} (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points)) :
    Disjoint A.trace (v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace) := by
  apply Set.disjoint_left.mpr
  intro x onA onG
  obtain ⟨s, N, proper, square, previous, endsG, endsK⟩ :=
    exists_good_preserving_crossing_with_separating_periods tf one base loops noThree preserving
      dim δ hyp A P positions apart ⟨x, onA, onG⟩
  obtain ⟨H, J, cutG, cutK, upper⟩ :=
    normalized_preserving_cut_weight_sum_le tf one base loops dim δ hyp positions N proper square previous
  let w := (crossingEdges (liftedGraph v a) A.shore).ncard
  have lower {b : G} (B : AxisPoles m b) (ends : Nontrivial (Schreier.graph m b).end)
      {W : Set (V × Schreier.Vertex b)} (cut : FiniteCut (liftedGraph v b) W) :
      w ≤ (crossingEdges (liftedGraph v b) W).ncard := by
    let _ := cut.finite_crossingEdges.fintype
    let number := (Fintype.equivFin (CutEdge v b W)).symm
    have essential := (cutNormalType_essentialForEdgePaths v b W cut
      (liftedGraph_preconnected v b m base loops)).reindex v b number
    change w ≤ Nat.card (CutEdge v b W)
    rw [Nat.card_eq_fintype_card]
    exact least b B.live ends _ _ essential
  have wPositive : 0 < w := (Set.ncard_pos A.finiteCut.finite_crossingEdges).mpr
    ⟨_, (projectRegularCutEdge v a A.edge).property⟩
  have lowerG := lower H endsG cutG
  have lowerK := lower J endsK cutK
  change _ + _ ≤ w at upper
  omega

set_option maxHeartbeats 3900000 in
/-- In the preserving case a shortest cyclic axis has disjoint or
equal deck translates, so its projected track gives a splitting. -/
theorem cyclicSplitting_of_surface_type_with_preserving_periods
    (m : Marking ev) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (one : OneEnded ev)
    (noThree : ∀ g : G, Function.Injective (fun j : ℤ => g ^ j) → ¬ ThreeRelativeEnds m g)
    (preserving : ∀ b : G, Function.Injective (fun j : ℤ => b ^ j) →
      (∃ k : ℕ, 0 < k ∧ Nontrivial (Schreier.graph m (b ^ k)).end) →
      Nontrivial (Schreier.graph m b).end)
    (a₀ : G) (live₀ : Function.Injective (fun j : ℤ => a₀ ^ j))
    (hasCut : ∃ S, FiniteCut (Schreier.graph m a₀) S) :
    CyclicSplitting G := by
  let _ := Schreier.graphLocallyFinite m a₀
  obtain ⟨_, cut₀⟩ := hasCut
  have ends₀ := nontrivial_end_of_finite_cut (Schreier.graph_preconnected m a₀) cut₀
  obtain ⟨rank, eval, words, valid, onto, simply, a, P, A, cut, _, positions, least⟩ :=
    exists_four_point_surface_type_global_shortest_axis m one δ hyp noThree live₀ ends₀
  let v := markedVoltage eval words valid
  let _ : SimplyConnectedSpace (RegularCover v) := simply
  have base := markedComplex_preconnected words
  have loops (t : T) := marked_loop_of_surjective eval words valid onto (ev t)
  apply cyclicSplitting_of_shortestCut_and_noncommensurable_translates v m
    (fun _ => markedComplex_face_card words) one base loops noThree P.live tf cut A.connected
    ((regularMidpointGraph v a A.shore).connectedComponentMk A.edge)
  intro h independent
  have trivial : ∀ i j : ℤ, a ^ i = (MulAut.conj h⁻¹ a) ^ j → a ^ i = 1 := by
    intro i j same
    apply independent i j
    have conjugate : MulAut.conj h (MulAut.conj h⁻¹ a) = a := by
      simp only [MulAut.conj_apply, inv_inv]
      group
    calc
      MulAut.conj h (a ^ i) = MulAut.conj h ((MulAut.conj h⁻¹ a) ^ j) :=
        congrArg (MulAut.conj h : G → G) same
      _ = a ^ j := by rw [map_zpow, conjugate]
  have apart := P.disjoint_of_trivial_common_period (P.translatedBy δ hyp h⁻¹) δ hyp trivial
  rw [P.translatedBy_points] at apart
  have disjoint := disjoint_independent_translate_of_global_shortest_preserving_axis tf one base loops
    (fun _ => markedComplex_face_card words) δ hyp noThree preserving A P positions
      (fun b live ends n pattern essential => (least b live ends n pattern essential).1) apart
  rw [inv_inv] at disjoint
  exact Or.inl (by simpa only [LocallyShortestAxis.trace, positions] using disjoint)

/-- The surface-type case of the algebraic annulus theorem. -/
theorem surfaceTypeAnnulus : SurfaceTypeAnnulusInput := by
  apply surfaceTypeAnnulusInput_of_preserving_periods
  intro H _ _ X eval m δ hyp tf one few keep a live cut
  exact cyclicSplitting_of_surface_type_with_preserving_periods m δ hyp tf one few keep a live cut

/-- The algebraic annulus theorem in the form needed by the
classification, using its existing no-global-cut-point hypothesis. -/
theorem algebraicAnnulus_of_no_global_cut_points (noCut : OneEndedBoundaryHasNoGlobalCutPoints) : AlgebraicAnnulus :=
  algebraic_annulus_of_surface_type_and_no_global_cut_points surfaceTypeAnnulus noCut

/-- The classification with the annulus splitting supplied by the
surface-type and multiband arguments. -/
theorem classification_of_prime_torsion_separation_hierarchy_and_boundary {G : Type} [Group G] [Group.FG G]
    {T : Type} {ev : T → G} (m : Marking ev) (separate : PrimeTorsionSeparation m)
    (accessibility : FiniteCyclicHierarchy.Existence) (surfaces : Relative.Existence)
    (noCut : OneEndedBoundaryHasNoGlobalCutPoints) :
    HasWellNestedWordProblem G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H :=
  classification_of_prime_torsion_separation_hierarchy_and_surface_type m separate accessibility surfaces
    noCut surfaceTypeAnnulus

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.disjoint_independent_translate_of_global_shortest_preserving_axis
#print axioms WellNestedWordProblem.Classification.cyclicSplitting_of_surface_type_with_preserving_periods
#print axioms WellNestedWordProblem.Classification.surfaceTypeAnnulus
#print axioms WellNestedWordProblem.Classification.algebraicAnnulus_of_no_global_cut_points
#print axioms WellNestedWordProblem.Classification.classification_of_prime_torsion_separation_hierarchy_and_boundary
