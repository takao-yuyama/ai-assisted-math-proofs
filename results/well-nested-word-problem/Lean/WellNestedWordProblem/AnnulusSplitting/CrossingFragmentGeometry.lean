import WellNestedWordProblem.AnnulusSplitting.CrossingStripWeight
import WellNestedWordProblem.AnnulusSplitting.GeometricSideOrbit

/-! The first axis of a good crossing separates the two ends of the
geometric period strip and provides its intermediate shore. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCrossingFragmentGeometry {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

set_option maxHeartbeats 900000 in
/-- A third axis separating two nested axes gives an intermediate shore.
Both inclusions keep the closed inner shore inside the open outer shore. -/
theorem LocallyShortestAxis.closure_side_chain_of_separating_axis {a b c : G}
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (C : LocallyShortestAxis v c)
    (ambient : (liftedGraph v (1 : G)).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (i s : Bool) (nested : closure (C.side i) ⊆ B.side i)
    (below : B.trace ⊆ A.side (!s)) (above : C.trace ⊆ A.side s) :
    closure (C.side i) ⊆ A.side s ∧ closure (A.side s) ⊆ B.side i := by
  have closed {e : G} (E : LocallyShortestAxis v e) (j : Bool) :
      closure (E.side j) = (E.side (!j))ᶜ :=
    closure_cutGeodesicSide_eq_compl_opposite E.positions dim j
  have complete {e : G} (E : LocallyShortestAxis v e) (j : Bool) :
      (E.side j)ᶜ = E.trace ∪ E.side (!j) :=
    compl_cutGeodesicSide_eq_trace_union E.positions dim j
  have shell {e : G} (E : LocallyShortestAxis v e) (j : Bool) :
      closure (E.side j) = E.trace ∪ E.side j := by
    rw [closed E j, complete E (!j), Bool.not_not]
  have sideApart {e : G} (E : LocallyShortestAxis v e) (j : Bool) :
      Disjoint (E.side j) (E.side (!j)) := by
    cases j
    · exact (disjoint_cutGeodesicSides v 1 E.positions).symm
    · exact disjoint_cutGeodesicSides v 1 E.positions
  have traceHasPoint {e : G} (E : LocallyShortestAxis v e) : E.trace.Nonempty := by
    exact (isPathConnected_cutGeodesicTrace v 1 E.positions ⟨E.edge⟩ E.connected).isConnected.1
  have inSide {d e : G} (D : LocallyShortestAxis v d) (E : LocallyShortestAxis v e)
      (l j : Bool) (separated : Disjoint (D.side l) E.trace)
      (witness : (D.side l ∩ E.side j).Nonempty) : D.side l ⊆ E.side j := by
    obtain ⟨k, included⟩ := exists_cutGeodesicSide_of_preconnected v 1 E.positions dim
      (D.pathConnected_side ambient l).isConnected.2 (Set.disjoint_left.mp separated)
    have same : k = j := by
      by_contra different
      have flip : k = !j := by cases k <;> cases j <;> simp_all
      obtain ⟨z, zD, zE⟩ := witness
      exact Set.disjoint_left.mp (sideApart E j) zE (flip ▸ included zD)
    exact same ▸ included
  obtain ⟨y, hy⟩ := traceHasPoint C
  have yUpper : y ∈ B.side i := nested ((shell C i).symm ▸ Or.inl hy)
  have aUpper : A.side s ⊆ B.side i :=
    inSide A B s i ((sideApart A s).mono_right below) ⟨y, above hy, yUpper⟩
  have outer : closure (A.side s) ⊆ B.side i := by
    intro z hz
    have h := closure_mono aUpper hz
    rw [shell B i] at h
    rcases h with onB | h
    · rw [closed A s] at hz
      exact (hz (below onB)).elim
    · exact h
  obtain ⟨x, hx⟩ := traceHasPoint B
  have xLower : x ∈ C.side (!i) := by
    have notIn : x ∉ closure (C.side i) := fun h =>
      cutGeodesicSide_subset_compl v 1 B.positions i (nested h) hx
    rw [closed C i] at notIn
    exact not_not.mp notIn
  have aLower : A.side (!s) ⊆ C.side (!i) := by
    apply inSide A C (!s) (!i)
    · exact (sideApart A s).symm.mono_right above
    · exact ⟨x, below hx, xLower⟩
  have inner := closure_mono aLower
  rw [closed A (!s), closed C (!i), Bool.not_not, Bool.not_not] at inner
  have cUpper : C.side i ⊆ A.side s := compl_subset_compl.mp inner
  refine ⟨?_, outer⟩
  rw [shell C i]
  exact union_subset above cUpper

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.closure_side_chain_of_separating_axis

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCrossingFragmentGeometry {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

set_option maxHeartbeats 1400000 in
/-- The first axis cuts the period strip of the middle axis between the
predecessor and square. The strip has the last-index property, and the
middle trace meets its initial boundary in a compact set. -/
theorem good_crossing_closure_side_chain_and_period [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (ambient : (liftedGraph v (1 : G)).Preconnected)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let b := MulAut.conj N.deck a
    let h := N.deck * a⁻¹
    let d := MulAut.conj (h * N.deck) a
    ∃ (F : LocallyShortestAxis v d) (C : LocallyShortestAxis v (MulAut.conj b d)) (i : Bool),
      F.trace = N.previousTrace ∧ C.trace = N.squareTrace ∧ C.side i = F.geometricSideOrbit b i 1 ∧
      closure (C.side i) ⊆ A.side s ∧ closure (A.side s) ⊆ F.side i ∧
      (∀ z : CosetCover v (1 : G), ∃ last : ℤ,
        ∀ n : ℤ, z ∈ F.geometricSideOrbit b i n ↔ n ≤ last) ∧
      IsCompact (N.middle.trace ∩ F.trace) := by
  let b := MulAut.conj N.deck a
  obtain ⟨F, C, i, prev, square, vertices, nested, _, threshold, compact⟩ :=
    good_crossing_axes_of_period_strip tf ambient oneEnd dim δ hyp positions N squareDisjoint previousDisjoint
  obtain ⟨hi, lo, _, _, _⟩ :=
    good_crossing_squares_in_opposite_geodesic_sides tf ambient dim δ hyp positions N squareDisjoint previousDisjoint
  have closes := A.closure_side_chain_of_separating_axis F C ambient dim i s nested (prev.symm ▸ lo) (square.symm ▸ hi)
  have move : C.trace = v.mapTotalSheet (translateIdentity b⁻¹) ⁻¹' F.trace := by
    rw [prev, square]
    change v.mapTotalSheet (translateIdentity (N.deck ^ 2)⁻¹) ⁻¹' A.trace =
      v.mapTotalSheet (translateIdentity b⁻¹) ⁻¹'
        (v.mapTotalSheet (translateIdentity (b⁻¹ * N.deck ^ 2)⁻¹) ⁻¹' A.trace)
    rw [← Set.preimage_comp, ← mapTotalSheet_deck_mul]
    rw [show (b⁻¹ * N.deck ^ 2)⁻¹ * b⁻¹ = (N.deck ^ 2)⁻¹ by group]
  have shore : regularCutSide v _ C.shore = translateVertex b⁻¹ ⁻¹' regularCutSide v _ F.shore := by
    change cutVertexSide _ (regularCutSide v _ C.shore) i =
      translateVertex (b ^ (1 : ℤ))⁻¹ ⁻¹' cutVertexSide _ (regularCutSide v _ F.shore) i at vertices
    rw [zpow_one] at vertices
    cases i
    · exact compl_injective vertices
    · exact vertices
  refine ⟨F, C, i, prev, square, ?_, closes.1, closes.2, threshold, compact⟩
  change C.side i = v.mapTotalSheet (translateIdentity (b ^ (1 : ℤ))⁻¹) ⁻¹' F.side i
  rw [zpow_one]
  exact F.side_eq_deck_preimage C b⁻¹ ambient dim move shore i

/-- The first axis cuts the period strip of the middle axis between the
predecessor and square. Both adjacent shores have strict closure inclusions. -/
theorem good_crossing_closure_side_chain [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (ambient : (liftedGraph v (1 : G)).Preconnected)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let b := MulAut.conj N.deck a
    let h := N.deck * a⁻¹
    let d := MulAut.conj (h * N.deck) a
    ∃ (F : LocallyShortestAxis v d) (C : LocallyShortestAxis v (MulAut.conj b d)) (i : Bool),
      F.trace = N.previousTrace ∧ C.trace = N.squareTrace ∧ C.side i = F.geometricSideOrbit b i 1 ∧
      closure (C.side i) ⊆ A.side s ∧ closure (A.side s) ⊆ F.side i := by
  obtain ⟨F, C, i, prev, square, side, inner, outer, _, _⟩ :=
    good_crossing_closure_side_chain_and_period tf ambient oneEnd dim δ hyp positions N squareDisjoint previousDisjoint
  exact ⟨F, C, i, prev, square, side, inner, outer⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.good_crossing_closure_side_chain

#print axioms WellNestedWordProblem.Classification.good_crossing_closure_side_chain_and_period
