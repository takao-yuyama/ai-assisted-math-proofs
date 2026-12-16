import WellNestedWordProblem.AnnulusSplitting.GeometricStripWeight

/-! The two clipped fragments account for the weight of one period
when the counted points miss the splitting and initial boundaries. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGeometricFragmentWeight {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

local notation "Cover" => CosetCover v (1 : G)

set_option maxHeartbeats 900000 in
/-- The sum of the two closed-fragment counts is the period weight,
plus one contribution from the initial boundary and one from the
boundary shared by the two fragments. -/
theorem cutWeight_add_geometricDeckOrbit_fragments_and_contacts {b : G}
    (O : Set Cover) {S : Set (V × Geometry.Schreier.Vertex b)}
    (cut : FiniteCut (liftedGraph v b) S)
    (p : RegularCutEdge v b S → EdgePosition) (M : Set Cover)
    (stable : ∀ k : ℤ, v.mapTotalSheet (translateIdentity (b ^ k)) ⁻¹' cutGeodesicTrace v 1 p =
      cutGeodesicTrace v 1 p)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ geometricDeckOrbit b O n ↔ n ≤ last)
    (inside : geometricDeckOrbit b O 1 ⊆ M)
    (outside : M ⊆ geometricDeckOrbit b O 0)
    (finiteInitial : {e : RegularCutEdge v b S |
      cutEdgePoint p e ∈ closure (geometricDeckOrbit b O 0) \ geometricDeckOrbit b O 0}.Finite) :
    {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure (geometricDeckOrbit b O 0) \ M}.ncard +
      {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure M \ geometricDeckOrbit b O 1}.ncard =
      (crossingEdges (liftedGraph v b) S).ncard +
      {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure (geometricDeckOrbit b O 0) \
        geometricDeckOrbit b O 0}.ncard +
      {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure M \ M}.ncard := by
  let outer := geometricDeckOrbit b O 0
  let inner := geometricDeckOrbit b O 1
  let E := RegularCutEdge v b S
  let left : Set E := {e | cutEdgePoint p e ∈ closure outer \ M}
  let right : Set E := {e | cutEdgePoint p e ∈ closure M \ inner}
  let strip : Set E := {e | cutEdgePoint p e ∈ outer \ inner}
  let start : Set E := {e | cutEdgePoint p e ∈ closure outer \ outer}
  let middle : Set E := {e | cutEdgePoint p e ∈ closure M \ M}
  have join : left ∪ right = strip ∪ start := by
    ext e
    change ((cutEdgePoint p e ∈ closure outer ∧ cutEdgePoint p e ∉ M) ∨
      (cutEdgePoint p e ∈ closure M ∧ cutEdgePoint p e ∉ inner)) ↔
      ((cutEdgePoint p e ∈ outer ∧ cutEdgePoint p e ∉ inner) ∨
        (cutEdgePoint p e ∈ closure outer ∧ cutEdgePoint p e ∉ outer))
    have upstream : cutEdgePoint p e ∈ inner → cutEdgePoint p e ∈ M := fun h => inside h
    have downstream : cutEdgePoint p e ∈ M → cutEdgePoint p e ∈ outer := fun h => outside h
    have closedUp : cutEdgePoint p e ∈ M → cutEdgePoint p e ∈ closure M := fun h => subset_closure h
    have closedOuter : cutEdgePoint p e ∈ outer → cutEdgePoint p e ∈ closure outer := fun h => subset_closure h
    have closedDown : cutEdgePoint p e ∈ closure M → cutEdgePoint p e ∈ closure outer :=
      fun h => closure_mono outside h
    tauto
  have meet : left ∩ right = middle := by
    ext e
    change ((cutEdgePoint p e ∈ closure outer ∧ cutEdgePoint p e ∉ M) ∧
      (cutEdgePoint p e ∈ closure M ∧ cutEdgePoint p e ∉ inner)) ↔
      (cutEdgePoint p e ∈ closure M ∧ cutEdgePoint p e ∉ M)
    have upstream : cutEdgePoint p e ∈ inner → cutEdgePoint p e ∈ M := fun h => inside h
    have closedDown : cutEdgePoint p e ∈ closure M → cutEdgePoint p e ∈ closure outer :=
      fun h => closure_mono outside h
    tauto
  have separate : Disjoint strip start := Set.disjoint_left.mpr fun _ left right => right.2 left.1
  have bij := project_cutEdges_in_geometricDeckOrbit_strip_bijective O p stable threshold
  let _ : Finite (CutEdge v b S) := cut.finite_crossingEdges.to_subtype
  let _ : Finite strip := Finite.of_injective _ bij.injective
  have finiteStrip : strip.Finite := Set.toFinite _
  have finiteWhole : (left ∪ right).Finite := join.symm ▸ finiteStrip.union finiteInitial
  have finiteLeft : left.Finite := finiteWhole.subset subset_union_left
  have finiteRight : right.Finite := finiteWhole.subset subset_union_right
  have period : strip.ncard = (crossingEdges (liftedGraph v b) S).ncard :=
    Nat.card_congr (Equiv.ofBijective _ bij)
  change left.ncard + right.ncard = (crossingEdges (liftedGraph v b) S).ncard + start.ncard + middle.ncard
  rw [← Set.ncard_union_add_ncard_inter left right finiteLeft finiteRight, join, meet,
    Set.ncard_union_eq separate finiteStrip finiteInitial, period]

/-- The period count of a positioned axis includes the marked boundary contacts. -/
theorem LocallyShortestAxis.cutWeight_add_fragments_and_contacts {a b : G}
    (A : LocallyShortestAxis v a) {S : Set (V × Geometry.Schreier.Vertex b)}
    (cut : FiniteCut (liftedGraph v b) S)
    (p : RegularCutEdge v b S → EdgePosition) (i : Bool) (M : Set Cover)
    (stable : ∀ k : ℤ, v.mapTotalSheet (translateIdentity (b ^ k)) ⁻¹' cutGeodesicTrace v 1 p =
      cutGeodesicTrace v 1 p)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ A.geometricSideOrbit b i n ↔ n ≤ last)
    (inside : A.geometricSideOrbit b i 1 ⊆ M)
    (outside : M ⊆ A.geometricSideOrbit b i 0)
    (finiteInitial : {e : RegularCutEdge v b S |
      cutEdgePoint p e ∈ closure (A.geometricSideOrbit b i 0) \ A.geometricSideOrbit b i 0}.Finite) :
    {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure (A.geometricSideOrbit b i 0) \ M}.ncard +
      {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure M \ A.geometricSideOrbit b i 1}.ncard =
      (crossingEdges (liftedGraph v b) S).ncard +
      {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure (A.geometricSideOrbit b i 0) \
        A.geometricSideOrbit b i 0}.ncard +
      {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure M \ M}.ncard :=
  cutWeight_add_geometricDeckOrbit_fragments_and_contacts (A.side i) cut p M stable threshold
    inside outside finiteInitial

/-- If the counted points miss the initial and intermediate boundaries,
the two fragment counts sum to the period weight. -/
theorem cutWeight_add_geometricDeckOrbit_fragments {b : G}
    (O : Set Cover) {S : Set (V × Geometry.Schreier.Vertex b)}
    (cut : FiniteCut (liftedGraph v b) S)
    (p : RegularCutEdge v b S → EdgePosition) (M : Set Cover)
    (stable : ∀ k : ℤ, v.mapTotalSheet (translateIdentity (b ^ k)) ⁻¹' cutGeodesicTrace v 1 p =
      cutGeodesicTrace v 1 p)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ geometricDeckOrbit b O n ↔ n ≤ last)
    (inside : geometricDeckOrbit b O 1 ⊆ M)
    (outside : M ⊆ geometricDeckOrbit b O 0)
    (missInitial : ∀ e, cutEdgePoint p e ∉ closure (geometricDeckOrbit b O 0) \ geometricDeckOrbit b O 0)
    (missMiddle : ∀ e, cutEdgePoint p e ∉ closure M \ M) :
    {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure (geometricDeckOrbit b O 0) \ M}.ncard +
      {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure M \ geometricDeckOrbit b O 1}.ncard =
      (crossingEdges (liftedGraph v b) S).ncard := by
  have startEmpty : {e : RegularCutEdge v b S |
      cutEdgePoint p e ∈ closure (geometricDeckOrbit b O 0) \ geometricDeckOrbit b O 0} = ∅ :=
    eq_empty_iff_forall_notMem.mpr missInitial
  have middleEmpty : {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure M \ M} = ∅ :=
    eq_empty_iff_forall_notMem.mpr missMiddle
  have finite := startEmpty.symm ▸ (finite_empty : (∅ : Set (RegularCutEdge v b S)).Finite)
  simpa only [startEmpty, middleEmpty, ncard_empty, add_zero] using
    cutWeight_add_geometricDeckOrbit_fragments_and_contacts O cut p M stable threshold inside outside finite

/-- If the two boundaries have no marked contacts, the positioned axis gives the exact period weight. -/
theorem LocallyShortestAxis.cutWeight_add_fragments_of_geometric_period_strip {a b : G}
    (A : LocallyShortestAxis v a) {S : Set (V × Geometry.Schreier.Vertex b)}
    (cut : FiniteCut (liftedGraph v b) S)
    (p : RegularCutEdge v b S → EdgePosition) (i : Bool) (M : Set Cover)
    (stable : ∀ k : ℤ, v.mapTotalSheet (translateIdentity (b ^ k)) ⁻¹' cutGeodesicTrace v 1 p =
      cutGeodesicTrace v 1 p)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ A.geometricSideOrbit b i n ↔ n ≤ last)
    (inside : A.geometricSideOrbit b i 1 ⊆ M)
    (outside : M ⊆ A.geometricSideOrbit b i 0)
    (missInitial : ∀ e, cutEdgePoint p e ∉ closure (A.geometricSideOrbit b i 0) \ A.geometricSideOrbit b i 0)
    (missMiddle : ∀ e, cutEdgePoint p e ∉ closure M \ M) :
    {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure (A.geometricSideOrbit b i 0) \ M}.ncard +
      {e : RegularCutEdge v b S | cutEdgePoint p e ∈ closure M \ A.geometricSideOrbit b i 1}.ncard =
      (crossingEdges (liftedGraph v b) S).ncard :=
  cutWeight_add_geometricDeckOrbit_fragments (A.side i) cut p M stable threshold
    inside outside missInitial missMiddle

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.cutWeight_add_fragments_of_geometric_period_strip
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.cutWeight_add_fragments_and_contacts
