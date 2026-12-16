import WellNestedWordProblem.AnnulusSplitting.CornerSubdivision

/-! The signed ideal sides of a locally shortest periodic track,
including their order when two tracks are disjoint. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusAxisSides {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

/-- The cut data of a connected, locally shortest periodic axis. -/
structure LocallyShortestAxis (v : Voltage K G) (a : G) where
  shore : Set (V × Geometry.Schreier.Vertex a)
  finiteCut : FiniteCut (liftedGraph v a) shore
  edge : RegularCutEdge v a shore
  positions : RegularCutEdge v a shore → EdgePosition
  connected : (regularMidpointGraph v a shore).Preconnected
  minimum : LocallyShortestRegularCut v (regularCutSide v a shore) positions

namespace LocallyShortestAxis

variable {a : G} (A : LocallyShortestAxis v a)

abbrev trace := cutGeodesicTrace v 1 A.positions
abbrev side (i : Bool) := cutGeodesicSide v 1 A.positions i
abbrev idealSide (m : Marking ev) (i : Bool) := regionIdealBoundary v m (A.side i)

theorem pathConnected_side (ambient : (D).Preconnected) (i : Bool) : IsPathConnected (A.side i) := by
  let C := (regularMidpointGraph v a A.shore).connectedComponentMk A.edge
  have shores := preconnected_sides_of_component_crossingEdges ambient C
    (crossingEdges_eq_of_preconnected A.connected C)
  cases i
  · exact isPathConnected_cutGeodesicSide v 1 A.positions false ⟨A.edge.val.2, A.edge.property.2.2⟩ shores.2
  · exact isPathConnected_cutGeodesicSide v 1 A.positions true ⟨A.edge.val.1, A.edge.property.2.1⟩ shores.1

end LocallyShortestAxis

/-- The two signed boundary directions of an infinite cyclic group. -/
structure AxisPoles (m : Marking ev) (a : G) where
  positive : Boundary (Geometry.wordDistance m) (1 : G)
  negative : Boundary (Geometry.wordDistance m) (1 : G)
  live : Function.Injective (fun n : ℤ => a ^ n)
  along : Shadows m (repr positive) (fun n => a ^ n)
  against : Shadows m (repr negative) (fun n => a⁻¹ ^ n)

namespace AxisPoles

variable {a b : G} (P : AxisPoles m a)

abbrev points : Set BoundaryAtOne := {P.positive, P.negative}

theorem along_metric : Shadows m (repr P.positive) (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => a ^ n) := by
  rw [metricGroup_npowers]
  exact P.along

theorem against_metric : Shadows m (repr P.negative) (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => a⁻¹ ^ n) := by
  rw [metricGroup_npowers]
  exact P.against

theorem limit_eq (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) :
    limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) = P.points :=
  limitSet_zpowers_eq_of_signed_shadows m δ hyp a (metricGroup_injective_zpowers P.live) P.along_metric P.against_metric

include P in
theorem exists_quasiconvex (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) :
    ∃ Q, IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) Q :=
  cyclic_quasiconvex m δ hyp (metricGroup_injective_zpowers P.live) P.along_metric P.against_metric

theorem disjoint_of_trivial_common_period (R : AxisPoles m b) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) : Disjoint P.points R.points := by
  have agree : Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have transferred : (letI := Geometry.Electric.Combing.toGroup G; ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) :=
    (congrArg (fun inst : Group G => letI := inst; ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) agree).mpr trivial
  rw [← P.limit_eq δ hyp, ← R.limit_eq δ hyp]
  exact disjoint_cyclic_limitSets_of_trivial_inter m a b transferred

end AxisPoles

namespace LocallyShortestAxis

variable {a b : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a)

theorem idealSide_properties (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (i : Bool) :
    IsClosed (A.idealSide m i) ∧ A.idealSide m i ∪ A.idealSide m (!i) = univ ∧
      A.idealSide m i ∩ A.idealSide m (!i) = P.points := by
  obtain ⟨Q, convex⟩ := P.exists_quasiconvex δ hyp
  obtain ⟨left, right, cover, common⟩ :=
    regular_side_ideal_boundaries v m a A.positions ambient dim δ Q hyp convex A.finiteCut A.edge
  rw [P.limit_eq δ hyp] at common
  cases i
  · exact ⟨left, cover, common⟩
  · exact ⟨right, (union_comm _ _).trans cover, (inter_comm _ _).trans common⟩

theorem sign_unique_off_poles (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    {i j : Bool} {x : BoundaryAtOne} (outside : x ∉ P.points) (hi : x ∈ A.idealSide m i) (hj : x ∈ A.idealSide m j) :
    i = j := by
  by_contra differ
  have other : j = !i := by cases i <;> cases j <;> simp_all
  have eq := (A.idealSide_properties P ambient dim δ hyp i).2.2
  exact outside (eq ▸ (show x ∈ A.idealSide m i ∩ A.idealSide m (!i) from ⟨hi, other ▸ hj⟩))

theorem poles_subset_idealSide (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (i : Bool) : P.points ⊆ A.idealSide m i := by
  intro x hx
  have both : x ∈ A.idealSide m i ∩ A.idealSide m (!i) :=
    (A.idealSide_properties P ambient dim δ hyp i).2.2.symm ▸ hx
  exact both.1

/-- At an intersection of independent shortest axes, the two poles of the
first axis lie on opposite ideal sides of the second. -/
theorem poles_on_opposite_idealSides (B : LocallyShortestAxis v b) (R : AxisPoles m b)
    [SimplyConnectedSpace (Presentation.RegularCover v)] (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) (meet : (A.trace ∩ B.trace).Nonempty) :
    ∃ i : Bool, P.positive ∈ B.idealSide m i ∧ P.negative ∈ B.idealSide m (!i) := by
  obtain ⟨i, j, different, along, against⟩ := regular_poles_on_opposite_ideal_sides v m a A.positions b B.positions
    ambient oneEnd dim δ hyp P.live R.live trivial A.finiteCut B.finiteCut A.edge B.edge A.connected B.connected
    A.minimum B.minimum meet P.along P.against
  have other : j = !i := by cases i <;> cases j <;> simp_all
  exact ⟨i, along, other ▸ against⟩

include P in
/-- If both poles of the second axis lie on one ideal side of the first,
the other side lies on the side of the second selected by a point at infinity. -/
theorem nested_idealSides_of_two_poles_in_same_side (B : LocallyShortestAxis v b) (R : AxisPoles m b)
    [SimplyConnectedSpace (Presentation.RegularCover v)] (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) (i j : Bool)
    (first : R.positive ∈ A.idealSide m (!i)) (second : R.negative ∈ A.idealSide m (!i))
    {x : BoundaryAtOne} (xA : x ∈ A.idealSide m i) (xB : x ∈ B.idealSide m j)
    (xAway : x ∉ R.points) :
    A.idealSide m i ⊆ B.idealSide m j ∧ B.idealSide m (!j) ⊆ A.idealSide m (!i) := by
  have polesApart := P.disjoint_of_trivial_common_period R δ hyp trivial
  have away (w : BoundaryAtOne) (hw : w ∈ R.points) : w ∉ P.points :=
    fun inP => Set.disjoint_left.mp polesApart inP hw
  have posAway := away R.positive (mem_insert _ _)
  have negAway := away R.negative (mem_insert_of_mem _ (mem_singleton _))
  have reverse (k l : ℤ) (equal : b ^ k = a ^ l) : b ^ k = 1 := equal.trans (trivial l k equal.symm)
  have apart : Disjoint A.trace B.trace := by
    by_contra crosses
    obtain ⟨z, hA, hB⟩ := Set.not_disjoint_iff.mp crosses
    obtain ⟨k, pos, neg⟩ :=
      B.poles_on_opposite_idealSides R A P ambient oneEnd dim δ hyp reverse ⟨z, hB, hA⟩
    have same := (A.sign_unique_off_poles P ambient dim δ hyp posAway pos first).trans
      (A.sign_unique_off_poles P ambient dim δ hyp negAway neg second).symm
    cases k <;> simp at same
  obtain ⟨QA, convexA⟩ := P.exists_quasiconvex δ hyp
  obtain ⟨QB, convexB⟩ := R.exists_quasiconvex δ hyp
  obtain ⟨near, _⟩ := signed_poles_near_regular_trace v m b B.positions δ hyp R.live B.finiteCut B.connected B.edge
    R.along R.against
  have awayLimitA : R.positive ∉ limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) := by
    rw [P.limit_eq δ hyp]
    exact posAway
  have traceB : B.trace ⊆ A.side (!i) :=
    subset_side_of_preconnected_near_ideal_point v m a A.positions ambient dim δ QA hyp convexA A.finiteCut A.edge
      (!i) awayLimitA first (isPathConnected_cutGeodesicTrace v 1 B.positions ⟨B.edge⟩ B.connected).isConnected.2
      (fun _ hB hA => Set.disjoint_left.mp apart hA hB) near
  have disjointSides : Disjoint (A.side i) (A.side (!i)) := by
    cases i
    · exact (disjoint_cutGeodesicSides v 1 A.positions).symm
    · exact disjoint_cutGeodesicSides v 1 A.positions
  have avoids : A.side i ⊆ (B.trace)ᶜ := fun _ hz hit => Set.disjoint_left.mp disjointSides hz (traceB hit)
  have xNear := (mem_regionIdealBoundary_regular_side_iff v m a A.positions ambient dim δ QA hyp convexA
    A.finiteCut A.edge i x).mp xA
  have awayLimitB : x ∉ limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b) := by
    rw [R.limit_eq δ hyp]
    exact xAway
  have within : A.side i ⊆ B.side j :=
    subset_side_of_preconnected_near_ideal_point v m b B.positions ambient dim δ QB hyp convexB B.finiteCut B.edge
      j awayLimitB xB (A.pathConnected_side ambient i).isConnected.2 avoids xNear
  have subset := regionIdealBoundary_mono v m within
  refine ⟨subset, fun w atW => ?_⟩
  have cover := (A.idealSide_properties P ambient dim δ hyp i).2.1
  have sides : w ∈ A.idealSide m i ∪ A.idealSide m (!i) := cover.symm ▸ mem_univ _
  refine sides.resolve_left (fun hA => ?_)
  have inR : w ∈ R.points := (B.idealSide_properties R ambient dim δ hyp j).2.2 ▸
    (show w ∈ B.idealSide m j ∩ B.idealSide m (!j) from ⟨subset hA, atW⟩)
  have other : w ∈ A.idealSide m (!i) := by
    rcases inR with rfl | neg
    · exact first
    · exact (mem_singleton_iff.mp neg).symm ▸ second
  exact away w inR ((A.idealSide_properties P ambient dim δ hyp i).2.2 ▸
    (show w ∈ A.idealSide m i ∩ A.idealSide m (!i) from ⟨hA, other⟩))

include P in
/-- The two corners not containing a pole of the third axis lie
entirely on opposite sides of it. -/
theorem opposite_idealCorners_third_sides {c : G} (B : LocallyShortestAxis v b) (C : LocallyShortestAxis v c)
    (Q : AxisPoles m b) (R : AxisPoles m c) [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (trivialAC : ∀ i j : ℤ, a ^ i = c ^ j → a ^ i = 1)
    (trivialBC : ∀ i j : ℤ, b ^ i = c ^ j → b ^ i = 1) (meet : (A.trace ∩ B.trace).Nonempty) (s t : Bool)
    (atPos : R.positive ∈ A.idealSide m s ∩ B.idealSide m (!t))
    (atNeg : R.negative ∈ A.idealSide m (!s) ∩ B.idealSide m t) :
    ∃ k, A.idealSide m s ∩ B.idealSide m t ⊆ C.idealSide m k ∧
      A.idealSide m (!s) ∩ B.idealSide m (!t) ⊆ C.idealSide m (!k) := by
  obtain ⟨QA, convexA⟩ := P.exists_quasiconvex δ hyp
  obtain ⟨QB, convexB⟩ := Q.exists_quasiconvex δ hyp
  obtain ⟨QC, convexC⟩ := R.exists_quasiconvex δ hyp
  have ideal (u w : Bool) := regionIdealBoundary_regular_corner v m a A.positions b B.positions ambient dim
    δ QA QB hyp convexA convexB trivialAB A.finiteCut B.finiteCut A.edge B.edge u w
  obtain ⟨k, left, right⟩ := opposite_ideal_corners_lie_in_opposite_third_sides v m a A.positions b c
    B.positions C.positions ambient oneEnd dim δ QA QB QC hyp P.live Q.live R.live convexA convexB convexC
    trivialAB trivialAC trivialBC A.finiteCut B.finiteCut C.finiteCut A.edge B.edge C.edge A.connected B.connected
    C.connected A.minimum B.minimum C.minimum meet P.along P.against R.along R.against s t atPos atNeg
  rw [ideal] at left right
  exact ⟨k, left, right⟩

end LocallyShortestAxis

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.idealSide_properties
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.nested_idealSides_of_two_poles_in_same_side
