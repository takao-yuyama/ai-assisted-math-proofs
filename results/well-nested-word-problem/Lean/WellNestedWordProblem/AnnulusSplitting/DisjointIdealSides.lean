import WellNestedWordProblem.AnnulusSplitting.ShiftedCrossing

/-! For disjoint periodic tracks, ideal sides omitting a shared ideal
point are disjoint or included one in the other. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusDisjointIdealSides {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
local notation "D" => liftedGraph v (1 : G)
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)

private theorem LocallyShortestAxis.poles_in_one_side_of_disjoint_trace {a b : G}
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (Q : AxisPoles m b)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (disjoint : Disjoint A.trace B.trace) :
    ∃ j : Bool, Q.positive ∈ A.idealSide m j ∧ Q.negative ∈ A.idealSide m j := by
  obtain ⟨j, within⟩ := exists_cutGeodesicSide_of_preconnected v 1 A.positions dim
    (isPathConnected_cutGeodesicTrace v 1 B.positions ⟨B.edge⟩ B.connected).isConnected.2
    (fun _ onB onA => Set.disjoint_left.mp disjoint onA onB)
  obtain ⟨positive, negative⟩ := signed_poles_near_regular_trace v m b B.positions δ hyp
    Q.live B.finiteCut B.connected B.edge Q.along Q.against
  exact ⟨j, mem_regionIdealBoundary_of_nearTraceRegion v m (NearTraceRegion.mono v positive within),
    mem_regionIdealBoundary_of_nearTraceRegion v m (NearTraceRegion.mono v negative within)⟩

/-- A disjoint trace lies on the geometric side of its positive pole,
provided that the pole is outside the reference pole pair. -/
theorem LocallyShortestAxis.trace_subset_side_of_disjoint_poles {a b : G}
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (P : AxisPoles m a) (Q : AxisPoles m b) (ambient : (D).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (apart : Disjoint P.points Q.points) (disjoint : Disjoint A.trace B.trace)
    (j : Bool) (pole : Q.positive ∈ A.idealSide m j) : B.trace ⊆ A.side j := by
  obtain ⟨q, convex⟩ := P.exists_quasiconvex δ hyp
  have off : Q.positive ∉ limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) := by
    rw [P.limit_eq δ hyp]
    exact Set.disjoint_left.mp apart.symm (mem_insert _ _)
  have near := (signed_poles_near_regular_trace v m b B.positions δ hyp Q.live B.finiteCut
    B.connected B.edge Q.along Q.against).1
  exact subset_side_of_preconnected_near_ideal_point v m a A.positions ambient dim δ q hyp convex
    A.finiteCut A.edge j off pole
    (isPathConnected_cutGeodesicTrace v 1 B.positions ⟨B.edge⟩ B.connected).isConnected.2
    (fun _ onB onA => Set.disjoint_left.mp disjoint onA onB) near

set_option maxHeartbeats 750000 in
theorem LocallyShortestAxis.idealSides_disjoint_or_nested_of_disjoint_traces {a b : G}
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (P : AxisPoles m a) (Q : AxisPoles m b)
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (apart : Disjoint P.points Q.points) (disjoint : Disjoint A.trace B.trace)
    (i j : Bool) {x : X} (shared : x ∈ A.idealSide m (!i) ∩ B.idealSide m (!j))
    (offP : x ∉ P.points) (offQ : x ∉ Q.points) :
    Disjoint (A.idealSide m i) (B.idealSide m j) ∨
      A.idealSide m i ⊆ B.idealSide m j ∨ B.idealSide m j ⊆ A.idealSide m i := by
  obtain ⟨r, Qpos, Qneg⟩ := A.poles_in_one_side_of_disjoint_trace B Q dim δ hyp disjoint
  obtain ⟨s, Ppos, Pneg⟩ := B.poles_in_one_side_of_disjoint_trace A P dim δ hyp disjoint.symm
  have trivialAB := P.trivial_common_period_of_disjoint Q δ hyp apart
  have trivialBA := Q.trivial_common_period_of_disjoint P δ hyp apart.symm
  by_cases rEq : r = i
  · subst r
    have inA : Q.positive ∈ A.idealSide m (!(!i)) := by simpa only [Bool.not_not] using Qpos
    have inA' : Q.negative ∈ A.idealSide m (!(!i)) := by simpa only [Bool.not_not] using Qneg
    have sub := (A.nested_idealSides_of_two_poles_in_same_side P B Q ambient oneEnd dim δ hyp trivialAB
      (!i) (!j) inA inA' shared.1 shared.2 offQ).2
    exact Or.inr (Or.inr (by simpa only [Bool.not_not] using sub))
  by_cases sEq : s = j
  · subst s
    have inB : P.positive ∈ B.idealSide m (!(!j)) := by simpa only [Bool.not_not] using Ppos
    have inB' : P.negative ∈ B.idealSide m (!(!j)) := by simpa only [Bool.not_not] using Pneg
    have sub := (B.nested_idealSides_of_two_poles_in_same_side Q A P ambient oneEnd dim δ hyp trivialBA
      (!j) (!i) inB inB' shared.2 shared.1 offP).2
    exact Or.inr (Or.inl (by simpa only [Bool.not_not] using sub))
  have rr := Bool.eq_not_of_ne rEq
  have ss := Bool.eq_not_of_ne sEq
  have forward := (A.nested_idealSides_of_two_poles_in_same_side P B Q ambient oneEnd dim δ hyp trivialAB
    i (!j) (rr ▸ Qpos) (rr ▸ Qneg) (A.poles_subset_idealSide P ambient dim δ hyp i (mem_insert _ _))
    (ss ▸ Ppos) (Set.disjoint_left.mp apart (mem_insert _ _))).1
  have backward := (B.nested_idealSides_of_two_poles_in_same_side Q A P ambient oneEnd dim δ hyp trivialBA
    j (!i) (ss ▸ Ppos) (ss ▸ Pneg) (B.poles_subset_idealSide Q ambient dim δ hyp j (mem_insert _ _))
    (rr ▸ Qpos) (Set.disjoint_left.mp apart.symm (mem_insert _ _))).1
  refine Or.inl (Set.disjoint_left.mpr (fun z inA inB => ?_))
  exact Set.disjoint_left.mp apart ((A.idealSide_properties P ambient dim δ hyp i).2.2 ▸
    (show z ∈ A.idealSide m i ∩ A.idealSide m (!i) from ⟨inA, backward inB⟩))
    ((B.idealSide_properties Q ambient dim δ hyp j).2.2 ▸
      (show z ∈ B.idealSide m j ∩ B.idealSide m (!j) from ⟨inB, forward inA⟩))

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.trace_subset_side_of_disjoint_poles
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.idealSides_disjoint_or_nested_of_disjoint_traces
