import WellNestedWordProblem.AnnulusSplitting.DisjointIdealSides
import WellNestedWordProblem.AnnulusSplitting.FixedPointCorners
import WellNestedWordProblem.AnnulusSplitting.NestedGeometricSides

/-! The sides omitting the fixed points of a period can neither contain,
nor be contained in, a translated side. Disjointness on the ideal
boundary also gives disjointness of the corresponding closed shores. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingOrbitSides {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
local notation "D" => liftedGraph v (1 : G)
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)

namespace LocallyShortestAxis

set_option maxHeartbeats 2450000 in
/-- If a positive translate misses the axis, the two ideal sides
omitting the fixed points of the translating period are disjoint. -/
theorem disjoint_small_idealSides_of_disjoint_power_trace [SimplyConnectedSpace (Presentation.RegularCover v)]
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (t : Bool) (positive : H.positive ∈ A.idealSide m t) (negative : H.negative ∈ A.idealSide m t)
    (k : ℕ) (nonzero : k ≠ 0)
    (awayTrace : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ k)⁻¹) ⁻¹' A.trace)) :
    Disjoint (A.idealSide m (!t)) (boundaryAction m δ hyp (g ^ k) '' A.idealSide m (!t)) := by
  let α := boundaryAction m δ hyp
  let L := A.idealSide m (!t)
  let J := H.positivePower nonzero
  obtain ⟨B, trace, moves⟩ := A.exists_deck_translate δ hyp dim (g ^ k)
  let Q := P.translatedBy δ hyp (g ^ k)
  have apartPH := P.disjoint_of_disjoint_translate H δ hyp apart
  have apartPQ : Disjoint P.points Q.points := (P.translatedBy_points δ hyp (g ^ k)).symm ▸
    P.disjoint_positivePower_translate H δ hyp apartPH nonzero
  have fixed : α (g ^ k) H.positive = H.positive := J.period_fixes δ hyp (mem_insert _ _)
  have awayP : H.positive ∉ P.points := fun h => Set.disjoint_left.mp apartPH h (mem_insert _ _)
  have awayQ : H.positive ∉ Q.points := by
    rw [AxisPoles.translatedBy_points]
    rintro ⟨x, hx, equal⟩
    exact awayP (((α (g ^ k)).injective (equal.trans fixed.symm)) ▸ hx)
  have positiveB : H.positive ∈ B.idealSide m t := moves t ▸ ⟨_, positive, fixed⟩
  have together : H.positive ∈ A.idealSide m (!(!t)) ∩ B.idealSide m (!(!t)) := by
    rw [Bool.not_not]
    exact ⟨positive, positiveB⟩
  have alternatives := A.idealSides_disjoint_or_nested_of_disjoint_traces B P Q ambient oneEnd dim δ hyp
    apartPQ (trace.symm ▸ awayTrace) (!t) (!t) together awayP awayQ
  rw [← moves (!t)] at alternatives
  rcases alternatives with disjoint | compare
  · exact disjoint
  · have sides := A.idealSide_properties P ambient dim δ hyp t
    have outside {x : X} (hx : x ∈ H.points) (onPos : x ∈ A.idealSide m t) : x ∉ L := by
      intro hit
      exact Set.disjoint_left.mp apartPH (sides.2.2 ▸ ⟨onPos, hit⟩) hx
    have noPositive := outside (mem_insert _ _) positive
    have noNegative := outside (mem_insert_of_mem _ (mem_singleton _)) negative
    have inside : P.positive ∈ L := A.poles_subset_idealSide P ambient dim δ hyp (!t) (mem_insert _ _)
    have hp : P.positive ≠ J.positive := fun h => noPositive (h ▸ inside)
    have hq : P.positive ≠ J.negative := fun h => noNegative (h ▸ inside)
    have onPole := pole_mem_closed_of_comparable_translate m δ hyp (metricGroup_injective_zpowers J.live)
      J.along_metric J.against_metric (A.idealSide_properties P ambient dim δ hyp (!t)).1
      compare.symm inside hp hq
    exact (onPole.elim noPositive noNegative).elim

set_option maxHeartbeats 1800000 in
/-- Disjoint ideal sides on disjoint traces give disjoint closed
geometric sides, including the traces themselves. -/
theorem disjoint_closed_sides_of_disjoint_idealSides
    {a b : G} (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (P : AxisPoles m a) (Q : AxisPoles m b) (ambient : (D).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (awayTrace : Disjoint A.trace B.trace) (i j : Bool)
    (away : Disjoint (A.idealSide m i) (B.idealSide m j)) :
    Disjoint (closure (A.side i)) (closure (B.side j)) := by
  have leftPoles := A.poles_subset_idealSide P ambient dim δ hyp i
  have rightPoles := B.poles_subset_idealSide Q ambient dim δ hyp j
  have apart : Disjoint P.points Q.points := away.mono leftPoles rightPoles
  have oppositeA : Q.positive ∈ A.idealSide m (!i) := by
    have cover := (A.idealSide_properties P ambient dim δ hyp i).2.1
    have either : Q.positive ∈ A.idealSide m i ∪ A.idealSide m (!i) := cover.symm ▸ mem_univ _
    exact either.resolve_left (fun hit => Set.disjoint_left.mp away hit (rightPoles (mem_insert _ _)))
  have oppositeB : P.positive ∈ B.idealSide m (!j) := by
    have cover := (B.idealSide_properties Q ambient dim δ hyp j).2.1
    have either : P.positive ∈ B.idealSide m j ∪ B.idealSide m (!j) := cover.symm ▸ mem_univ _
    exact either.resolve_left (fun hit => Set.disjoint_left.mp away (leftPoles (mem_insert _ _)) hit)
  have insideB := A.trace_subset_side_of_disjoint_poles B P Q ambient dim δ hyp apart awayTrace (!i) oppositeA
  have avoids : closure (A.side i) ⊆ (B.trace)ᶜ := by
    change closure (cutGeodesicSide v 1 A.positions i) ⊆ (B.trace)ᶜ
    rw [closure_cutGeodesicSide_eq_compl_opposite A.positions dim i]
    exact compl_subset_compl.mpr insideB
  obtain ⟨n₁, convexA⟩ := P.exists_quasiconvex δ hyp
  obtain ⟨n₂, convexB⟩ := Q.exists_quasiconvex δ hyp
  have xNear := (mem_regionIdealBoundary_regular_side_iff v m a A.positions ambient dim δ n₁ hyp convexA
    A.finiteCut A.edge i P.positive).mp (leftPoles (mem_insert _ _))
  have off : P.positive ∉ limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b) := by
    rw [Q.limit_eq δ hyp]
    exact Set.disjoint_left.mp apart (mem_insert _ _)
  have included : closure (A.side i) ⊆ B.side (!j) :=
    subset_side_of_preconnected_near_ideal_point v m b B.positions ambient dim δ n₂ hyp convexB
      B.finiteCut B.edge (!j) off oppositeB (A.pathConnected_side ambient i).isConnected.2.closure avoids
      (NearTraceRegion.mono v xNear subset_closure)
  change Disjoint (closure (A.side i)) (closure (cutGeodesicSide v 1 B.positions j))
  rw [closure_cutGeodesicSide_eq_compl_opposite B.positions dim j]
  exact Set.disjoint_left.mpr (fun _ hx hy => hy (included hx))

end LocallyShortestAxis

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.disjoint_small_idealSides_of_disjoint_power_trace
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.disjoint_closed_sides_of_disjoint_idealSides
