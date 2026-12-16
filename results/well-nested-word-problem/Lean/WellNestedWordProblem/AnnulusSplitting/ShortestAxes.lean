import WellNestedWordProblem.AnnulusSplitting.ShiftedCrossing
import WellNestedWordProblem.AnnulusSplitting.SurfacePowerMinimum

/-! A fixed cyclic cover with two relative ends admits a shortest axis. -/

namespace WellNestedWordProblem.Classification

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary (OneEnded)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusShortestAxes {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V}

/-- Under the surface-type bound on relative ends, a cover with two
relative ends has a shortest cut with a connected, locally shortest
regular lift. -/
theorem exists_shortest_axis_of_two_relative_ends (v : Voltage K G) (m : Marking ev)
    [SimplyConnectedSpace (RegularCover v)] (one : OneEnded ev)
    (connected : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ a : G, Function.Injective (fun n : ℤ => a ^ n) → ¬ ThreeRelativeEnds m a)
    {a : G} (P : AxisPoles m a) (ends : Nontrivial (Schreier.graph m a).end) :
    ∃ (A : LocallyShortestAxis v a) (p : ShortestCut v a A.shore),
      A.positions = p.positions ∘ projectRegularCutEdge v a := by
  let _ := graphLocallyFinite v a
  let _ := identityCover_simplyConnected v
  obtain ⟨S, cut⟩ := finite_cut_of_nontrivial_end ((nontrivial_end_iff v a m connected loops).mpr ends)
  obtain ⟨n, pattern, positions, essential, least, shortest⟩ :=
    exists_edgeEssential_hyperbolic_minimizer v a m one connected loops cut
  have joined := liftedGraph_preconnected v a m connected loops
  obtain ⟨U, shortestCut, _, _, _⟩ :=
    exists_cut_of_shortest_edgeEssential_pattern v a positions essential joined least shortest
  obtain ⟨inside, outside⟩ := shortestCut.cut.preconnected_sides_of_minimum joined shortestCut.weight
  have regular := regularMidpointGraph_preconnected_of_at_most_two_relative_ends v m a connected loops
    (identityCover_subsingleton_end v m one connected loops)
    (fun k positive => noThree (a ^ k) (P.positivePower positive.ne').live) shortestCut.cut inside outside
  obtain ⟨x, hx⟩ := shortestCut.cut.leftInfinite.nonempty
  obtain ⟨y, hy⟩ := shortestCut.cut.rightInfinite.nonempty
  obtain ⟨walk⟩ := joined x y
  obtain ⟨⟨⟨u, z⟩, edge⟩, _, hu, hz⟩ := walk.exists_boundary_dart U hx hy
  obtain ⟨u', liftU⟩ := identityGraphToCoset_surjective v a u
  obtain ⟨z', liftedEdge, liftZ⟩ := identityGraphToCoset_lift v a (liftU.symm ▸ edge)
  have first : identityGraphToCoset v a u' ∈ U := liftU.symm ▸ hu
  have last : identityGraphToCoset v a z' ∉ U := liftZ.symm ▸ hz
  let e : RegularCutEdge v a U := ⟨(u', z'), liftedEdge, first, last⟩
  have minimal := shortestCut_regularLift_locallyShortest_of_surfaceType v m one connected loops noThree P.live shortestCut
  exact ⟨⟨U, shortestCut.cut, e, shortestCut.positions ∘ projectRegularCutEdge v a, regular, minimal⟩,
    shortestCut, rfl⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.exists_shortest_axis_of_two_relative_ends
