import WellNestedWordProblem.AnnulusSplitting.SquareAxisOrientation
import WellNestedWordProblem.AnnulusSplitting.CutInput

/-! The orientation-reversing case of the surface-type annulus theorem. -/

namespace WellNestedWordProblem.Classification

open WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open WellNestedWordProblem.Geometry.CyclicStabilizers (CyclicSplitting)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology

variable {G T : Type} [Group G] {ev : T → G}

set_option maxHeartbeats 4200000 in
/-- If an infinite cyclic cover has one end but a positive power gives
two ends, its exchanged cut supplies a one-sided pattern. The global
one-sided minimum then yields a cyclic splitting. -/
theorem cyclicSplitting_of_surface_type_with_reversing_period
    (m : Marking ev) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (one : OneEnded ev)
    (noThree : ∀ g : G, Function.Injective (fun j : ℤ => g ^ j) → ¬ ThreeRelativeEnds m g)
    {a : G} (live : Function.Injective (fun j : ℤ => a ^ j))
    {A : Set (Schreier.Vertex a)} (cut : FiniteCut (Schreier.graph m a) A)
    (b : G) (liveB : Function.Injective (fun j : ℤ => b ^ j))
    (nonseparating : ¬ Nontrivial (Schreier.graph m b).end)
    (somePower : ∃ k : ℕ, 0 < k ∧ Nontrivial (Schreier.graph m (b ^ k)).end) :
    CyclicSplitting G := by
  let _ : Group.IsFinitelyPresented G := finite_presentation_of_four_point m δ hyp
  obtain ⟨rank, eval, words, valid, surj, _, simply, _, _⟩ :=
    exists_finite_presentation_universal_cyclic_cover m a
  let v := markedVoltage eval words valid
  let _ : SimplyConnectedSpace (RegularCover v) := simply
  have base := markedComplex_preconnected words
  have loops (t : T) := marked_loop_of_surjective eval words valid surj (ev t)
  obtain ⟨_, _, _, exchangedCut, swapped, regular, _, _, _, _⟩ :=
    exists_surface_type_track_with_exchanged_sides m b v one base loops liveB noThree nonseparating somePower
  obtain ⟨n, pattern, noncoorientable, edgeInjective⟩ :=
    exists_noncoorientable_normalType_of_exchanged_cut v b swapped exchangedCut
      (liftedGraph_preconnected v (b ^ 2) m base loops) regular
  obtain ⟨minimum⟩ := nonempty_minimalOneSidedNormalType v ⟨b, n, pattern, liveB, noncoorientable, edgeInjective⟩
  obtain ⟨poles, axis, shortest, positions⟩ :=
    exists_shortest_square_axis_of_minimal_oneSidedPattern minimum one base loops δ hyp noThree live cut
  exact cyclicSplitting_of_shortest_square minimum tf one base loops
    (fun _ => markedComplex_face_card words) δ hyp noThree poles shortest positions

/-- It suffices to prove the surface-type annulus theorem in the case
where each period with a separating positive power already separates. -/
theorem surfaceTypeAnnulusInput_of_preserving_periods
    (preserving :
      ∀ (G : Type) [Group G] [Infinite G] {T : Type} {ev : T → G} (m : Marking ev) (δ : ℕ),
        Rips.FourPoint (wordDistance m) δ → (∀ g : G, IsOfFinOrder g → g = 1) → OneEnded ev →
        (∀ g : G, Function.Injective (fun j : ℤ => g ^ j) → ¬ ThreeRelativeEnds m g) →
        (∀ b : G, Function.Injective (fun j : ℤ => b ^ j) →
          (∃ k : ℕ, 0 < k ∧ Nontrivial (Schreier.graph m (b ^ k)).end) →
          Nontrivial (Schreier.graph m b).end) →
        ∀ a : G, Function.Injective (fun j : ℤ => a ^ j) →
          (∃ S, FiniteCut (Schreier.graph m a) S) → CyclicSplitting G) :
    SurfaceTypeAnnulusInput := by
  intro H _ _ X eval m δ hyp tf one noThree a live cut
  by_cases reverse : ∃ b : H, Function.Injective (fun j : ℤ => b ^ j) ∧
      ¬ Nontrivial (Schreier.graph m b).end ∧
      ∃ k : ℕ, 0 < k ∧ Nontrivial (Schreier.graph m (b ^ k)).end
  · obtain ⟨b, liveB, oneB, somePower⟩ := reverse
    obtain ⟨_, cut⟩ := cut
    exact cyclicSplitting_of_surface_type_with_reversing_period m δ hyp tf one noThree live cut
      b liveB oneB somePower
  · apply preserving H m δ hyp tf one noThree _ a live cut
    intro b liveB somePower
    by_contra oneB
    exact reverse ⟨b, liveB, oneB, somePower⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.cyclicSplitting_of_surface_type_with_reversing_period
#print axioms WellNestedWordProblem.Classification.surfaceTypeAnnulusInput_of_preserving_periods
