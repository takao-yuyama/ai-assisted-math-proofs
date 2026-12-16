import WellNestedWordProblem.AnnulusSplitting.CutInput
import WellNestedWordProblem.AnnulusSplitting.MinimalEmbeddedPattern
import WellNestedWordProblem.AnnulusSplitting.ConnectedTrack

/-! Supply the facewise embedded least-complexity pattern directly from
the four-point and relative-end inputs of the algebraic annulus theorem. -/

namespace WellNestedWordProblem.Classification

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.GraphEnds NormalPattern
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)

attribute [local instance] WNPlane.projectInstance cyclicDeckAction cosetAction cosetTopology

variable {G T : Type} [Group G] {ev : T → G}

/-- In the cyclic quotient the least-weight, least-length pattern has a
facewise embedded realization. Its pattern vertices number the edges
of an essential cut whose half-level is a single two-sided track. -/
theorem exists_four_point_embeddedInFaces_minimizer (m : Marking ev) (hEnd : OneEnded ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (a : G)
    (ends : Nontrivial (Schreier.graph m a).end) :
    ∃ (rank : ℕ) (eval : Fin rank → G) (words : List (List (Fin rank × Bool)))
      (valid : ∀ w ∈ words, FreeGroup.lift eval (Electric.Combing.ordinaryWord w) = 1),
      let v := markedVoltage eval words valid
      (∀ cell ∈ (markedComplex words).faces, cell.card ≤ 3) ∧
      Function.Surjective (FreeGroup.lift eval) ∧
      SimplyConnectedSpace (RegularCover v) ∧
      IsQuotientCoveringMap (regularToCoset v a) (Subgroup.zpowers a) ∧
      (liftedGraph v a).Preconnected ∧
      ∃ (n : ℕ) (s : Geometry.NormalPattern.NormalType (Geometry.NormalPattern.LiftIncidence v (Schreier.Vertex a)) (Fin n)) (p : Geometry.NormalPattern.Positions n),
        Tracks.EssentialForEdgePaths v a s ∧ Tracks.EmbeddedInFaces s p ∧ s.arcGraph.Preconnected ∧
        (∃ S, FiniteCut (liftedGraph v a) S ∧
          ((liftedGraph v a).induce S).Preconnected ∧ ((liftedGraph v a).induce Sᶜ).Preconnected ∧
          (Tracks.midpointGraph v a S).Preconnected ∧
          (∃ c : (Tracks.midpointGraph v a S).ConnectedComponent,
            Tracks.track v a c = Tracks.halfLevel v a S) ∧
          Tracks.EssentialHalfLevel v a S ∧
          ∃ numbering : Fin n ≃ Tracks.CutEdge v a S, ∀ i, s.edge i = Tracks.cutEdgeCell v a S (numbering i)) ∧
        (∀ (k : ℕ) (r : Geometry.NormalPattern.NormalType (Geometry.NormalPattern.LiftIncidence v (Schreier.Vertex a)) (Fin k)),
          Tracks.EssentialForEdgePaths v a r → n ≤ k) ∧
        ∀ (r : Geometry.NormalPattern.NormalType (Geometry.NormalPattern.LiftIncidence v (Schreier.Vertex a)) (Fin n)) (q : Geometry.NormalPattern.Positions n),
          Tracks.EssentialForEdgePaths v a r →
          Geometry.NormalPattern.hyperbolicLength (markedComplex words) n
            ((Geometry.NormalPattern.LiftedCell.incidenceCover v (Schreier.Vertex a)).project s) p ≤
          Geometry.NormalPattern.hyperbolicLength (markedComplex words) n
            ((Geometry.NormalPattern.LiftedCell.incidenceCover v (Schreier.Vertex a)).project r) q := by
  let _ : Group.IsFinitelyPresented G := finite_presentation_of_four_point m C hyp
  obtain ⟨rank,eval,words,valid,surjective,_,simply,quotient,_⟩ :=
    exists_finite_presentation_universal_cyclic_cover m a
  let v := markedVoltage eval words valid
  let _ : SimplyConnectedSpace (RegularCover v) := simply
  have connected := markedComplex_preconnected words
  have loops (t : T) := marked_loop_of_surjective eval words valid surjective (ev t)
  have lifted := liftedGraph_preconnected v a m connected loops
  obtain ⟨S₀,cut₀,_⟩ := exists_essential_halfLevel_of_relative_ends v m a connected loops ends
  obtain ⟨n,s,p,essential,least,shortest⟩ :=
    Tracks.exists_edgeEssential_hyperbolic_minimizer v a m hEnd connected loops cut₀
  obtain ⟨S,cut,inside,outside,numbering,edge_eq⟩ :=
    Tracks.exists_connected_cut_numbering_of_minimal_weight essential lifted least
  have midpoints := Tracks.preconnected_midpointGraph_of_oneEnded
    v a m hEnd connected loops cut inside outside
  exact ⟨rank,eval,words,valid,fun _ => markedComplex_face_card words,surjective,simply,quotient,
    lifted,n,s,p,essential,Tracks.embeddedInFaces_of_minimal_weight p essential lifted least,
    Tracks.preconnected_arcGraph_of_cut_numbering numbering edge_eq midpoints,
    ⟨S,cut,inside,outside,midpoints,Tracks.exists_track_eq_halfLevel_of_preconnected v a cut lifted midpoints,
      Tracks.essentialHalfLevel_of_finiteCut v a S cut lifted,numbering,edge_eq⟩,least,shortest⟩

end WellNestedWordProblem.Classification
