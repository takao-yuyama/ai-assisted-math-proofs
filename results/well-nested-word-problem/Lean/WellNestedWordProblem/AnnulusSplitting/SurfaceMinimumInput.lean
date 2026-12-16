import WellNestedWordProblem.AnnulusSplitting.SurfaceTrack
import WellNestedWordProblem.AnnulusSplitting.GlobalMinimum

/-! Apply the minimum over cyclic covers to one fixed presentation of
the group. A globally least-weight pattern gives a finite cut with a
connected regular lift under the surface-type hypotheses. -/
namespace WellNestedWordProblem.Classification

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.NormalPattern
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology

variable {G T : Type} [Group G] {ev : T → G}

private theorem infinite_order_positive_power {a : G}
    (live : Function.Injective (fun z : ℤ => a^z)) {k : ℕ} (positive : 0 < k) :
    Function.Injective (fun z : ℤ => (a^k)^z) := by
  intro i j eq
  have powers : a^((k : ℤ)*i) = a^((k : ℤ)*j) := by simpa only [zpow_mul,zpow_natCast] using eq
  exact mul_left_cancel₀ (by exact_mod_cast positive.ne' : (k : ℤ) ≠ 0) (live powers)

/-- One fixed finite presentation admits a minimizing normal pattern
among all infinite cyclic covers having at least two relative ends.
Its exact cut has a connected lift in the surface-type case. -/
theorem exists_four_point_surface_type_global_minimizer (m : Marking ev) (one : OneEnded ev)
    (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (noThree : ∀ a : G, Function.Injective (fun z : ℤ => a^z) → ¬ ThreeRelativeEnds m a)
    {a₀ : G} (live₀ : Function.Injective (fun z : ℤ => a₀^z))
    (ends₀ : Nontrivial (Schreier.graph m a₀).end) :
    ∃ (rank : ℕ) (eval : Fin rank → G) (words : List (List (Fin rank × Bool)))
      (valid : ∀ w ∈ words, FreeGroup.lift eval (Electric.Combing.ordinaryWord w) = 1),
      let v := markedVoltage eval words valid
      let eligible := {a : G | Function.Injective (fun z : ℤ => a^z) ∧ Nontrivial (Schreier.graph m a).end}
      Function.Surjective (FreeGroup.lift eval) ∧ SimplyConnectedSpace (RegularCover v) ∧
      ∃ (a : eligible) (n : ℕ) (s : NormalType (LiftIncidence v (Schreier.Vertex a.val)) (Fin n))
        (p : Positions n) (S : Set (_ × Schreier.Vertex a.val)),
        EssentialForEdgePaths v a.val s ∧ EmbeddedInFaces s p ∧ FiniteCut (liftedGraph v a.val) S ∧
        (regularMidpointGraph v a.val S).Preconnected ∧
        (∃ numbering : Fin n ≃ CutEdge v a.val S, ∀ i, s.edge i = cutEdgeCell v a.val S (numbering i)) ∧
        (∀ (c : eligible) (k : ℕ) (r : NormalType (LiftIncidence v (Schreier.Vertex c.val)) (Fin k)),
          EssentialForEdgePaths v c.val r → n ≤ k) ∧
        ∀ (c : eligible) (r : NormalType (LiftIncidence v (Schreier.Vertex c.val)) (Fin n)) (q : Positions n),
          EssentialForEdgePaths v c.val r →
          hyperbolicLength (markedComplex words) n ((LiftedCell.incidenceCover v (Schreier.Vertex a.val)).project s) p ≤
            hyperbolicLength (markedComplex words) n ((LiftedCell.incidenceCover v (Schreier.Vertex c.val)).project r) q := by
  let _ : Group.IsFinitelyPresented G := finite_presentation_of_four_point m C hyp
  obtain ⟨rank,eval,words,valid,onto,_,simply,_,_⟩ := exists_finite_presentation_universal_cyclic_cover m a₀
  let v := markedVoltage eval words valid
  let _ : SimplyConnectedSpace (RegularCover v) := simply
  let _ := identityCover_simplyConnected v
  let eligible := {a : G | Function.Injective (fun z : ℤ => a^z) ∧ Nontrivial (Schreier.graph m a).end}
  have someCover : eligible.Nonempty := ⟨a₀,live₀,ends₀⟩
  have connected := markedComplex_preconnected words
  have loops (t : T) := marked_loop_of_surjective eval words valid onto (ev t)
  have cuts (a : G) (ha : a ∈ eligible) : ∃ S, FiniteCut (liftedGraph v a) S := by
    let _ := graphLocallyFinite v a
    exact finite_cut_of_nontrivial_end ((nontrivial_end_iff v a m connected loops).mpr ha.2)
  obtain ⟨a,n,s,p,essential,least,shortest⟩ :=
    exists_edgeEssential_minimizer_across_cyclic_covers v m one connected loops eligible someCover cuts
  have joined := liftedGraph_preconnected v a.val m connected loops
  obtain ⟨S,cut,inside,outside,numbering,edgeEq⟩ :=
    exists_connected_cut_numbering_of_minimal_weight essential joined (least a)
  have oneEnd := identityCover_subsingleton_end v m one connected loops
  have regular := regularMidpointGraph_preconnected_of_at_most_two_relative_ends v m a.val connected loops oneEnd
    (fun k positive => noThree (a.val^k) (infinite_order_positive_power a.property.1 positive)) cut inside outside
  exact ⟨rank,eval,words,valid,onto,simply,a,n,s,p,S,essential,
    embeddedInFaces_of_minimal_weight p essential joined (least a),cut,regular,⟨numbering,edgeEq⟩,least,shortest⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.exists_four_point_surface_type_global_minimizer
