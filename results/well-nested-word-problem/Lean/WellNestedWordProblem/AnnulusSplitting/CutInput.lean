import WNGraphManyEnds
import WellNestedWordProblem.AnnulusSplitting.UniversalCover
import WNFourPointFinitePresentation
import WellNestedWordProblem.AnnulusSplitting.TrackCollar
import WellNestedWordProblem.AnnulusSplitting.TrackCrossings
import WellNestedWordProblem.AnnulusSplitting.EssentialPattern
import WellNestedWordProblem.AnnulusSplitting.CutNormalPattern
import WellNestedWordProblem.AnnulusSplitting.EssentialNormalPattern
import WellNestedWordProblem.AnnulusSplitting.PatternPotential
import WellNestedWordProblem.FiniteCyclicHierarchy.Classification

/-! Interfaces for the multi-band and surface-type cases of Scott–Swarup.
They use finite obstacles in the ordinary Schreier graph. -/

namespace WellNestedWordProblem.Classification

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.GraphEnds
open WellNestedWordProblem.Geometry.CyclicStabilizers (CyclicSplitting)
open MullerSchupp.CenterGeometry (Marking)
open WNExternal.OpenAI.Polyhedron (Voltage)
attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [Group G] {ev : T → G}

/-- Three infinite components of the complement of one finite obstacle. -/
def ThreeRelativeEnds (m : Marking ev) (a : G) : Prop :=
  ∃ B : Finset (Schreier.Vertex a), ∃ c : Fin 3 → (Schreier.graph m a).ComponentCompl B,
    Function.Injective c ∧ ∀ i, (c i).supp.Infinite

theorem threeRelativeEnds_iff (m : Marking ev) (a : G) :
    ThreeRelativeEnds m a ↔ ∃ e : Fin 3 → (Schreier.graph m a).end, Function.Injective e := by
  let _ := Schreier.graphLocallyFinite m a
  exact (end_family_iff_infinite_complement_components (Schreier.graph_preconnected m a) 3).symm

open WellNestedWordProblem.AnnulusSplitting in
/-- Two distinct relative ends give a compact oriented half-level with the associated
signed intersection properties in the coset cover. -/
theorem exists_essential_halfLevel_of_relative_ends {V : Type} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} (labels : Voltage K G) (m : Marking ev) (a : G) {b : V}
    (connected : (AnnulusSplitting.baseGraph K).Preconnected)
    (loops : ∀ t : T, ∃ p : (AnnulusSplitting.baseGraph K).Walk b b, AnnulusSplitting.walkValue labels p = ev t)
    (ends : Nontrivial (Schreier.graph m a).end) :
    ∃ S, FiniteCut (AnnulusSplitting.liftedGraph labels a) S ∧ AnnulusSplitting.Tracks.EssentialHalfLevel labels a S := by
  let _ := Schreier.graphLocallyFinite m a
  obtain ⟨S, cut⟩ := (AnnulusSplitting.exists_finiteCut_iff labels a m connected loops).mpr
    (finite_cut_of_nontrivial_end ends)
  exact ⟨S, cut, AnnulusSplitting.Tracks.essentialHalfLevel_of_finiteCut labels a S cut
    (AnnulusSplitting.liftedGraph_preconnected labels a m connected loops)⟩

open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.Geometry.NormalPattern in
attribute [local instance] AnnulusSplitting.cosetAction in
/-- The essential cut supplied by two relative ends has a finite, numbered
normal type in the coset cover. -/
theorem exists_numbered_essential_halfLevel_of_relative_ends {V : Type} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} (labels : Voltage K G) (m : Marking ev) (a : G) {b : V}
    (connected : (AnnulusSplitting.baseGraph K).Preconnected)
    (loops : ∀ t : T, ∃ p : (AnnulusSplitting.baseGraph K).Walk b b, AnnulusSplitting.walkValue labels p = ev t)
    (ends : Nontrivial (Schreier.graph m a).end) :
    ∃ S, FiniteCut (AnnulusSplitting.liftedGraph labels a) S ∧ AnnulusSplitting.Tracks.EssentialHalfLevel labels a S ∧
      ∃ numbering : Fin (Nat.card (AnnulusSplitting.Tracks.CutEdge labels a S)) ≃ AnnulusSplitting.Tracks.CutEdge labels a S,
        ∃ s : Geometry.NormalPattern.NormalType (Geometry.NormalPattern.LiftIncidence labels (Schreier.Vertex a))
            (Fin (Nat.card (AnnulusSplitting.Tracks.CutEdge labels a S))),
          ∀ i, s.edge i = AnnulusSplitting.Tracks.cutEdgeCell labels a S (numbering i) := by
  obtain ⟨S, cut, essential⟩ := exists_essential_halfLevel_of_relative_ends labels m a connected loops ends
  exact ⟨S, cut, essential, AnnulusSplitting.Tracks.exists_numbered_cutNormalType labels a S cut⟩

open WellNestedWordProblem.AnnulusSplitting in
/-- From two relative ends, obtain a finite cut in the coset cover and a
midpoint component that detects a crossing outside any prescribed finite
obstacle. Its signed sum vanishes on the boundaries of lifted faces. -/
theorem exists_cover_crossing_component {V : Type} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} (labels : Voltage K G) (m : Marking ev) (a : G) {b : V}
    (connected : (AnnulusSplitting.baseGraph K).Preconnected)
    (loops : ∀ t : T, ∃ p : (AnnulusSplitting.baseGraph K).Walk b b, AnnulusSplitting.walkValue labels p = ev t)
    (ends : Nontrivial (Schreier.graph m a).end) (obstacle : Finset (V × Schreier.Vertex a)) :
    ∃ S, FiniteCut (AnnulusSplitting.liftedGraph labels a) S ∧
      ∃ x ∉ obstacle, ∃ y ∉ obstacle, ∃ p : (AnnulusSplitting.liftedGraph labels a).Walk x y,
        ∃ C : (normalMidpointGraphOn (AnnulusSplitting.liftedGraph labels a) S
            (AnnulusSplitting.liftedTriangles labels a)).ConnectedComponent,
          (p.darts.map (fun d => selectedCrossing S (componentCrossingEdges C)
            d.fst d.snd)).sum ≠ 0 ∧
          ∀ {u v w : V × Schreier.Vertex a}, (AnnulusSplitting.liftedGraph labels a).Adj u v →
            (AnnulusSplitting.liftedGraph labels a).Adj v w → (AnnulusSplitting.liftedGraph labels a).Adj w u →
            {u,v,w} ∈ AnnulusSplitting.liftedTriangles labels a →
            selectedCrossing S (componentCrossingEdges C) u v +
              selectedCrossing S (componentCrossingEdges C) v w +
              selectedCrossing S (componentCrossingEdges C) w u = 0 := by
  let _ := Schreier.graphLocallyFinite m a
  obtain ⟨S, cut⟩ := (AnnulusSplitting.exists_finiteCut_iff labels a m connected loops).mpr
    (finite_cut_of_nontrivial_end ends)
  obtain ⟨x, hx, y, hy, p, signed⟩ :=
    cut.exists_crossing_walk (AnnulusSplitting.liftedGraph_preconnected labels a m connected loops) obstacle
  obtain ⟨C, nonzero⟩ := cut.exists_crossing_component
    (normalMidpointGraphOn (AnnulusSplitting.liftedGraph labels a) S (AnnulusSplitting.liftedTriangles labels a)) p (by rw [signed]; decide)
  exact ⟨S, cut, x, hx, y, hy, p, C, nonzero, componentCrossing_on_face C⟩

open WellNestedWordProblem.AnnulusSplitting in
/-- Relative ends give a compact two-sided geometric track with a nonzero
signed crossing on a lifted edge walk outside a prescribed obstacle. -/
theorem exists_compact_track_detecting_crossing {V : Type} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} (labels : Voltage K G) (m : Marking ev) (a : G) {b : V}
    (dim : ∀ cell ∈ K.faces, cell.card ≤ 3)
    (connected : (AnnulusSplitting.baseGraph K).Preconnected)
    (loops : ∀ t : T, ∃ p : (AnnulusSplitting.baseGraph K).Walk b b, AnnulusSplitting.walkValue labels p = ev t)
    (ends : Nontrivial (Schreier.graph m a).end) (obstacle : Finset (V × Schreier.Vertex a)) :
    ∃ S, FiniteCut (AnnulusSplitting.liftedGraph labels a) S ∧
      ∃ C : (AnnulusSplitting.Tracks.midpointGraph labels a S).ConnectedComponent,
        IsCompact (AnnulusSplitting.Tracks.track labels a C) ∧ IsPathConnected (AnnulusSplitting.Tracks.track labels a C) ∧
        (∀ z ∈ AnnulusSplitting.Tracks.track labels a C,
          connectedComponentIn (AnnulusSplitting.Tracks.halfLevel labels a S) z = AnnulusSplitting.Tracks.track labels a C) ∧
        IsOpen (AnnulusSplitting.Tracks.trackNeighborhood labels a C) ∧
        Nonempty (AnnulusSplitting.Tracks.trackNeighborhood labels a C ≃ₜ AnnulusSplitting.Tracks.track labels a C × Set.Ioo (0 : ℝ) 1) ∧
        ∃ x ∉ obstacle, ∃ y ∉ obstacle, ∃ p : (AnnulusSplitting.liftedGraph labels a).Walk x y,
          (p.darts.map (fun d => AnnulusSplitting.Tracks.geometricCrossing labels a C d.adj)).sum ≠ 0 ∧
          ∀ {u v w : V × Schreier.Vertex a}, (uv : (AnnulusSplitting.liftedGraph labels a).Adj u v) →
            (vw : (AnnulusSplitting.liftedGraph labels a).Adj v w) → (wu : (AnnulusSplitting.liftedGraph labels a).Adj w u) →
            {u,v,w} ∈ AnnulusSplitting.liftedTriangles labels a →
            AnnulusSplitting.Tracks.geometricCrossing labels a C uv + AnnulusSplitting.Tracks.geometricCrossing labels a C vw +
              AnnulusSplitting.Tracks.geometricCrossing labels a C wu = 0 := by
  obtain ⟨S, cut, x, hx, y, hy, p, C, nonzero, triangles⟩ :=
    exists_cover_crossing_component labels m a connected loops ends obstacle
  refine ⟨S, cut, C, AnnulusSplitting.Tracks.isCompact_track labels a dim cut C, AnnulusSplitting.Tracks.isPathConnected_track labels a C,
    fun _ hz => AnnulusSplitting.Tracks.connectedComponentIn_eq_track labels a dim hz,
    AnnulusSplitting.Tracks.isOpen_trackNeighborhood labels a dim C, ⟨AnnulusSplitting.Tracks.trackCollar labels a C⟩,
    x, hx, y, hy, p, ?_, ?_⟩
  · simpa only [← AnnulusSplitting.Tracks.selectedCrossing_eq_geometricCrossing labels a dim C] using nonzero
  · intro u v w uv vw wu face
    simpa only [← AnnulusSplitting.Tracks.selectedCrossing_eq_geometricCrossing labels a dim C] using triangles uv vw wu face

open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Presentation in
private theorem marked_presentation_end_iff {U : Type} [Fintype U] [DecidableEq U]
    (m : Marking ev) (a : G) (eval : U → G) (words : List (List (U × Bool)))
    (valid : ∀ w ∈ words, FreeGroup.lift eval (Electric.Combing.ordinaryWord w) = 1)
    (surjective : Function.Surjective (FreeGroup.lift eval)) :
    Nontrivial (AnnulusSplitting.liftedGraph (AnnulusSplitting.Presentation.markedVoltage eval words valid) a).end ↔
      Nontrivial (Schreier.graph m a).end :=
  AnnulusSplitting.nontrivial_end_iff (AnnulusSplitting.Presentation.markedVoltage eval words valid) a m
    (AnnulusSplitting.Presentation.markedComplex_preconnected words)
    (fun t => AnnulusSplitting.Presentation.marked_loop_of_surjective eval words valid surjective (ev t))

open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Presentation in
/-- A finite presentation supplies a simplicial model whose coset cover
has two distinct ends whenever the ordinary Schreier graph does. The
presentation and the marking used for the Schreier graph may differ. -/
theorem exists_finite_presentation_cover [Group.IsFinitelyPresented G]
    (m : Marking ev) (a : G) :
    ∃ (n : ℕ) (eval : Fin n → G) (words : List (List (Fin n × Bool)))
      (valid : ∀ w ∈ words, FreeGroup.lift eval (Electric.Combing.ordinaryWord w) = 1),
      (FreeGroup.lift eval).ker = Subgroup.normalClosure (AnnulusSplitting.Presentation.relatorSet words) ∧
      (Nontrivial (AnnulusSplitting.liftedGraph (AnnulusSplitting.Presentation.markedVoltage eval words valid) a).end ↔
        Nontrivial (Schreier.graph m a).end) := by
  obtain ⟨n, eval, words, surjective, kernel⟩ := AnnulusSplitting.Presentation.exists_signed_presentation G
  let valid := AnnulusSplitting.Presentation.valid_of_kernel_eq eval words kernel
  refine ⟨n, eval, words, valid, kernel, ?_⟩
  exact marked_presentation_end_iff m a eval words valid surjective

section UniversalCover

open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Presentation
attribute [local instance] cyclicDeckAction

/-- The model for a finitely presented group has a simply connected cover.
Its cyclic subgroup quotient has the relative-end condition of the
ordinary Schreier graph, for any finite symmetric marking. -/
theorem exists_finite_presentation_universal_cyclic_cover [Group.IsFinitelyPresented G]
    (m : Marking ev) (a : G) :
    ∃ (n : ℕ) (eval : Fin n → G) (words : List (List (Fin n × Bool)))
      (valid : ∀ w ∈ words, FreeGroup.lift eval (Electric.Combing.ordinaryWord w) = 1),
      let v := markedVoltage eval words valid
      Function.Surjective (FreeGroup.lift eval) ∧
        (FreeGroup.lift eval).ker = Subgroup.normalClosure (relatorSet words) ∧
        SimplyConnectedSpace (RegularCover v) ∧
        IsQuotientCoveringMap (regularToCoset v a) (Subgroup.zpowers a) ∧
        (Nontrivial (liftedGraph v a).end ↔ Nontrivial (Schreier.graph m a).end) := by
  obtain ⟨n, eval, words, surjective, kernel⟩ := exists_signed_presentation G
  let valid := valid_of_kernel_eq eval words kernel
  exact ⟨n, eval, words, valid, surjective, kernel,
    markedRegularCover_simplyConnected eval words valid surjective kernel,
    regularToCoset_isQuotientCoveringMap (markedVoltage eval words valid) a,
    marked_presentation_end_iff m a eval words valid surjective⟩

/-- The four-point hypothesis in the algebraic annulus input supplies the
universal cover and its cyclic quotient directly. -/
theorem exists_four_point_universal_cyclic_cover (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (a : G) :
    ∃ (n : ℕ) (eval : Fin n → G) (words : List (List (Fin n × Bool)))
      (valid : ∀ w ∈ words, FreeGroup.lift eval (Electric.Combing.ordinaryWord w) = 1),
      let v := markedVoltage eval words valid
      SimplyConnectedSpace (RegularCover v) ∧
        IsQuotientCoveringMap (regularToCoset v a) (Subgroup.zpowers a) ∧
        (Nontrivial (liftedGraph v a).end ↔ Nontrivial (Schreier.graph m a).end) := by
  let _ : Group.IsFinitelyPresented G := finite_presentation_of_four_point m C hyp
  obtain ⟨n, eval, words, valid, _, _, simply, quotient, ends⟩ :=
    exists_finite_presentation_universal_cyclic_cover m a
  exact ⟨n, eval, words, valid, simply, quotient, ends⟩

/-- The four-point and relative-end hypotheses give the essential half-level
in the cyclic quotient of a simply connected cover of a finite two-dimensional model. -/
theorem exists_four_point_essential_halfLevel (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (a : G)
    (ends : Nontrivial (Schreier.graph m a).end) :
    ∃ (n : ℕ) (eval : Fin n → G) (words : List (List (Fin n × Bool)))
      (valid : ∀ w ∈ words, FreeGroup.lift eval (Electric.Combing.ordinaryWord w) = 1),
      let v := markedVoltage eval words valid
      (∀ cell ∈ (markedComplex words).faces, cell.card ≤ 3) ∧
      SimplyConnectedSpace (RegularCover v) ∧
      IsQuotientCoveringMap (regularToCoset v a) (Subgroup.zpowers a) ∧
      ∃ S, FiniteCut (liftedGraph v a) S ∧ Tracks.EssentialHalfLevel v a S := by
  let _ : Group.IsFinitelyPresented G := finite_presentation_of_four_point m C hyp
  obtain ⟨n, eval, words, valid, surjective, _, simply, quotient, _⟩ :=
    exists_finite_presentation_universal_cyclic_cover m a
  exact ⟨n, eval, words, valid, fun _ => markedComplex_face_card words, simply, quotient,
    exists_essential_halfLevel_of_relative_ends (markedVoltage eval words valid) m a
      (markedComplex_preconnected words)
      (fun t => marked_loop_of_surjective eval words valid surjective (ev t)) ends⟩

open WellNestedWordProblem.Geometry.NormalPattern in
attribute [local instance] cosetAction in
/-- The annulus hypotheses give a least-weight oriented normal pattern,
with least hyperbolic length at that weight and essentiality along edge paths. -/
theorem exists_four_point_edgeEssential_minimizer (m : Marking ev) (hEnd : OneEnded ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (a : G)
    (ends : Nontrivial (Schreier.graph m a).end) :
    ∃ (rank : ℕ) (eval : Fin rank → G) (words : List (List (Fin rank × Bool)))
      (valid : ∀ w ∈ words, FreeGroup.lift eval (Electric.Combing.ordinaryWord w) = 1),
      let v := markedVoltage eval words valid
      (∀ cell ∈ (markedComplex words).faces, cell.card ≤ 3) ∧
      SimplyConnectedSpace (RegularCover v) ∧
      IsQuotientCoveringMap (regularToCoset v a) (Subgroup.zpowers a) ∧
      (liftedGraph v a).Preconnected ∧
      ∃ (n : ℕ) (s : Geometry.NormalPattern.NormalType (Geometry.NormalPattern.LiftIncidence v (Schreier.Vertex a)) (Fin n)) (p : Geometry.NormalPattern.Positions n),
        Tracks.EssentialForEdgePaths v a s ∧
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
  obtain ⟨S,cut,_⟩ := exists_essential_halfLevel_of_relative_ends v m a connected loops ends
  exact ⟨rank,eval,words,valid,fun _ => markedComplex_face_card words,simply,quotient,
    liftedGraph_preconnected v a m connected loops,
    Tracks.exists_edgeEssential_hyperbolic_minimizer v a m hEnd connected loops cut⟩

open WellNestedWordProblem.Geometry.NormalPattern in
attribute [local instance] cosetAction cosetTopology in
/-- The least-complexity normal pattern for edge paths can be chosen with
a nonzero stable affine index along a continuous proper path. -/
theorem exists_four_point_minimizer_with_affineIndex (m : Marking ev) (hEnd : OneEnded ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (a : G)
    (ends : Nontrivial (Schreier.graph m a).end) :
    ∃ (rank : ℕ) (eval : Fin rank → G) (words : List (List (Fin rank × Bool)))
      (valid : ∀ w ∈ words, FreeGroup.lift eval (Electric.Combing.ordinaryWord w) = 1),
      let v := markedVoltage eval words valid
      (∀ cell ∈ (markedComplex words).faces, cell.card ≤ 3) ∧
      SimplyConnectedSpace (RegularCover v) ∧
      IsQuotientCoveringMap (regularToCoset v a) (Subgroup.zpowers a) ∧
      (liftedGraph v a).Preconnected ∧
      ∃ (n : ℕ) (s : Geometry.NormalPattern.NormalType (Geometry.NormalPattern.LiftIncidence v (Schreier.Vertex a)) (Fin n)) (p : Geometry.NormalPattern.Positions n),
        Tracks.EssentialForEdgePaths v a s ∧
        (∀ (k : ℕ) (r : Geometry.NormalPattern.NormalType (Geometry.NormalPattern.LiftIncidence v (Schreier.Vertex a)) (Fin k)),
          Tracks.EssentialForEdgePaths v a r → n ≤ k) ∧
        (∀ (r : Geometry.NormalPattern.NormalType (Geometry.NormalPattern.LiftIncidence v (Schreier.Vertex a)) (Fin n)) (q : Geometry.NormalPattern.Positions n),
          Tracks.EssentialForEdgePaths v a r →
          Geometry.NormalPattern.hyperbolicLength (markedComplex words) n
            ((Geometry.NormalPattern.LiftedCell.incidenceCover v (Schreier.Vertex a)).project s) p ≤
          Geometry.NormalPattern.hyperbolicLength (markedComplex words) n
            ((Geometry.NormalPattern.LiftedCell.incidenceCover v (Schreier.Vertex a)).project r) q) ∧
        ∃ sign, s.Coorientation sign ∧
          ∃ (H : Tracks.PatternPotential s sign) (γ : ContinuousMap ℝ (CosetCover v a)) (index : ℤ),
            IsProperMap γ ∧ index ≠ 0 ∧ Tracks.StableAffineIndex (fun t => H.affineHeight (γ t)) index := by
  obtain ⟨rank,eval,words,valid,dim,simply,quotient,connected,n,s,p,essential,least,shortest⟩ :=
    exists_four_point_edgeEssential_minimizer m hEnd C hyp a ends
  exact ⟨rank,eval,words,valid,dim,simply,quotient,connected,n,s,p,essential,least,shortest,
    essential.exists_nonzero_affineIndex connected⟩

end UniversalCover

/-- The torsion-free case of the splitting result for a cyclic subgroup
with at least three relative ends. -/
def MultiBandAnnulusInput : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] {T : Type} {ev : T → G} (m : Marking ev) (C : ℕ),
    Rips.FourPoint (wordDistance m) C → (∀ g : G, IsOfFinOrder g → g = 1) → OneEnded ev →
      ∀ a : G, Function.Injective (fun z : ℤ => a ^ z) → ThreeRelativeEnds m a →
        CyclicSplitting G

/-- The splitting result when every infinite cyclic subgroup has at most
two relative ends and one Schreier graph has a finite separating cut. -/
def SurfaceTypeAnnulusInput : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] {T : Type} {ev : T → G} (m : Marking ev) (C : ℕ),
    Rips.FourPoint (wordDistance m) C → (∀ g : G, IsOfFinOrder g → g = 1) → OneEnded ev →
      (∀ b : G, Function.Injective (fun z : ℤ => b ^ z) → ¬ ThreeRelativeEnds m b) →
      ∀ a : G, Function.Injective (fun z : ℤ => a ^ z) →
        (∃ S, FiniteCut (Schreier.graph m a) S) → CyclicSplitting G

/-- The two Scott–Swarup cases suffice for the annulus input of the
classification theorem. -/
theorem algebraic_annulus_of_multiband_and_surface_type
    (multiband : MultiBandAnnulusInput) (surface : SurfaceTypeAnnulusInput) : AlgebraicAnnulus := by
  intro G _ _ T ev m C hyp torsionFree oneEnded a infinite ends
  by_cases someThree : ∃ b : G, Function.Injective (fun z : ℤ => b ^ z) ∧ ThreeRelativeEnds m b
  · obtain ⟨b,bi,three⟩ := someThree
    exact multiband G m C hyp torsionFree oneEnded b bi three
  · let _ := Schreier.graphLocallyFinite m a
    exact surface G m C hyp torsionFree oneEnded
      (fun b bi three => someThree ⟨b,bi,three⟩) a infinite (finite_cut_of_nontrivial_end ends)

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.algebraic_annulus_of_multiband_and_surface_type
#print axioms WellNestedWordProblem.Classification.exists_cover_crossing_component
#print axioms WellNestedWordProblem.Classification.exists_finite_presentation_cover
#print axioms WellNestedWordProblem.Classification.exists_finite_presentation_universal_cyclic_cover
#print axioms WellNestedWordProblem.Classification.exists_four_point_universal_cyclic_cover
#print axioms WellNestedWordProblem.Classification.exists_compact_track_detecting_crossing
