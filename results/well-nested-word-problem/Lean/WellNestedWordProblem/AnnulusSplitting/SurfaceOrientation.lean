import WellNestedWordProblem.AnnulusSplitting.SurfaceTrack
import WellNestedWordProblem.AnnulusSplitting.TrackSides
import WNGeometrySchreierEndParity

/-! In the surface-type case, a cyclic subgroup with one relative end
and a positive power with two relative ends gives a track in the
regular cover whose sides are exchanged by the original generator. -/
namespace WellNestedWordProblem.Classification

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.AnnulusSplitting
open WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation WellNestedWordProblem.Geometry.RayBoundary
open WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology deckAction
local instance instDiscreteTopologyVertex_wNAnnulusSurfaceOrientation {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {G V T : Type} [Group G] [Fintype V] [DecidableEq V] {ev : T → G}
variable {K : AbstractSimplicialComplex V}

private theorem injective_positive_power {a : G} (live : Function.Injective (fun j : ℤ => a^j))
    {k : ℕ} (positive : 0 < k) : Function.Injective (fun j : ℤ => (a^k)^j) :=
  injective_zpow_iff_not_isOfFinOrder.mpr
    (fun finite => (injective_zpow_iff_not_isOfFinOrder.mp live) (finite.of_pow positive.ne'))

variable (m : Marking ev) (a : G)

/-- The parity law for relative ends in the surface-type case of the
annulus theorem. -/
theorem surface_type_nontrivial_end_power_iff_even
    (live : Function.Injective (fun j : ℤ => a^j))
    (noThree : ∀ b : G, Function.Injective (fun j : ℤ => b^j) → ¬ ThreeRelativeEnds m b)
    (one : ¬ Nontrivial (Schreier.graph m a).end)
    (somePower : ∃ k : ℕ, 0 < k ∧ Nontrivial (Schreier.graph m (a^k)).end)
    {d : ℕ} (positive : 0 < d) :
    Nontrivial (Schreier.graph m (a^d)).end ↔ Even d :=
  Schreier.nontrivial_end_positive_power_iff_even m a
    (fun _ pk ends => noThree _ (injective_positive_power live pk) ((threeRelativeEnds_iff m _).mpr ends))
    one somePower positive

/-- A compact essential track in the double cover lifts to a single
regular track. The original generator fixes its lift and exchanges
the two colours, including the geometrically interpolated sides. -/
theorem exists_surface_type_track_with_exchanged_sides (v : Voltage K G)
    [SimplyConnectedSpace (RegularCover v)]
    (oneEnded : OneEnded ev) (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ w : (baseGraph K).Walk b b, walkValue v w = ev t)
    (live : Function.Injective (fun j : ℤ => a^j))
    (noThree : ∀ g : G, Function.Injective (fun j : ℤ => g^j) → ¬ ThreeRelativeEnds m g)
    (one : ¬ Nontrivial (Schreier.graph m a).end)
    (somePower : ∃ k : ℕ, 0 < k ∧ Nontrivial (Schreier.graph m (a^k)).end) :
    ∃ (S : Set (V × Schreier.Vertex (a^2))) (C : (regularMidpointGraph v (a^2) S).ConnectedComponent),
      EssentialHalfLevel v (a^2) S ∧ FiniteCut (liftedGraph v (a^2)) S ∧
      (fun x : V × Schreier.Vertex (a^2) => (x.1, Schreier.powerDeck a (a^2) 2 rfl x.2)) ⁻¹' S = Sᶜ ∧
      (regularMidpointGraph v (a^2) S).Preconnected ∧
      IsPathConnected (regularTrack v (a^2) C) ∧
      (fun p : RegularCover v => a • p) ⁻¹' regularTrack v (a^2) C = regularTrack v (a^2) C ∧
      translateVertex a ⁻¹' regularCutSide v (a^2) S = (regularCutSide v (a^2) S)ᶜ ∧
      ∀ p : RegularCover v, height v 1 (regularCutSide v (a^2) S) (regularToCoset v 1 (a • p)) =
        1 - height v 1 (regularCutSide v (a^2) S) (regularToCoset v 1 p) := by
  let d := a^2
  let e := Schreier.powerDeck a d 2 rfl
  let f : Equiv.Perm (V × Schreier.Vertex d) := Equiv.prodCongr (Equiv.refl V) e
  let _ := graphLocallyFinite v d
  let _ := identityCover_simplyConnected v
  have liveD := injective_positive_power live (show (0 : ℕ) < 2 by decide)
  have few : ¬ ∃ j : Fin 3 → (Schreier.graph m d).end, Function.Injective j :=
    fun ends => noThree d liveD ((threeRelativeEnds_iff m d).mpr ends)
  have two : Nontrivial (Schreier.graph m d).end :=
    (surface_type_nontrivial_end_power_iff_even m a live noThree one somePower
      (show (0 : ℕ) < 2 by decide)).mpr ⟨1,rfl⟩
  obtain ⟨U,hU,swapU⟩ := Schreier.exists_swapped_double_cut m a live few one two
  have cutU := finiteCut_on_coset_coordinate v d m b hU
  have swappedU : f ⁻¹' (Prod.snd ⁻¹' U) = (Prod.snd ⁻¹' U)ᶜ := by
    ext x
    change e x.2 ∈ U ↔ x.2 ∉ U
    exact Set.ext_iff.mp swapU x.2
  have involutive (x : V × Schreier.Vertex d) : f (f x) = x :=
    Prod.ext rfl (Schreier.powerDeck_double_involutive a x.2)
  have adjacent {x y : V × Schreier.Vertex d} (h : (liftedGraph v d).Adj x y) :
      (liftedGraph v d).Adj (f x) (f y) :=
    ⟨h.1,(Schreier.powerDeck_rightTranslate (show d = a^2 from rfl) _ _).symm.trans (congrArg e h.2)⟩
  have joined := liftedGraph_preconnected v d m connected loops
  obtain ⟨S,cut,swap,inside,outside⟩ := exists_swapped_connected_cut joined f involutive
    (fun adj => adjacent adj) ⟨_,cutU,swappedU⟩
  have oneRegular := identityCover_subsingleton_end v m oneEnded connected loops
  have regular := regularMidpointGraph_preconnected_of_at_most_two_relative_ends v m d connected loops oneRegular
    (fun k positive => noThree _ (injective_positive_power liveD positive)) cut inside outside
  let π := identityGraphToCoset v d
  have translate (x : V × Schreier.Vertex (1 : G)) : π (translateVertex a x) = f (π x) := by
    obtain ⟨i,t⟩ := x
    induction t using Quotient.inductionOn
    rfl
  let A := regularCutSide v d S
  have flip : translateVertex a ⁻¹' A = Aᶜ := by
    ext x
    change π (translateVertex a x) ∈ S ↔ π x ∉ S
    rw [translate]
    exact Set.ext_iff.mp swap (π x)
  have reverseHeight (p : RegularCover v) :
      height v 1 A (regularToCoset v 1 (a • p)) = 1 - height v 1 A (regularToCoset v 1 p) := by
    rw [height_deck_preimage,flip,height_compl]
  obtain ⟨x,hx⟩ := cut.leftInfinite.nonempty
  obtain ⟨y,hy⟩ := cut.rightInfinite.nonempty
  obtain ⟨w⟩ := joined x y
  obtain ⟨⟨⟨u,z⟩,edge⟩,_,hu,hz⟩ := w.exists_boundary_dart S hx hy
  obtain ⟨u',hup⟩ := identityGraphToCoset_surjective v d u
  obtain ⟨z',edge',hzp⟩ := identityGraphToCoset_lift v d (hup.symm ▸ edge)
  have hu' : u' ∈ regularCutSide v d S := by
    change identityGraphToCoset v d u' ∈ S
    rwa [hup]
  have hz' : z' ∉ regularCutSide v d S := by
    change identityGraphToCoset v d z' ∉ S
    rw [hzp]
    exact hz
  let q : RegularCutEdge v d S := ⟨(u',z'),edge',hu',hz'⟩
  let C := (regularMidpointGraph v d S).connectedComponentMk q
  have boundary := crossingEdges_eq_of_preconnected regular C
  have shape := regularTrack_eq_preimage_halfLevel_of_component_crossingEdges v d boundary
  refine ⟨S,C,essentialHalfLevel_of_finiteCut v d S cut joined,cut,swap,regular,isPathConnected_regularTrack v d C,
    ?_,flip,reverseHeight⟩
  rw [shape]
  ext p
  change height v 1 A (regularToCoset v 1 (a • p)) = 1/2 ↔ height v 1 A (regularToCoset v 1 p) = 1/2
  rw [reverseHeight]
  constructor <;> intro h <;> linarith

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.surface_type_nontrivial_end_power_iff_even
#print axioms WellNestedWordProblem.Classification.exists_surface_type_track_with_exchanged_sides
