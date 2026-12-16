import WellNestedWordProblem.AnnulusSplitting.TrackSides
import WNGeometryCyclicSubdivision

/-! An orbit of a lifted midpoint track, whose translates are disjoint
or coincide, supplies compatible cut data for the cyclic tree action.
The finite frontier and infinitude needed for the action are measured
in the ordinary Schreier graph. -/
namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WNExternal.OpenAI.Polyhedron WellNestedWordProblem.GraphEnds
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.CyclicStabilizers WellNestedWordProblem.AnnulusSplitting.Presentation
attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology deckAction
local instance instDiscreteTopologyVertex_wNAnnulusTrackTree {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev) (a : G)

include m in
/-- A finite cut of the cyclic cover gives a cyclic splitting if the
translates of its lift are compatible. -/
theorem cyclicSplitting_of_compatible_regularCut_translates
    (baseConnected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ w : (baseGraph K).Walk b b, walkValue v w = ev t)
    (live : Function.Injective (fun z : ℤ => a^z)) (torsionFree : ∀ g : G, IsOfFinOrder g → g = 1)
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (compatible : ∀ g : G, let U := regularCutSide v a S; Compatible U (translateVertex g ⁻¹' U)) :
    CyclicSplitting G := by
  classical
  let U := regularCutSide v a S
  let B := (fun s : Geometry.Schreier.Vertex a => (b,s)) ⁻¹' S
  let f (x : G) := decide (Geometry.Schreier.vertex a x ∈ B)
  let lift (x : G) := (b,Geometry.Schreier.vertex (1 : G) x)
  have color (x : G) : f x = true ↔ lift x ∈ U := by
    change decide (Geometry.Schreier.vertex a x ∈ B) = true ↔ Geometry.Schreier.vertex a x ∈ B
    exact decide_eq_true_iff
  have translate (g x : G) : lift (g*x) = translateVertex g (lift x) := rfl
  have raw (g h : G) : Compatible {x : G | f (g*x) = true} {x : G | f (h*x) = true} := by
    have pulled := Geometry.CyclicWallTree.comp_preimage (compatible (h*g⁻¹)) (fun x => lift (g*x))
    have first : {x : G | f (g*x) = true} = (fun x => lift (g*x)) ⁻¹' U :=
      Set.ext (fun x => color (g*x))
    have second : {x : G | f (h*x) = true} = (fun x => lift (g*x)) ⁻¹' (translateVertex (h*g⁻¹) ⁻¹' U) := by
      ext x
      change f (h*x) = true ↔ translateVertex (h*g⁻¹) (lift (g*x)) ∈ U
      rw [color,← translate]
      simp only [mul_assoc,inv_mul_cancel_left]
    rwa [← first,← second] at pulled
  have almost := (Geometry.Schreier.finite_cut_iff_almost_invariant m a B).mp
    (finiteCut_on_base_fiber v a m baseConnected loops cut)
  have invariant (k : ℤ) (x : G) :
      f ((letI := Geometry.Electric.Combing.toGroup G; a^k)*x) = f x := by
    have same : Geometry.Schreier.vertex a x = Geometry.Schreier.vertex a ((letI := Geometry.Electric.Combing.toGroup G; a^k)*x) :=
      (Geometry.Schreier.same_coset a _ _).mpr ⟨k,rfl⟩
    exact congrArg (fun u => decide (u ∈ B)) same.symm
  have small (x : G) :
      {u : Geometry.Schreier.Vertex a | Geometry.CyclicWallTree.flip f (Geometry.Schreier.normal m a u) x = true}.Finite := by
    apply (almost.finiteDiscrepancy x).subset
    intro u h
    change ¬ (u ∈ B ↔ Geometry.Schreier.rightTranslate a x u ∈ B)
    intro same
    have base : f (Geometry.Schreier.normal m a u) = decide (u ∈ B) := by
      simp only [f,Geometry.Schreier.normal_coset]
    have moved : f (Geometry.Schreier.normal m a u*x) = decide (Geometry.Schreier.rightTranslate a x u ∈ B) := by
      simp only [f,← Geometry.Schreier.rightTranslate_vertex,Geometry.Schreier.normal_coset]
    have constant : f (Geometry.Schreier.normal m a u*x) = f (Geometry.Schreier.normal m a u) := by
      rw [base,moved]
      by_cases hu : u ∈ B
      · simp [hu,same.mp hu]
      · simp [hu,mt same.mpr hu]
    change Geometry.CyclicWallTree.flip f (Geometry.Schreier.normal m a u) x = true at h
    simp [Geometry.CyclicWallTree.flip,constant] at h
  have rich (F : Finset (Geometry.Schreier.Vertex a)) (value : Bool) :
      ∃ x : G, Geometry.Schreier.vertex a x ∉ F ∧ f x = value := by
    cases value
    · obtain ⟨u,hu,out⟩ := (almost.rightInfinite.sdiff F.finite_toSet).nonempty
      obtain ⟨x,rfl⟩ := Quotient.exists_rep u
      exact ⟨x,out,decide_eq_false hu⟩
    · obtain ⟨u,hu,out⟩ := (almost.leftInfinite.sdiff F.finite_toSet).nonempty
      obtain ⟨x,rfl⟩ := Quotient.exists_rep u
      exact ⟨x,out,decide_eq_true hu⟩
  have groups : Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have injective : (letI := Geometry.Electric.Combing.toGroup G; Function.Injective (fun z : ℤ => a^z)) :=
    (congrArg (fun P : Group G => letI := P; Function.Injective (fun z : ℤ => a^z)) groups).mpr live
  have tf : (letI := Geometry.Electric.Combing.toGroup G; ∀ g : G, IsOfFinOrder g → g = 1) :=
    (congrArg (fun P : Group G => letI := P; ∀ g : G, IsOfFinOrder g → g = 1) groups).mpr torsionFree
  exact subdivide_cyclic (action_of_cut m injective f invariant raw small rich) tf

include m in
/-- A regular track with disjoint or coincident translates gives a cyclic
splitting, provided that its midpoint graph is connected and the
compact quotient has two infinite sides. -/
theorem cyclicSplitting_of_regular_track_translates
    (baseConnected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ w : (baseGraph K).Walk b b, walkValue v w = ev t)
    (live : Function.Injective (fun z : ℤ => a^z)) (torsionFree : ∀ g : G, IsOfFinOrder g → g = 1)
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (joined : (regularMidpointGraph v a S).Preconnected) (C : (regularMidpointGraph v a S).ConnectedComponent)
    (orbit : ∀ g : G, let A := (fun p : RegularCover v => g • p) ⁻¹' regularTrack v a C
      Disjoint (regularTrack v a C) A ∨ A = regularTrack v a C) :
    CyclicSplitting G := by
  let U := regularCutSide v a S
  have connected := liftedGraph_preconnected v 1 m baseConnected loops
  have edges : crossingEdges (liftedGraph v 1) U = componentCrossingEdges C :=
    crossingEdges_eq_of_preconnected joined C
  obtain ⟨inside,outside⟩ := preconnected_sides_of_component_crossingEdges connected C edges
  apply cyclicSplitting_of_compatible_regularCut_translates v m a baseConnected loops live torsionFree cut
  intro g
  rcases orbit g with apart | equal
  · exact compatible_of_disjoint_regular_track_translate v a edges inside outside g apart
  · rcases translateVertex_eq_or_compl_of_equal_regular_tracks v a connected edges g equal with same | swap
    · exact Or.inr (Or.inl same.symm.subset)
    · change Disjoint U (translateVertex g ⁻¹' U) ∨ _
      rw [swap]
      exact Or.inl (Set.disjoint_left.mpr (fun _ hx hn => hn hx))

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cyclicSplitting_of_compatible_regularCut_translates
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cyclicSplitting_of_regular_track_translates
