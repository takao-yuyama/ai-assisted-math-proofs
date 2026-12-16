import WellNestedWordProblem.AnnulusSplitting.LocalCutMinimum
import WellNestedWordProblem.AnnulusSplitting.CutStationarity
import WellNestedWordProblem.AnnulusSplitting.CutContact

/-! First variation at a locally shortest cut in the regular cover.
Moving one endpoint needs only the finitely many incident triangles. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusRegularCutStationarity {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) {A B : Set (V × Geometry.Schreier.Vertex (1 : G))}

/-- The faces incident to a crossed edge in the regular cover. -/
def regularCutEdgeFaces (e : CutEdge v 1 A) : Finset (CoverCell v (1 : G) 3) := by
  classical
  exact (touchingFaces_finite v 1 (Set.finite_singleton e.val.1)).toFinset.filter
    ((cutEdgeCell v 1 A e).Incidence ·)

theorem mem_regularCutEdgeFaces_iff (e : CutEdge v 1 A) (f : CoverCell v (1 : G) 3) :
    f ∈ regularCutEdgeFaces v e ↔ (cutEdgeCell v 1 A e).Incidence f := by
  classical
  rw [regularCutEdgeFaces,Finset.mem_filter,Set.Finite.mem_toFinset]
  exact ⟨And.right,fun inc => ⟨⟨e.val.1,rfl,inc.hasVertex (cutEdgeEnds v 1 A e).1⟩,inc⟩⟩

theorem regularCutEdgeFaces_congr (e : CutEdge v 1 A) (d : CutEdge v 1 B) (same : e.val = d.val) :
    regularCutEdgeFaces v e = regularCutEdgeFaces v d := by
  have base : (cutEdgeCell v 1 A e).base = (cutEdgeCell v 1 B d).base := by
    apply Subtype.ext
    rw [cutEdgeCell_vertices,cutEdgeCell_vertices,same]
  have left := (cutEdgeEnds v 1 A e).1
  have right : (cutEdgeCell v 1 B d).HasVertex e.val.1 := by
    rw [same]
    exact (cutEdgeEnds v 1 B d).1
  have cell := LiftedCell.eq_of_base_and_sheet base left.member right.member (left.sheet.trans right.sheet.symm)
  ext f
  rw [mem_regularCutEdgeFaces_iff,mem_regularCutEdgeFaces_iff,cell]

/-- After a finite replacement of equal weight and length, varying any
endpoint on an edge touched by the replacement still has zero first
variation. -/
theorem LocallyShortestRegularCut.stationary_at_replacement_edge {p : CutEdge v 1 A → EdgePosition}
    (minimum : LocallyShortestRegularCut v A p) {F : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (finite : F.Finite) (q : CutEdge v 1 B → EdgePosition)
    (colours : ∀ x ∉ F, x ∈ A ↔ x ∈ B)
    (unchanged : ∀ (d : CutEdge v 1 A) (d' : CutEdge v 1 B), d.val = d'.val →
      d.val ∉ touchingEdges (liftedGraph v (1 : G)) F → p d = q d')
    (weight : localCutWeight (liftedGraph v (1 : G)) F A = localCutWeight (liftedGraph v (1 : G)) F B)
    (length : localCutLength v 1 finite p = localCutLength v 1 finite q)
    (e : CutEdge v 1 B) (touched : e.val ∈ touchingEdges (liftedGraph v (1 : G)) F) :
    ∑ f ∈ regularCutEdgeFaces v e, cutFaceVariation v 1 q e f (sideCoordinate (q e)) = 0 := by
  classical
  let arclength := sideCoordinate (q e)
  let variation (t : ℝ) := localCutLength v 1 finite (moveCutEndpoint v 1 q e t)
  have localMin : IsLocalMin variation arclength := Filter.Eventually.of_forall fun t => by
    change localCutLength v 1 finite (moveCutEndpoint v 1 q e arclength) ≤ _
    rw [moveCutEndpoint_at_original,← length]
    have keep (d : CutEdge v 1 A) (d' : CutEdge v 1 B) (equal : d.val = d'.val)
        (off : d.val ∉ touchingEdges (liftedGraph v (1 : G)) F) : p d = moveCutEndpoint v 1 q e t d' := by
      have ne : d' ≠ e := by
        intro same
        apply off
        rw [equal,same]
        exact touched
      rw [moveCutEndpoint_off v 1 q ne]
      exact unchanged d d' equal off
    exact (minimum F finite B (moveCutEndpoint v 1 q e t) colours keep).2 weight
  have zero := localMin.deriv_eq_zero
  let faces := (touchingFaces_finite v (1 : G) finite).toFinset
  have edgeFaces : regularCutEdgeFaces v e = faces.filter ((cutEdgeCell v 1 B e).Incidence ·) := by
    ext f
    rw [mem_regularCutEdgeFaces_iff v e f,Finset.mem_filter]
    refine ⟨fun incident => ⟨?_,incident⟩,And.right⟩
    apply (touchingFaces_finite v (1 : G) finite).mem_toFinset.mpr
    rcases touched.2 with left | right
    · exact ⟨e.val.1,left,incident.hasVertex (cutEdgeEnds v 1 B e).1⟩
    · exact ⟨e.val.2,right,incident.hasVertex (cutEdgeEnds v 1 B e).2⟩
  change deriv (fun t => ∑ f ∈ faces, cutFaceLength v 1 B (moveCutEndpoint v 1 q e t) f) arclength = 0 at zero
  rw [deriv_fun_sum (fun f _ => cutFaceLength_differentiable_moveCutEndpoint v 1 q e f arclength)] at zero
  rw [edgeFaces,Finset.sum_filter]
  convert zero using 1
  apply Finset.sum_congr rfl
  intro f _
  split_ifs with inc
  · rfl
  · rw [cutFaceLength_moveCutEndpoint_of_not_incident v 1 q e f inc,deriv_const]

/-- The sum of length derivatives at a crossed edge of a locally
shortest positioned cut in the regular cover vanishes. -/
theorem LocallyShortestRegularCut.stationary_at_edge {p : CutEdge v 1 A → EdgePosition}
    (minimum : LocallyShortestRegularCut v A p) (e : CutEdge v 1 A) :
    ∑ f ∈ regularCutEdgeFaces v e, deriv (fun t => cutFaceLength v 1 A (moveCutEndpoint v 1 p e t) f)
      (sideCoordinate (p e)) = 0 :=
  LocallyShortestRegularCut.stationary_at_replacement_edge v minimum (Set.finite_singleton e.val.1) p
    (fun _ _ => Iff.rfl) (fun _ _ eq _ => congrArg p (Subtype.ext eq)) rfl rfl e
    ⟨e.property.1,Or.inl rfl⟩

/-- If two locally shortest cuts share an endpoint and their arcs in an
incident triangle differ, the two variations occur in opposite strict
orders among the incident triangles. -/
theorem LocallyShortestRegularCut.opposite_variations_at_common_endpoint
    {p : CutEdge v 1 A → EdgePosition} {q : CutEdge v 1 B → EdgePosition}
    (minimumA : LocallyShortestRegularCut v A p) (minimumB : LocallyShortestRegularCut v B q)
    {eA : CutEdge v 1 A} {eB : CutEdge v 1 B} (agrees : cutEdgesCoincide v 1 p q eA eB)
    {f : CoverCell v (1 : G) 3} (incident : (cutEdgeCell v 1 A eA).Incidence f)
    (different : ¬ ∃ (dA : CutEdge v 1 A) (dB : CutEdge v 1 B),
      (cutEdgeCell v 1 A dA).Incidence f ∧ (cutEdgeCell v 1 B dB).Incidence f ∧
      dA ≠ eA ∧ dB ≠ eB ∧ cutEdgesCoincide v 1 p q dA dB) :
    let arclength := sideCoordinate (p eA)
    let faces := regularCutEdgeFaces v eA
    let variationA := fun g => cutFaceVariation v 1 p eA g arclength
    let variationB := fun g => cutFaceVariation v 1 q eB g arclength
    (∃ g ∈ faces, variationA g < variationB g) ∧ (∃ g ∈ faces, variationB g < variationA g) := by
  dsimp only
  let arclength := sideCoordinate (p eA)
  let faces := regularCutEdgeFaces v eA
  let DA := fun g => cutFaceVariation v 1 p eA g arclength
  let DB := fun g => cutFaceVariation v 1 q eB g arclength
  have zeroA : ∑ g ∈ faces, DA g = 0 := LocallyShortestRegularCut.stationary_at_edge v minimumA eA
  have zeroB : ∑ g ∈ faces, DB g = 0 := by
    have zero := LocallyShortestRegularCut.stationary_at_edge v minimumB eB
    rw [← regularCutEdgeFaces_congr v eA eB agrees.1,← agrees.2] at zero
    exact zero
  have unequal : DA f ≠ DB f := by
    intro same
    apply different
    have eB_in : eA.val ∈ crossingEdges (liftedGraph v (1 : G)) B := agrees.1.symm ▸ eB.property
    obtain ⟨i,j,hi,hj⟩ := (cutEdgeCell_incident_iff v 1 A).mp incident
    have iA := hi.symm ▸ eA.property.2.1
    have iB := hi.symm ▸ eB_in.2.1
    have jA := hj.symm ▸ eA.property.2.2
    have jB := hj.symm ▸ eB_in.2.2
    have distinct : i ≠ j := fun eq => jA (eq ▸ iA)
    obtain ⟨k,ik,jk⟩ := exists_third_vertex v 1 f distinct
    have edgeA : faceCrossingEdge v 1 A iA jA = eA := Subtype.ext (Prod.ext hi hj)
    have edgeB : faceCrossingEdge v 1 B iB jB = eB := Subtype.ext ((Prod.ext hi hj).trans agrees.1)
    have compare := (cutFaceVariation_shared_edge_comparison v 1 p q iA iB jA jB ik jk arclength).2
    rw [edgeA,edgeB] at compare
    exact compare same
  have member : f ∈ faces := (mem_regularCutEdgeFaces_iff v eA f).mpr incident
  change (∃ g ∈ faces, DA g < DB g) ∧ (∃ g ∈ faces, DB g < DA g)
  constructor
  · by_contra no
    have order (g) (hg : g ∈ faces) : DB g ≤ DA g := le_of_not_gt (fun h => no ⟨g,hg,h⟩)
    have smaller := Finset.sum_lt_sum order ⟨f,member,lt_of_le_of_ne (order f member) unequal.symm⟩
    rw [zeroB,zeroA] at smaller
    exact (lt_irrefl _ smaller)
  · by_contra no
    have order (g) (hg : g ∈ faces) : DA g ≤ DB g := le_of_not_gt (fun h => no ⟨g,hg,h⟩)
    have smaller := Finset.sum_lt_sum order ⟨f,member,lt_of_le_of_ne (order f member) unequal⟩
    rw [zeroA,zeroB] at smaller
    exact (lt_irrefl _ smaller)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.stationary_at_edge
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.stationary_at_replacement_edge
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.opposite_variations_at_common_endpoint
