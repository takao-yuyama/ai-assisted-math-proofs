import WellNestedWordProblem.AnnulusSplitting.FiniteCornerUncrossing
import WellNestedWordProblem.AnnulusSplitting.RegularCutStationarity

/-! At a common endpoint the intersection cut uses the larger of the
two first variations. In a finite difference region this would make
the first variation of the length-preserving replacement positive. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFiniteCornerContact {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G)

local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "Graph" => liftedGraph v (1 : G)
local notation "Edge" => (Vertex × Vertex)
local notation "Face" => CoverCell v (1 : G) 3

omit [Fintype V] in
theorem CutFaceAgreement.variation_eq {C D : Set Vertex}
    {p : CutEdge v 1 C → EdgePosition} {q : CutEdge v 1 D → EdgePosition}
    {f : Face} (same : CutFaceAgreement v 1 C p q f) {e : CutEdge v 1 C} {d : CutEdge v 1 D}
    (edge : e.val = d.val) (s : ℝ) :
    cutFaceVariation v 1 p e f s = cutFaceVariation v 1 q d f s := by
  have paths : (fun t : ℝ => cutFaceLength v 1 C (moveCutEndpoint v 1 p e t) f) =
      (fun t : ℝ => cutFaceLength v 1 D (moveCutEndpoint v 1 q d t) f) :=
    funext fun t => CutFaceAgreement.length_eq v 1 C (CutFaceAgreement.move_endpoint v 1 same edge t)
  unfold cutFaceVariation
  rw [paths]

/-- A selected face in a finite difference region cannot have a strict
increase from the first cut's variation to the second's at a shared
endpoint. -/
theorem LocallyShortestRegularCut.not_strict_contact_in_finite_corner
    {A B : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (pA : CutEdge v 1 A → EdgePosition) (pB : CutEdge v 1 B → EdgePosition)
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {F C : Set Vertex} {L : Set Edge} {faces : Set Face} (finite : F.Finite)
    (vertexSupport : C ⊆ F) (edgeSupport : L ⊆ touchingEdges Graph F) (subset : C ⊆ A \ B)
    (closed : ∀ ⦃x y : Vertex⦄, x ∈ C → (liftedGraph v (1 : G)).Adj x y → y ∈ A \ B → y ∈ C)
    (whichVertices : ∀ (f : Face) (i : f.base.val),
      liftedCellVertex v 1 f i ∈ C ↔ f ∈ faces ∧ liftedCellVertex v 1 f i ∈ A \ B)
    (sort_on_face : ∀ f ∈ faces, ∀ (e : CutEdge v 1 A) (d : CutEdge v 1 B),
      e.val = d.val → (cutEdgeCell v 1 A e).Incidence f → pB d < pA e → e.val ∈ L)
    (keep_off_faces : ∀ f ∉ faces, ∀ i j : f.base.val,
      (liftedCellVertex v 1 f i,liftedCellVertex v 1 f j) ∉ L)
    {eA : CutEdge v 1 A} {eB : CutEdge v 1 B} (agrees : cutEdgesCoincide v 1 pA pB eA eB)
    (touched : eA.val ∈ touchingEdges Graph F) {f : Face} (inRegion : f ∈ faces)
    (incident : (cutEdgeCell v 1 A eA).Incidence f) :
    ¬ cutFaceVariation v 1 pA eA f (sideCoordinate (pA eA)) <
      cutFaceVariation v 1 pB eB f (sideCoordinate (pA eA)) := by
  classical
  intro strict
  have comparison := LocallyShortestRegularCut.compare_finite_corner v pA pB minA minB finite
    vertexSupport edgeSupport subset closed whichVertices sort_on_face keep_off_faces
  obtain ⟨q,replacement⟩ := comparison.1
  have crossesB : eA.val ∈ crossingEdges Graph B := agrees.1.symm ▸ eB.property
  let eQ : CutEdge v 1 (A \ C) :=
    ⟨eA.val,eA.property.1,⟨eA.property.2.1,fun h => (subset h).2 crossesB.2.1⟩,fun h => eA.property.2.2 h.1⟩
  let eI : CutEdge v 1 (A ∩ B) :=
    ⟨eA.val,eA.property.1,⟨eA.property.2.1,crossesB.2.1⟩,fun h => eA.property.2.2 h.1⟩
  let pI := intersectionPositions pA pB
  let s := sideCoordinate (pA eA)
  let facesAtEdge := regularCutEdgeFaces v eA
  let DA := fun g => cutFaceVariation v 1 pA eA g s
  let DB := fun g => cutFaceVariation v 1 pB eB g s
  let DQ := fun g => cutFaceVariation v 1 q eQ g s
  have kept_intersection : pI eI = pA eA := by
    have eq := mergeCutPositions_both pA pB min crossingEdges_inter_subset eI eA.property crossesB
    change pI eI = min (pA eA) (pB ⟨eA.val,crossesB⟩) at eq
    rw [congrArg pB (Subtype.ext agrees.1 : (⟨eA.val,crossesB⟩ : CutEdge v 1 B) = eB),
      ← agrees.2,min_self] at eq
    exact eq
  have kept : q eQ = pA eA := by
    obtain ⟨i,j,hi,hj⟩ := (cutEdgeCell_incident_iff v 1 A).mp incident
    let same := replacement.onFaces f inRegion
    have iQ : liftedCellVertex v 1 f i ∈ A \ C := hi.symm ▸ eQ.property.2.1
    have jQ : liftedCellVertex v 1 f j ∉ A \ C := hj.symm ▸ eQ.property.2.2
    have eqQ : faceCrossingEdge v 1 (A \ C) iQ jQ = eQ := Subtype.ext (Prod.ext hi hj)
    have eqI : faceCrossingEdge v 1 (A ∩ B) ((same.colors i).mp iQ) (mt (same.colors j).mpr jQ) = eI :=
      Subtype.ext (Prod.ext hi hj)
    have pos := same.positions iQ jQ
    rw [eqQ,eqI] at pos
    exact pos.trans kept_intersection
  have zeroA : ∑ g ∈ facesAtEdge, DA g = 0 := LocallyShortestRegularCut.stationary_at_edge v minA eA
  have zeroQ : ∑ g ∈ facesAtEdge, DQ g = 0 := by
    have zero := LocallyShortestRegularCut.stationary_at_replacement_edge v minA finite q
      replacement.sameColors replacement.samePositions replacement.sameWeight replacement.sameLength eQ touched
    rw [regularCutEdgeFaces_congr v eQ eA rfl,kept] at zero
    exact zero
  have selected (g : Face) (h : g ∈ faces) (inc : (cutEdgeCell v 1 A eA).Incidence g) :
      DQ g = max (DA g) (DB g) := by
    have compare := CutFaceAgreement.variation_eq v (replacement.onFaces g h) (e := eQ) (d := eI) rfl s
    obtain ⟨i,j,hi,hj⟩ := (cutEdgeCell_incident_iff v 1 A).mp inc
    have iA := hi.symm ▸ eA.property.2.1
    have iB := hi.symm ▸ crossesB.2.1
    have jA := hj.symm ▸ eA.property.2.2
    have jB := hj.symm ▸ crossesB.2.2
    have different : i ≠ j := fun eq => jA (eq ▸ iA)
    obtain ⟨k,ik,jk⟩ := exists_third_vertex v 1 g different
    have eqA : faceCrossingEdge v 1 A iA jA = eA := Subtype.ext (Prod.ext hi hj)
    have eqB : faceCrossingEdge v 1 B iB jB = eB := Subtype.ext ((Prod.ext hi hj).trans agrees.1)
    have eqI : faceCrossingEdge v 1 (A ∩ B) (And.intro iA iB) (fun h => jA h.1) = eI :=
      Subtype.ext (Prod.ext hi hj)
    have inter := (cutFaceVariation_shared_edge_comparison v 1 pA pB iA iB jA jB ik jk s).1
    rw [eqA,eqB,eqI] at inter
    exact compare.trans inter
  have greater (g : Face) (hg : g ∈ facesAtEdge) : DA g ≤ DQ g := by
    by_cases region : g ∈ faces
    · have inc := (mem_regularCutEdgeFaces_iff v eA g).mp hg
      rw [selected g region inc]
      exact le_max_left _ _
    · exact (CutFaceAgreement.variation_eq v (replacement.offFaces g region) (e := eQ) (d := eA) rfl s).ge
  have strictAtF : DA f < DQ f := by
    change DA f < DB f at strict
    rw [selected f inRegion incident,max_eq_right strict.le]
    exact strict
  have sums := Finset.sum_lt_sum greater
    ⟨f,(mem_regularCutEdgeFaces_iff v eA f).mpr incident,strictAtF⟩
  rw [zeroA,zeroQ] at sums
  exact (lt_irrefl _ sums)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.not_strict_contact_in_finite_corner
