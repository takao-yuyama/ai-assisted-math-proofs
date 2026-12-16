import WellNestedWordProblem.AnnulusSplitting.CutDifferenceCompact
import WellNestedWordProblem.AnnulusSplitting.PeriodicOverlap
import WellNestedWordProblem.AnnulusSplitting.LocalCutOrientation

/-! With finite common frontier, an infinite incidence component in
the region between two positioned cuts forces infinitely many vertices
in their difference. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusInfiniteCorner {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) {A B : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (pA : CutEdge v 1 A → EdgePosition) (pB : CutEdge v 1 B → EdgePosition)

local notation "D" => liftedGraph v (1 : G)
local notation "H" => cutDifferenceGraph v pA pB
local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))

omit [Fintype V] in
private theorem sharedEdge_first_mem_frontier {e : CutEdge v 1 A}
    (span : spansCutDifference v pA pB e) : e.val.1 ∈ frontier D A ∩ frontier D B := by
  obtain ⟨d,same,_⟩ := span
  refine ⟨⟨e.val.2,e.property.1,fun both => e.property.2.2 (both.mp e.property.2.1)⟩,?_⟩
  rw [show e.val.1 = d.val.1 from congrArg Prod.fst same]
  exact ⟨d.val.2,d.property.1,fun both => d.property.2.2 (both.mp d.property.2.1)⟩

/-- The infinite part of an incidence component cannot be made up only
of intervals on finitely many common crossed edges and their triangles. -/
theorem infinite_corner_of_infinite_cutDifference_component
    (finite : (frontier D A ∩ frontier D B).Finite) {C : (H).ConnectedComponent}
    (infinite : C.supp.Infinite) : (A \ B).Infinite := by
  intro small
  let F := (A \ B) ∪ (frontier D A ∩ frontier D B)
  let lift (x : Vertex) := (fiberAtVertex v (1 : G) x.1 x.2).val
  have compact : IsCompact (lift '' F) := ((small.union finite).image lift).isCompact
  have touches (c : CutDifferenceCell v pA pB) (hc : c ∈ C.supp) : ∃ x ∈ F, x ∈ c.vertices v pA pB := by
    cases c with
    | vertex x hx => exact ⟨x,Or.inl hx,rfl⟩
    | edge e span => exact ⟨e.val.1,Or.inr (sharedEdge_first_mem_frontier v pA pB span),Or.inl rfl⟩
    | triangle f =>
      obtain ⟨d,hd,other⟩ := infinite.exists_notMem_finite (finite_singleton (.triangle f))
      have same := ((C.mem_supp_iff _).mp hc).trans ((C.mem_supp_iff _).mp hd).symm
      obtain ⟨walk⟩ := ConnectedComponent.eq.mp same
      obtain ⟨c,adj⟩ : ∃ c, (H).Adj (.triangle f) c := by
        cases walk with
        | nil => exact (other rfl).elim
        | cons adj _ => exact ⟨_,adj⟩
      cases c with
      | vertex x hx =>
        have atFace : f.HasVertex x := adj
        exact ⟨x,Or.inl hx,⟨⟨x.1,atFace.member⟩,Prod.ext rfl atFace.sheet⟩⟩
      | edge e span =>
        have atFace := (show (cutEdgeCell v 1 A e).Incidence f from adj).hasVertex (cutEdgeEnds v 1 A e).1
        exact ⟨e.val.1,Or.inr (sharedEdge_first_mem_frontier v pA pB span),
          ⟨⟨e.val.1.1,atFace.member⟩,Prod.ext rfl atFace.sheet⟩⟩
      | triangle _ => exact False.elim adj
  apply infinite ((finite_cutDifferenceCells_meeting_compact v pA pB compact).subset ?_)
  intro c hc
  obtain ⟨x,hx,inCell⟩ := touches c hc
  refine ⟨lift x,mem_image_of_mem lift hx,fun z active => ?_⟩
  rw [activeVertex_at_liftedVertex v 1 active]
  exact inCell

/-- A transverse crossing of locally shortest cuts with finite common
frontier forces infinitely many vertices in the selected corner. -/
theorem LocallyShortestRegularCut.infinite_corner_of_transverse_crossing
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    (finite : (frontier D A ∩ frontier D B).Finite) {f : CoverCell v (1 : G) 3}
    (cross : cutFaceChordsCross v 1 pA pB f) : (A \ B).Infinite :=
  infinite_corner_of_infinite_cutDifference_component v pA pB finite
    (LocallyShortestRegularCut.infinite_cutDifference_component v pA pB minA minB cross)

omit [Fintype V] in
private theorem frontier_complement (S : Set Vertex) : frontier D Sᶜ = frontier D S := by
  classical
  ext u
  change (∃ w, (D).Adj u w ∧ ¬ (¬ u ∈ S ↔ ¬ w ∈ S)) ↔
    (∃ w, (D).Adj u w ∧ ¬ (u ∈ S ↔ w ∈ S))
  simp only [not_iff_not]

/-- A transverse crossing and a finite common frontier force all four
vertex corners of the two locally shortest cuts to be infinite. -/
theorem LocallyShortestRegularCut.infinite_corners_of_transverse_crossing
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    (finite : (frontier D A ∩ frontier D B).Finite) {f : CoverCell v (1 : G) 3}
    (cross : cutFaceChordsCross v 1 pA pB f) :
    (A ∩ B).Infinite ∧ (A \ B).Infinite ∧ (B \ A).Infinite ∧ (Aᶜ ∩ Bᶜ).Infinite := by
  have swapped := cutFaceChordsCross_symm v 1 cross
  have flipRight := (cutFaceChordsCross_complement_right v 1 pA pB f).mpr cross
  have flipLeft := cutFaceChordsCross_symm v 1 ((cutFaceChordsCross_complement_right v 1 pB pA f).mpr swapped)
  have inside := LocallyShortestRegularCut.infinite_corner_of_transverse_crossing v _ _ minA
    minB.complement (by rwa [frontier_complement]) flipRight
  have outside := LocallyShortestRegularCut.infinite_corner_of_transverse_crossing v _ _ minA.complement
    minB (by rwa [frontier_complement]) flipLeft
  refine ⟨?_,LocallyShortestRegularCut.infinite_corner_of_transverse_crossing v _ _ minA minB finite cross,
    LocallyShortestRegularCut.infinite_corner_of_transverse_crossing v _ _ minB minA (by rwa [inter_comm]) swapped,?_⟩
  · rwa [sdiff_compl] at inside
  · exact outside

/-- The four infinite corners criterion for two lifts whose periods
have no common nonidentity power. -/
theorem infinite_regularCutCorners_of_transverse_crossing (a b : G)
    (trivial : ∀ m n : ℤ, a ^ m = b ^ n → a ^ m = 1)
    {S : Set (V × Geometry.Schreier.Vertex a)} {U : Set (V × Geometry.Schreier.Vertex b)}
    (left : FiniteCut (liftedGraph v a) S) (right : FiniteCut (liftedGraph v b) U)
    (p : RegularCutEdge v a S → EdgePosition) (q : RegularCutEdge v b U → EdgePosition)
    (minA : LocallyShortestRegularCut v (regularCutSide v a S) p)
    (minB : LocallyShortestRegularCut v (regularCutSide v b U) q) {f : CoverCell v (1 : G) 3}
    (cross : cutFaceChordsCross v 1 p q f) :
    let X := regularCutSide v a S
    let Y := regularCutSide v b U
    (X ∩ Y).Infinite ∧ (X \ Y).Infinite ∧ (Y \ X).Infinite ∧ (Xᶜ ∩ Yᶜ).Infinite :=
  LocallyShortestRegularCut.infinite_corners_of_transverse_crossing v p q minA minB
    (finite_frontier_inter_regularCutSides v a b trivial left right) cross

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.infinite_corner_of_transverse_crossing
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.infinite_regularCutCorners_of_transverse_crossing
