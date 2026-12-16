import WellNestedWordProblem.AnnulusSplitting.MinimizerCutLength

/-! Reorient a shortest cut towards the same end without changing
its arc endpoints or length. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusAlignShortestCuts {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

abbrev flipCutEdge (S : Set (V × Geometry.Schreier.Vertex a)) : CutEdge v a Sᶜ ≃ CutEdge v a S :=
  complementCrossingEquiv (liftedGraph v a) S

theorem cutEdgeCell_complement (e : CutEdge v a Sᶜ) :
    cutEdgeCell v a Sᶜ e = cutEdgeCell v a S (flipCutEdge v a S e) := by
  let r := flipCutEdge v a S e
  have base : (cutEdgeCell v a Sᶜ e).base = (cutEdgeCell v a S r).base := by
    apply Subtype.ext
    rw [cutEdgeCell_vertices,cutEdgeCell_vertices]
    exact Finset.pair_comm _ _
  have x := (cutEdgeEnds v a Sᶜ e).1
  have y : (cutEdgeCell v a S r).HasVertex e.val.1 := (cutEdgeEnds v a S r).2
  exact LiftedCell.eq_of_base_and_sheet base x.member y.member (x.sheet.trans y.sheet.symm)

theorem cutCoordinate_complement (e : CutEdge v a Sᶜ) (p : EdgePosition) :
    cutCoordinate v a e (DirectedSide.reversePosition p) =
      cutCoordinate v a (flipCutEdge v a S e) p := by
  classical
  let E := (cutEdgeCell v a Sᶜ e).base
  have endpoints : E.val = {e.val.1.1,e.val.2.1} := cutEdgeCell_vertices v a Sᶜ e
  have possible := (congrArg (fun t : Finset V => (edgeFirst E).val ∈ t) endpoints).mp
    (edgeFirst E).property
  rw [Finset.mem_insert,Finset.mem_singleton] at possible
  have different : e.val.1.1 ≠ e.val.2.1 := e.property.1.1.1
  unfold cutCoordinate
  rw [← cutEdgeCell_complement v a e]
  change (if (edgeFirst E).val = e.val.1.1 then DirectedSide.reversePosition p
    else DirectedSide.reversePosition (DirectedSide.reversePosition p)) =
    if (edgeFirst E).val = e.val.2.1 then p else DirectedSide.reversePosition p
  rcases possible with h | h
  · simp [h,different]
  · simp [h,different.symm]

private abbrev flipCutGerm (S : Set (V × Geometry.Schreier.Vertex a)) : CutGerm v a Sᶜ ≃ CutGerm v a S where
  toFun g := by
    refine ⟨(flipCutEdge v a S g.vertex,g.face),?_⟩
    change (cutEdgeCell v a S (flipCutEdge v a S g.vertex)).Incidence g.face
    rw [← cutEdgeCell_complement v a g.vertex]
    exact g.property
  invFun g := by
    let e := (flipCutEdge v a S).symm g.vertex
    refine ⟨(e,g.face),?_⟩
    change (cutEdgeCell v a Sᶜ e).Incidence g.face
    rw [cutEdgeCell_complement v a e]
    change (cutEdgeCell v a S ((flipCutEdge v a S) ((flipCutEdge v a S).symm g.vertex))).Incidence g.face
    rw [Equiv.apply_symm_apply]
    exact g.property
  left_inv g := Subtype.ext (Prod.ext ((flipCutEdge v a S).symm_apply_apply g.vertex) rfl)
  right_inv g := Subtype.ext (Prod.ext ((flipCutEdge v a S).apply_symm_apply g.vertex) rfl)

private theorem flipCutGerm_other (g : CutGerm v a Sᶜ) :
    flipCutGerm v a S ((cutNormalType v a Sᶜ).other g) =
      (cutNormalType v a S).other (flipCutGerm v a S g) := by
  rcases cutGerm_eq_or_other_of_same_face v a S (flipCutGerm v a S g)
      (flipCutGerm v a S ((cutNormalType v a Sᶜ).other g)) ((cutNormalType v a Sᶜ).other_face g)
    with equal | mate
  · exact ((cutNormalType v a Sᶜ).other_ne g ((flipCutGerm v a S).injective equal)).elim
  · exact mate

private theorem cutGermPoint_flipCutGerm (p : CutEdge v a S → EdgePosition) (g : CutGerm v a Sᶜ) :
    cutGermPoint v a (fun e => DirectedSide.reversePosition (p (flipCutEdge v a S e))) g =
      cutGermPoint v a p (flipCutGerm v a S g) := by
  have eq := congrArg LiftedCell.base (cutEdgeCell_complement v a g.vertex)
  have sameSide (e e' : Cell K 2) (he : cellIncidence e g.face.base) (he' : cellIncidence e' g.face.base)
      (equal : e = e') : idealSide g.face.base e he = idealSide g.face.base e' he' := by
    subst e'
    rfl
  have he : cellIncidence (cutEdgeCell v a Sᶜ g.vertex).base g.face.base := g.property.base_subset
  have he' : cellIncidence (cutEdgeCell v a S (flipCutEdge v a S g.vertex)).base g.face.base :=
    (flipCutGerm v a S g).property.base_subset
  change (idealSide g.face.base _ he).point (cutCoordinate v a g.vertex
      (DirectedSide.reversePosition (p (flipCutEdge v a S g.vertex)))) =
    (idealSide g.face.base _ he').point (cutCoordinate v a (flipCutEdge v a S g.vertex)
      (p (flipCutEdge v a S g.vertex)))
  rw [sameSide _ _ he he' eq,cutCoordinate_complement]

/-- Reversing a cut and its directed coordinates leaves all of its
geometric chords fixed, including their crossing tests. -/
theorem cutFaceChordsCross_complement_right {A : Set (V × Geometry.Schreier.Vertex a)}
    (pA : CutEdge v a A → EdgePosition) (p : CutEdge v a S → EdgePosition) (f : CoverCell v a 3) :
    cutFaceChordsCross v a pA (fun e => DirectedSide.reversePosition (p (flipCutEdge v a S e))) f ↔
      cutFaceChordsCross v a pA p f := by
  constructor
  · rintro ⟨g,h,hg,hh,cross⟩
    refine ⟨g,flipCutGerm v a S h,hg,hh,?_⟩
    rwa [cutGermPoint_flipCutGerm,cutGermPoint_flipCutGerm,flipCutGerm_other] at cross
  · rintro ⟨g,h,hg,hh,cross⟩
    let k := (flipCutGerm v a S).symm h
    have eq : flipCutGerm v a S k = h := (flipCutGerm v a S).apply_symm_apply h
    refine ⟨g,k,hg,?_,?_⟩
    · change (flipCutGerm v a S k).face = f
      rw [eq,hh]
    · rwa [cutGermPoint_flipCutGerm,cutGermPoint_flipCutGerm,flipCutGerm_other,eq]

theorem cutNormalType_complement_eq_reindex :
    cutNormalType v a Sᶜ = (cutNormalType v a S).reindex (flipCutEdge v a S) :=
  eq_reindex_cutNormalType_of_edge_eq v a _ (flipCutEdge v a S) (cutEdgeCell_complement v a)

variable [Fintype V]

/-- Changing the inside side reflects the directed coordinates and
preserves the total hyperbolic length. -/
theorem cutTotalLength_complement (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) :
    cutTotalLength v a cut.complement (fun e => DirectedSide.reversePosition (p (flipCutEdge v a S e))) =
      cutTotalLength v a cut p := by
  let _ := cut.finite_crossingEdges.fintype
  let num := (Fintype.equivFin (CutEdge v a S)).symm
  let comp := num.trans (flipCutEdge v a S).symm
  have identifies := eq_reindex_cutNormalType_of_edge_eq v a
    ((cutNormalType v a Sᶜ).reindex comp) num (fun i => by
      change cutEdgeCell v a Sᶜ (comp i) = cutEdgeCell v a S (num i)
      rw [cutEdgeCell_complement v a (comp i)]
      change cutEdgeCell v a S ((flipCutEdge v a S) ((flipCutEdge v a S).symm (num i))) = _
      rw [Equiv.apply_symm_apply])
  rw [cutTotalLength_eq_numbered_hyperbolicLength v a cut.complement comp,
    cutTotalLength_eq_numbered_hyperbolicLength v a cut num,identifies]
  congr 1
  funext i
  rw [cutCoordinate_complement]
  change cutCoordinate v a ((flipCutEdge v a S) ((flipCutEdge v a S).symm (num i)))
    (p ((flipCutEdge v a S) ((flipCutEdge v a S).symm (num i)))) = _
  rw [Equiv.apply_symm_apply]

def ShortestCut.complement (m : ShortestCut v a S) : ShortestCut v a Sᶜ where
  cut := m.cut.complement
  positions e := DirectedSide.reversePosition (m.positions (flipCutEdge v a S e))
  weight T test := (Nat.card_congr (flipCutEdge v a S)).le.trans (m.weight T test)
  shortest T test p same := by
    rw [cutTotalLength_complement]
    exact m.shortest T test p (same.trans (Nat.card_congr (flipCutEdge v a S)))

theorem ShortestCut.complement_length (m : ShortestCut v a S) :
    cutTotalLength v a (ShortestCut.complement v a m).cut (ShortestCut.complement v a m).positions =
      cutTotalLength v a m.cut m.positions :=
  cutTotalLength_complement v a m.cut m.positions

theorem ShortestCut.compare_same_end {A B : Set (V × Geometry.Schreier.Vertex a)}
    (mA : ShortestCut v a A) (mB : ShortestCut v a B) (same : FiniteDifference A B)
    (f : CoverCell v a 3) :
    (cutFaceLength v a (A ∩ B) (intersectionPositions mA.positions mB.positions) f +
        cutFaceLength v a (A ∪ B) (unionPositions mA.positions mB.positions) f =
      cutFaceLength v a A mA.positions f + cutFaceLength v a B mB.positions f) ∧
    ¬ cutFaceChordsCross v a mA.positions mB.positions f := by
  obtain ⟨_,_,_,_,_,_,faces⟩ := cutTotalLength_uncross_minimizers v a mA.cut mB.cut same
    mA.positions mB.positions mA.weight mB.weight mA.shortest mB.shortest
  exact faces f

/-- In a graph with at most two ends, shortest cuts admit an
orientation towards the same end. In those orientations, none of
the lifted faces can shorten the sum when the endpoints are sorted. -/
theorem ShortestCut.align_and_compare {A B : Set (V × Geometry.Schreier.Vertex a)}
    (mA : ShortestCut v a A) (mB : ShortestCut v a B)
    (connected : (liftedGraph v a).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v a).end, Function.Injective f) :
    ∃ (C : Set (V × Geometry.Schreier.Vertex a)) (mC : ShortestCut v a C),
      (C = B ∨ C = Bᶜ) ∧ FiniteDifference A C ∧
      cutTotalLength v a mC.cut mC.positions = cutTotalLength v a mB.cut mB.positions ∧
      ∀ f : CoverCell v a 3,
        cutFaceLength v a (A ∩ C) (intersectionPositions mA.positions mC.positions) f +
          cutFaceLength v a (A ∪ C) (unionPositions mA.positions mC.positions) f =
        cutFaceLength v a A mA.positions f + cutFaceLength v a C mC.positions f := by
  let _ := graphLocallyFinite v a
  rcases mA.cut.same_or_complement connected noThree mB.cut with same | opposite
  · exact ⟨B,mB,Or.inl rfl,same,rfl,fun f => (ShortestCut.compare_same_end v a mA mB same f).1⟩
  · exact ⟨Bᶜ,ShortestCut.complement v a mB,Or.inr rfl,opposite,ShortestCut.complement_length v a mB,
      fun f => (ShortestCut.compare_same_end v a mA (ShortestCut.complement v a mB) opposite f).1⟩

/-- Shortest cuts in the same two-ended cover have no transverse
intersection in the interior of any lifted triangle. -/
theorem ShortestCut.not_transverse_crossing {A B : Set (V × Geometry.Schreier.Vertex a)}
    (mA : ShortestCut v a A) (mB : ShortestCut v a B)
    (connected : (liftedGraph v a).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v a).end, Function.Injective f)
    (f : CoverCell v a 3) : ¬ cutFaceChordsCross v a mA.positions mB.positions f := by
  let _ := graphLocallyFinite v a
  rcases mA.cut.same_or_complement connected noThree mB.cut with same | opposite
  · exact (ShortestCut.compare_same_end v a mA mB same f).2
  · intro crossing
    exact (ShortestCut.compare_same_end v a mA (ShortestCut.complement v a mB) opposite f).2
      ((cutFaceChordsCross_complement_right v a mA.positions mB.positions f).mpr crossing)

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutTotalLength_complement
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.align_and_compare
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.not_transverse_crossing
