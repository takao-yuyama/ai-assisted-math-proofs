import WellNestedWordProblem.AnnulusSplitting.PowerCoverComplexity
import WellNestedWordProblem.AnnulusSplitting.MinimizerCutLength

/-! A shortest cut descends from a cyclic power cover when its shore
and its endpoint positions are constant on the respective fibres. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPowerCutDescent {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) (n : ℕ) {S T : Set (V × Geometry.Schreier.Vertex a)}

theorem finiteCut_descend_power (up : FiniteCut (liftedGraph v (a^n)) (powerCutSide v a n S))
    (positive : 0 < n) : FiniteCut (liftedGraph v a) S :=
  GraphEnds.FiniteCut.descend_of_finite_fibers (powerGraphToCoset v a n) up (powerGraphToCoset_surjective v a n)
    (fun _ small => finite_preimage_powerGraphToCoset v a positive small)
    (fun e => powerGraphToCoset_lift v a n e)

theorem powerCutEdgeProjection_surjective :
    Function.Surjective (powerCutEdgeProjection v a n (S := S)) := by
  intro e
  obtain ⟨x,hx⟩ := powerGraphToCoset_surjective v a n e.val.1
  have adj : (liftedGraph v a).Adj (powerGraphToCoset v a n x) e.val.2 := hx.symm ▸ e.property.1
  obtain ⟨y,edge,hy⟩ := powerGraphToCoset_lift v a n adj
  have inside : powerGraphToCoset v a n x ∈ S := hx.symm ▸ e.property.2.1
  have outside : powerGraphToCoset v a n y ∉ S := hy.symm ▸ e.property.2.2
  let up : CutEdge v (a^n) (powerCutSide v a n S) :=
    ⟨(x,y),edge,inside,outside⟩
  exact ⟨up,Subtype.ext (Prod.ext hx hy)⟩

variable [Fintype V]

/-- If a minimum upstairs is lifted from a shore and its positions are
constant on edge fibres, it descends to a minimum downstairs. -/
theorem ShortestCut.descend_power (up : ShortestCut v (a^n) (powerCutSide v a n S))
    (positive : 0 < n) (infinite : Function.Injective (fun j : ℤ => a^j))
    (constant : ∀ e d, powerCutEdgeProjection v a n e = powerCutEdgeProjection v a n d →
      up.positions e = up.positions d) :
    ∃ down : ShortestCut v a S, powerCutPositions v a n down.positions = up.positions := by
  let onto := powerCutEdgeProjection_surjective v a n (S := S)
  let downCut := finiteCut_descend_power v a n up.cut positive
  let q (e : CutEdge v a S) := up.positions ((onto e).choose)
  have positions : powerCutPositions v a n q = up.positions := by
    funext e
    exact constant _ e (onto (powerCutEdgeProjection v a n e)).choose_spec
  refine ⟨⟨downCut,q,?_,?_⟩,positions⟩
  · intro R test
    have bound := up.weight (powerCutSide v a n R) (finiteCut_power v a n test positive)
    rw [weight_power_cut v a n downCut positive infinite,weight_power_cut v a n test positive infinite] at bound
    exact le_of_not_gt (fun contra => (mul_lt_mul_of_pos_left contra positive).not_ge bound)
  · intro R test p equalWeight
    have same : (crossingEdges (liftedGraph v (a^n)) (powerCutSide v a n R)).ncard =
        (crossingEdges (liftedGraph v (a^n)) (powerCutSide v a n S)).ncard := by
      rw [weight_power_cut v a n test positive infinite,weight_power_cut v a n downCut positive infinite,equalWeight]
    have bound := up.shortest (powerCutSide v a n R) (finiteCut_power v a n test positive)
      (powerCutPositions v a n p) same
    rw [← positions,cutTotalLength_power v a n downCut positive infinite,
      cutTotalLength_power v a n test positive infinite] at bound
    have realPositive : (0 : ℝ) < n := by exact_mod_cast positive
    exact le_of_not_gt (fun contra => (mul_lt_mul_of_pos_left contra realPositive).not_ge bound)

/-- A saturated shortest cut on the cover suffices to show that the
lift of every shortest cut downstairs is shortest upstairs. -/
theorem ShortestCut.power_of_saturated_minimum (down : ShortestCut v a S)
    (up : ShortestCut v (a^n) (powerCutSide v a n T))
    (positive : 0 < n) (infinite : Function.Injective (fun j : ℤ => a^j))
    (constant : ∀ e d, powerCutEdgeProjection v a n e = powerCutEdgeProjection v a n d →
      up.positions e = up.positions d) :
    ∃ lift : ShortestCut v (a^n) (powerCutSide v a n S),
      lift.positions = powerCutPositions v a n down.positions := by
  obtain ⟨other,positions⟩ := ShortestCut.descend_power v a n up positive infinite constant
  have weight : (crossingEdges (liftedGraph v a) S).ncard = (crossingEdges (liftedGraph v a) T).ncard :=
    le_antisymm (down.weight T other.cut) (other.weight S down.cut)
  have length : cutTotalLength v a down.cut down.positions = cutTotalLength v a other.cut other.positions :=
    le_antisymm (down.shortest T other.cut other.positions weight.symm)
      (other.shortest S down.cut down.positions weight)
  let cut := finiteCut_power v a n down.cut positive
  have liftedWeight : (crossingEdges (liftedGraph v (a^n)) (powerCutSide v a n S)).ncard =
      (crossingEdges (liftedGraph v (a^n)) (powerCutSide v a n T)).ncard := by
    rw [weight_power_cut v a n down.cut positive infinite,weight_power_cut v a n other.cut positive infinite,weight]
  have liftedLength : cutTotalLength v (a^n) cut (powerCutPositions v a n down.positions) =
      cutTotalLength v (a^n) up.cut up.positions := by
    rw [← positions,cutTotalLength_power v a n down.cut positive infinite,
      cutTotalLength_power v a n other.cut positive infinite,length]
  refine ⟨⟨cut,powerCutPositions v a n down.positions,?_,?_⟩,rfl⟩
  · intro R test
    rw [liftedWeight]
    exact up.weight R test
  · intro R test p equalWeight
    rw [liftedLength]
    exact up.shortest R test p (equalWeight.trans liftedWeight)

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.descend_power
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.power_of_saturated_minimum
