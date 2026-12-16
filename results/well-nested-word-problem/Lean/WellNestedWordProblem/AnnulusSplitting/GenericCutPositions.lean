import WellNestedWordProblem.AnnulusSplitting.NormalTriangles
import WellNestedWordProblem.AnnulusSplitting.OrientedCutPositions

/-! Small order-preserving perturbations of a finite cyclic cut can
separate the positions of different marked edges in fixed coordinates. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGenericCutPositions {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

private theorem exists_pos_lt_all {E : Finset ℝ} (positive : ∀ x ∈ E, 0 < x) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ E, η < x := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert x E _ ih =>
    have px := positive x (Finset.mem_insert_self x E)
    obtain ⟨d, pd, small⟩ := ih (fun y hy => positive y (Finset.mem_insert_of_mem hy))
    let m := min x d
    have pm : 0 < m := lt_min px pd
    have half : m / 2 < m := by linarith
    refine ⟨m / 2, by positivity, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact half.trans_le (min_le_left _ _)
    · exact (half.trans_le (min_le_right _ _)).trans (small y hy)

set_option maxHeartbeats 1100000 in
private theorem exists_injective_order_preserving_near {ι : Type*} [Finite ι]
    (p : ι → EdgePosition) {ε : ℝ} (positive : 0 < ε) :
    ∃ q : ι → EdgePosition, Function.Injective q ∧
      (∀ i, |(q i).val - (p i).val| < ε) ∧
      (∀ i j, (p i).val < (p j).val → (q i).val < (q j).val) := by
  classical
  let _ := Fintype.ofFinite ι
  let num := Fintype.equivFin ι
  let n : ℝ := Fintype.card ι
  let rank (i : ι) : ℝ := ((num i).val + 1 : ℝ) / (n + 1)
  have den : 0 < n + 1 := by positivity
  have rankBound (i : ι) : 0 < rank i ∧ rank i < 1 := by
    have lower : (0 : ℝ) ≤ (num i).val := Nat.cast_nonneg _
    have upper : ((num i).val : ℝ) < n := Nat.cast_lt.mpr (num i).isLt
    exact ⟨div_pos (by linarith) den, (div_lt_one den).mpr (by linarith)⟩
  have rankInj : Function.Injective rank := by
    intro i j equal
    have e := congrArg (fun r : ℝ => r * (n + 1)) equal
    change ((num i).val + 1 : ℝ) / (n + 1) * (n + 1) =
      ((num j).val + 1 : ℝ) / (n + 1) * (n + 1) at e
    rw [div_mul_cancel₀ _ den.ne', div_mul_cancel₀ _ den.ne'] at e
    exact num.injective (Fin.ext (by exact_mod_cast (add_right_cancel e)))
  let limits : Finset ℝ := Finset.univ.image (fun i : ι => 1 - (p i).val)
  let ordered : Finset (ι × ι) := Finset.univ.filter (fun ij => (p ij.1).val < (p ij.2).val)
  let gaps : Finset ℝ := ordered.image (fun ij => (p ij.2).val - (p ij.1).val)
  have good : ∀ x ∈ insert ε (limits ∪ gaps), 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact positive
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact sub_pos.mpr (p i).property.2
    · obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp h
      exact sub_pos.mpr (Finset.mem_filter.mp hij).2
  obtain ⟨η, pη, small⟩ := exists_pos_lt_all good
  have move (i : ι) : 0 < η * rank i ∧ η * rank i < η :=
    ⟨mul_pos pη (rankBound i).1, by simpa using mul_lt_mul_of_pos_left (rankBound i).2 pη⟩
  let q (i : ι) : EdgePosition := ⟨(p i).val + η * rank i, by
    have off : 1 - (p i).val ∈ limits := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have short := small _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ off))
    exact ⟨add_pos (p i).property.1 (move i).1, by linarith [(move i).2]⟩⟩
  have order (i j : ι) (lt : (p i).val < (p j).val) : (q i).val < (q j).val := by
    have onGap : (p j).val - (p i).val ∈ gaps :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), lt⟩)
    have short := small _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ onGap))
    change (p i).val + η * rank i < (p j).val + η * rank j
    linarith [(move i).2, (move j).1]
  refine ⟨q, ?_, ?_, order⟩
  · intro i j equal
    have same := congrArg Subtype.val equal
    have eq : (p i).val = (p j).val := by
      rcases lt_trichotomy (p i).val (p j).val with lt | eq | gt
      · exact (ne_of_lt (order i j lt) same).elim
      · exact eq
      · exact (ne_of_lt (order j i gt) same.symm).elim
    change (p i).val + η * rank i = (p j).val + η * rank j at same
    rw [eq] at same
    exact rankInj (mul_left_cancel₀ pη.ne' (add_left_cancel same))
  · intro i
    change |(p i).val + η * rank i - (p i).val| < ε
    rw [add_sub_cancel_left, abs_of_pos (move i).1]
    exact (move i).2.trans (small _ (Finset.mem_insert_self _ _))

variable {V G : Type} [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

/-- Positions in a finite cyclic cut can be perturbed arbitrarily
little in fixed edge coordinates, preserving every strict order and
making all the fixed coordinates distinct. -/
theorem exists_distinct_canonical_cut_positions_near
    (cut : FiniteCut (liftedGraph v a) S) (p : CutEdge v a S → EdgePosition)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ q : CutEdge v a S → EdgePosition,
      Function.Injective (fun e => cutCoordinate v a e (q e)) ∧
      (∀ e, |(cutCoordinate v a e (q e)).val - (cutCoordinate v a e (p e)).val| < ε) ∧
      (∀ e f, (cutCoordinate v a e (p e)).val < (cutCoordinate v a f (p f)).val →
        (cutCoordinate v a e (q e)).val < (cutCoordinate v a f (q f)).val) := by
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  obtain ⟨r, injective, close, order⟩ :=
    exists_injective_order_preserving_near (fun e => cutCoordinate v a e (p e)) positive
  refine ⟨fun e => cutCoordinate v a e (r e), ?_, ?_, ?_⟩
  · simpa only [cutCoordinate_cutCoordinate] using injective
  · simpa only [cutCoordinate_cutCoordinate] using close
  · simpa only [cutCoordinate_cutCoordinate] using order

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_distinct_canonical_cut_positions_near
