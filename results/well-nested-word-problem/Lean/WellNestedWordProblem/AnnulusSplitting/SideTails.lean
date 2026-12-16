import WellNestedWordProblem.AnnulusSplitting.IntegerCoordinates
import WNGraphSideFrontier

/-! Each infinite component on one side of a periodic track, beyond a finite
obstacle, contains the endpoints on that side of one of the two track tails. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)
variable {S : Set (V × Geometry.Schreier.Vertex a)}

omit [Fintype V] in
/-- The endpoint of a crossed edge on the indicated side of the cut. -/
def regularCutStart (e : RegularCutEdge v a S) : regularCutSide v a S :=
  ⟨e.val.1, e.property.2.1⟩

local notation "Shore" => SimpleGraph.induce (regularCutSide v a S) (liftedGraph v (1 : G))

omit [Fintype V] in
private theorem regularCutStart_eq_or_adj {e d : RegularCutEdge v a S}
    (edge : (regularMidpointGraph v a S).Adj e d) :
    regularCutStart v a e = regularCutStart v a d ∨
      (Shore).Adj (regularCutStart v a e) (regularCutStart v a d) := by
  rcases edge with ⟨same, _, _⟩ | ⟨_, adj, _⟩
  · exact Or.inl (Subtype.ext same)
  · exact Or.inr adj

omit [Fintype V] in
private theorem regularCutStart_mem_component_of_walk {B : Finset (regularCutSide v a S)}
    (C : (Shore).ComponentCompl B) {e d : RegularCutEdge v a S}
    (w : (regularMidpointGraph v a S).Walk e d) (start : regularCutStart v a e ∈ C)
    (avoid : ∀ f ∈ w.support, regularCutStart v a f ∉ B) : regularCutStart v a d ∈ C := by
  induction w with
  | nil => exact start
  | cons edge w ih =>
    apply ih _ (fun f hf => avoid f (List.mem_cons_of_mem _ hf))
    rcases regularCutStart_eq_or_adj v a edge with same | adj
    · exact same ▸ start
    · exact ComponentCompl.mem_of_adj _ _ start (avoid _ (List.mem_cons_of_mem _ w.start_mem_support)) adj

private theorem finite_regularCutStart_preimage (B : Finset (regularCutSide v a S)) :
    {e : RegularCutEdge v a S | regularCutStart v a e ∈ B}.Finite := by
  let _ := graphLocallyFinite v (1 : G)
  let F := Subtype.val '' (B : Set (regularCutSide v a S))
  have finiteF : F.Finite := B.finite_toSet.image _
  apply (finiteF.prod (closedNeighborhood_finite (D := liftedGraph v 1) finiteF)).of_injOn
    (f := Subtype.val) _ Subtype.val_injective.injOn
  intro e he
  have hf : e.val.1 ∈ F := ⟨regularCutStart v a e, he, rfl⟩
  exact ⟨hf, mem_closedNeighborhood_of_adj hf e.property.1⟩

/-- Each infinite component on the chosen side beyond a finite obstacle is
one of the components containing the endpoints of the two midpoint tails. -/
theorem infinite_regular_side_components_contain_tail
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (live : Function.Injective (fun z : ℤ => a^z))
    (cut : FiniteCut (liftedGraph v a) S) (joined : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) (B : Finset (regularCutSide v a S)) :
    let coord := regularCutEdgeIntegerEquiv v a (S := S) live
    ∃ R : ℤ, 0 ≤ R ∧ ∃ P N : (Shore).ComponentCompl B,
      (∀ x : ℤ × CutEdge v a S, R ≤ x.1 → regularCutStart v a (coord x) ∈ P) ∧
      (∀ x : ℤ × CutEdge v a S, x.1 ≤ -R → regularCutStart v a (coord x) ∈ N) ∧
      ∀ C : (Shore).ComponentCompl B, C.supp.Infinite → C = P ∨ C = N := by
  classical
  dsimp only
  let _ := graphLocallyFinite v (1 : G)
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  let coord := regularCutEdgeIntegerEquiv v a (S := S) live
  let q := projectRegularCutEdge v a e
  obtain ⟨R, nonnegative, tails⟩ := exists_regular_midpoint_tails_avoiding v a live cut joined e
    (finite_regularCutStart_preimage (S := S) v a B)
  have avoidP : regularCutStart v a (coord (R, q)) ∉ B := by
    obtain ⟨w, avoid⟩ := tails (R, q) (R, q) (Or.inl ⟨le_rfl, le_rfl⟩)
    exact avoid _ w.start_mem_support
  have avoidN : regularCutStart v a (coord (-R, q)) ∉ B := by
    obtain ⟨w, avoid⟩ := tails (-R, q) (-R, q) (Or.inr ⟨le_rfl, le_rfl⟩)
    exact avoid _ w.start_mem_support
  let P := (Shore).componentComplMk avoidP
  let N := (Shore).componentComplMk avoidN
  have plus (x : ℤ × CutEdge v a S) (high : R ≤ x.1) : regularCutStart v a (coord x) ∈ P := by
    obtain ⟨w, avoid⟩ := tails (R, q) x (Or.inl ⟨le_rfl, high⟩)
    exact regularCutStart_mem_component_of_walk v a P w ((Shore).componentComplMk_mem avoidP) avoid
  have minus (x : ℤ × CutEdge v a S) (low : x.1 ≤ -R) : regularCutStart v a (coord x) ∈ N := by
    obtain ⟨w, avoid⟩ := tails (-R, q) x (Or.inr ⟨le_rfl, low⟩)
    exact regularCutStart_mem_component_of_walk v a N w ((Shore).componentComplMk_mem avoidN) avoid
  refine ⟨R, nonnegative, P, N, plus, minus, fun C infinite => ?_⟩
  by_contra neither
  have other : (regularCutSide v a S)ᶜ.Infinite :=
    cut.rightInfinite.preimage (fun x _ => identityGraphToCoset_surjective v a x)
  have frontierInf := infinite_frontier_of_side_component connected oneEnd other C infinite
  apply frontierInf
  apply (((finite_integer_band (-R) R).image coord).image (fun f => f.val.1)).subset
  rintro x ⟨⟨u, uC, rfl⟩, y, edge, across⟩
  have outside : y ∉ regularCutSide v a S := fun hy => across (iff_of_true u.property hy)
  let f : RegularCutEdge v a S := ⟨(u.val, y), edge, u.property, outside⟩
  let i := coord.symm f
  have coord_i : coord i = f := coord.apply_symm_apply f
  have start_i : regularCutStart v a (coord i) = u := by
    rw [coord_i]
    rfl
  have identify {T : (Shore).ComponentCompl B} (uT : u ∈ T) : C = T :=
    (uC.choose_spec.symm.trans uT.choose_spec)
  have lower : -R ≤ i.1 := by
    by_contra low
    apply neither
    right
    apply identify
    simpa only [start_i] using minus i (le_of_lt (lt_of_not_ge low))
  have upper : i.1 ≤ R := by
    by_contra high
    apply neither
    left
    apply identify
    simpa only [start_i] using plus i (le_of_lt (lt_of_not_ge high))
  exact ⟨f, ⟨i, ⟨lower, upper⟩, coord_i⟩, rfl⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.infinite_regular_side_components_contain_tail
