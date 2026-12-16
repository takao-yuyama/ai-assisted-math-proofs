import WellNestedWordProblem.RelativeSurfaceMaps.BlockQuotient
import WellNestedWordProblem.RelativeSurfaceMaps.CountMiddleGraph

/-! Block multiplicities and the linear Euler weights are invariant
under a change of representatives of marked vertex blocks. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead

variable {I E : Type} {w : Multiword I E}

/-- The contribution of one marked block to twice the Euler defect. -/
noncomputable def twiceEulerWeight (B : VertexBlock w) : ℚ :=
  (Nat.card B.edgeIncidence.Component : ℚ) - 2

noncomputable def Isomorphism.edgeComponentEquiv {B C : VertexBlock w}
    (iso : B.Isomorphism C) : B.edgeIncidence.Component ≃ C.edgeIncidence.Component :=
  let f : B.edgeIncidence.Map C.edgeIncidence :=
    ⟨iso.opens,iso.closeds,iso.darts,iso.openClass,iso.closedClass⟩
  f.reindexComponents iso.opens.bijective iso.closeds.bijective iso.darts.surjective

theorem twiceEulerWeight_eq {B C : VertexBlock w} (same : B.signature = C.signature) :
    B.twiceEulerWeight = C.twiceEulerWeight := by
  obtain ⟨iso⟩ := (B.signature_eq_iff C).mp same
  unfold twiceEulerWeight
  rw [Nat.card_congr iso.edgeComponentEquiv]

theorem phases_nonempty (B : VertexBlock w) : B.phases.Nonempty := by
  obtain ⟨v | r⟩ := B.vertex_connected.nonempty
  · obtain ⟨t,_⟩ := B.site_onto v
    exact ⟨t.val,t.property⟩
  · obtain ⟨d,_⟩ := B.closed_onto r
    obtain ⟨t,_⟩ := B.site_onto (B.origin d)
    exact ⟨t.val,t.property⟩

end WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Displayed
open scoped BigOperators

variable {I E U S : Type} {w : Multiword I E} [Fintype S]
variable (C : S → VertexBlock w)

omit [Fintype S] in
theorem turn_covered (s : S) : ∃ t, 0 < (stars C).turns s t := by
  obtain ⟨t,used⟩ := (C s).phases_nonempty
  refine ⟨t,?_⟩
  change 0 < @ite ℕ (t ∈ (C s).phases) (Classical.propDecidable _) 1 0
  rw [ite_eq_left used]
  exact Nat.one_pos

theorem turn_mass (x : S → ℕ) (t : Tag w) :
    Nat.card {u : Vertices x // t ∈ (C u.1).phases} =
      total (fun s => (stars C).turns s t) x :=
  (Nat.card_congr (incidenceTurn C x t)).symm.trans
    (Nat.card_eq_fintype_card.trans (incidence_count x _))

theorem weight_sum (x : S → ℕ) :
    rationalTotal (fun s => (C s).twiceEulerWeight) x =
      ∑ u : Vertices x, (C u.1).twiceEulerWeight := by
  simp [rationalTotal,Fintype.sum_sigma,nsmul_eq_mul]

theorem weight_realized (x : S → ℕ) (M : Matching (fun u : Vertices x => C u.1)) :
    rationalTotal (fun s => (C s).twiceEulerWeight) x = 2 * (M.peripheral.eulerDefect : ℚ) := by
  rw [weight_sum]
  have exactRank := M.sum_block_euler
  unfold VertexBlock.twiceEulerWeight
  exact_mod_cast exactRank

variable {B : U → VertexBlock w} [Finite U]
variable (names : U → S) (same : ∀ u, (B u).signature = (C (names u)).signature)

private noncomputable def representedPorts (k : PositiveEdgeBlock w) (b : Bool) :
    Ports B k b ≃ Ports (fun u : Vertices (number names) => C u.1) k b :=
  (positions names).subtypeEquiv (fun u => VertexBlock.atPort_sig (same u) (k.side b))

private noncomputable def representedTurns (t : Tag w) :
    {u : U // t ∈ (B u).phases} ≃ {u : Vertices (number names) // t ∈ (C u.1).phases} :=
  (positions names).subtypeEquiv (fun u => by
    have eq : (B u).phases = (C (names u)).phases := congrArg VertexBlock.Signature.phases (same u)
    change t ∈ (B u).phases ↔ t ∈ (C (names u)).phases
    rw [eq])

include same in
theorem represented_solution (M : Matching B) (base : Tag w) (d : ℕ)
    (degree : ∀ t, Nat.card {u : U // t ∈ (B u).phases} = d) :
    number names ∈ solutions (defect (stars C) base) := by
  let m : Matching (fun u : Vertices (number names) => C u.1) :=
    ⟨fun k => (representedPorts C names same k true).symm.trans
      ((M.matchPort k).trans (representedPorts C names same k false))⟩
  refine (equations_iff_matching C (number names) base).mpr ⟨⟨m⟩,?_⟩
  intro t
  exact (Nat.card_congr (representedTurns C names same t)).symm.trans
    ((degree t).trans ((degree base).symm.trans (Nat.card_congr (representedTurns C names same base))))

include same in
theorem represented_degree (t : Tag w) :
    total (fun s => (stars C).turns s t) (number names) =
      Nat.card {u : U // t ∈ (B u).phases} :=
  (turn_mass C (number names) t).symm.trans (Nat.card_congr (representedTurns C names same t)).symm

variable [Fintype U]

include same in
theorem represented_weight :
    rationalTotal (fun s => (C s).twiceEulerWeight) (number names) =
      ∑ u : U, (B u).twiceEulerWeight := by
  rw [weight_sum]
  exact (Fintype.sum_equiv (positions names)
    (fun u => (B u).twiceEulerWeight) (fun u => (C u.1).twiceEulerWeight)
    (fun u => VertexBlock.twiceEulerWeight_eq (same u))).symm

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock.Isomorphism.edgeComponentEquiv
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.weight_realized
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.represented_solution
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.represented_weight
