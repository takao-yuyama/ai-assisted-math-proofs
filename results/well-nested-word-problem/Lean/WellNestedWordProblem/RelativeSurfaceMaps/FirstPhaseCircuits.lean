import WellNestedWordProblem.RelativeSurfaceMaps.PhaseReturns
import WellNestedWordProblem.RelativeSurfaceMaps.CircuitPhases
import WNSurfaceGraphFoldedMass

/-! One marked peripheral circuit per return orbit of the first phase. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open Function WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Ribbon
open scoped BigOperators

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)
variable (positive : ∀ i, 0 < (w i).length)

abbrev FirstCircuits := Σ i, Cycles (G.lap i (positive i))

noncomputable def circuitStart (j : G.FirstCircuits positive) : G.FirstVisits j.1 (positive j.1) :=
  base (G.lap j.1 (positive j.1)) j.2

noncomputable def circuitDegree (j : G.FirstCircuits positive) : ℕ :=
  clock (G.lap j.1 (positive j.1)) j.2

theorem circuitDegree_pos (j : G.FirstCircuits positive) : 0 < G.circuitDegree positive j :=
  WellNestedWordProblem.SurfaceGraph.Ribbon.positive _ _

noncomputable def circuitLength (j : G.FirstCircuits positive) : ℕ :=
  G.circuitDegree positive j * (w j.1).length

theorem circuit_closes (j : G.FirstCircuits positive) :
    G.next^[G.circuitLength positive j] (G.circuitStart positive j).val =
      (G.circuitStart positive j).val := by
  let r := G.lap j.1 (positive j.1)
  let s := G.circuitStart positive j
  let n := G.circuitDegree positive j
  have hit : (r ^ n) s = s := by
    rw [← r.iterate_eq_pow]
    exact iterate_minimalPeriod
  exact (G.lap_pow_val j.1 (positive j.1) n s).symm.trans (congrArg Subtype.val hit)

/-- At fixed word index, an integral number of laps joins two marked
starts only for the same circuit, and then is divisible by its degree. -/
theorem circuit_detects (i : I) (a b : Cycles (G.lap i (positive i))) (k : ℤ)
    (hit : ((G.lap i (positive i)) ^ k) (G.circuitStart positive ⟨i,a⟩) =
      G.circuitStart positive ⟨i,b⟩) :
    a = b ∧ (G.circuitDegree positive ⟨i,b⟩ : ℤ) ∣ k :=
  orbit_detection (G.lap i (positive i)) (G.lap i (positive i)) id
    Function.injective_id (fun _ => rfl) a b k hit

private theorem readVisit (s : G.Visit) (n : ℕ) :
    G.readLabel (G.visitWord s n) =
      WellNestedWordProblem.SurfaceGraph.Ribbon.read (cyclicNext w) (fun t => lit FreeGroup.of (cyclicDir w t)) (G.phase s) n := by
  calc
    _ = WellNestedWordProblem.SurfaceGraph.Ribbon.read G.next (fun s => lit FreeGroup.of (G.dartLabel (G.dart s))) s n := by
      unfold readLabel value visitWord
      rw [List.map_ofFn, ← read_product]
      rfl
    _ = _ := by
      induction n generalizing s with
      | zero => rfl
      | succ n ih =>
        rw [WellNestedWordProblem.SurfaceGraph.Ribbon.read,WellNestedWordProblem.SurfaceGraph.Ribbon.read,ih,G.phase_next]
        exact congrArg (fun a => lit FreeGroup.of a * _) (G.dart_label s)

/-- The actual full circuit spells the power specified by its degree. -/
theorem circuit_read (j : G.FirstCircuits positive) :
    G.readLabel (G.visitWord (G.circuitStart positive j).val (G.circuitLength positive j)) =
      FreeGroup.mk (w j.1) ^ G.circuitDegree positive j := by
  rw [G.readVisit,(G.circuitStart positive j).property,circuitLength,Nat.mul_comm]
  rw [read_repetitions _ _ _ _ (row_closes w j.1 (positive j.1)),pointed_read]
  rw [WellNestedWordProblem.BassSerre.CyclicVertex.value_eq,mk_eval]

private noncomputable def returnSlots (i : I) :
    (Σ c : Cycles (G.lap i (positive i)), Fin (clock (G.lap i (positive i)) c)) ≃
      G.FirstVisits i (positive i) :=
  Equiv.ofBijective _ (tick_bijective (G.lap i (positive i)))

private noncomputable def phaseSlots (t : Tag w) :
    (Σ c : Cycles (G.lap t.1 (positive t.1)), Fin (clock (G.lap t.1 (positive t.1)) c)) ≃ G.AtPhase t :=
  (G.returnSlots positive t.1).trans (G.advance t.2.val _ t
    ((congrFun ((cyclicNext w).iterate_eq_pow t.2.val) _).symm.trans
      (first_advance_tag t.1 (positive t.1) t.2)))

/-- The total degree of the circuits over a peripheral word is the number
of visits above any position of that word. -/
theorem circuit_census (i : I) (q : Fin (w i).length) :
    let _ := Fintype.ofFinite (Cycles (G.lap i (positive i)))
    (∑ c : Cycles (G.lap i (positive i)), G.circuitDegree positive ⟨i,c⟩) =
      Nat.card (G.AtPhase ⟨i,q⟩) := by
  let := Fintype.ofFinite (Cycles (G.lap i (positive i)))
  have h := Nat.card_congr (G.phaseSlots positive ⟨i,q⟩)
  rw [Nat.card_sigma] at h
  simpa only [Nat.card_fin,circuitDegree] using h

theorem circuit_census_vertices [Fintype I] (i : I) (q : Fin (w i).length) :
    let _ := Fintype.ofFinite (Cycles (G.lap i (positive i)))
    (∑ c : Cycles (G.lap i (positive i)), G.circuitDegree positive ⟨i,c⟩) =
      Nat.card {v : G.V // (⟨i,q⟩ : Tag w) ∈ G.used v} := by
  let := Fintype.ofFinite (Cycles (G.lap i (positive i)))
  exact (G.circuit_census positive i q).trans (Nat.card_congr (Projection.visitVertices G ⟨i,q⟩))

private noncomputable def circuitRectangle (j : G.FirstCircuits positive) :
    Fin (G.circuitDegree positive j) × Fin (w j.1).length ≃ Fin (G.circuitLength positive j) :=
  (WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.position (w j.1) (G.circuitDegree positive j)).trans
    (finCongr (WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.length _ _))

private def regroup :
    (Σ j : G.FirstCircuits positive, Fin (G.circuitDegree positive j) × Fin (w j.1).length) ≃
      (Σ t : Tag w, Σ c : Cycles (G.lap t.1 (positive t.1)), Fin (clock (G.lap t.1 (positive t.1)) c)) where
  toFun
    | ⟨⟨i,c⟩,k,q⟩ => ⟨⟨i,q⟩,c,k⟩
  invFun
    | ⟨⟨i,q⟩,c,k⟩ => ⟨⟨i,c⟩,k,q⟩
  left_inv := by rintro ⟨⟨i,c⟩,n,q⟩; rfl
  right_inv := by rintro ⟨⟨i,q⟩,c,n⟩; rfl

private noncomputable def circuitSlots : (Σ j, Fin (G.circuitLength positive j)) ≃ G.Visit :=
  (Equiv.sigmaCongrRight (fun j => (G.circuitRectangle positive j).symm)).trans
    ((G.regroup positive).trans ((Equiv.sigmaCongrRight (G.phaseSlots positive)).trans
      (Equiv.sigmaFiberEquiv G.phase)))

private theorem circuitSlots_pair (j : G.FirstCircuits positive)
    (n : Fin (G.circuitDegree positive j)) (q : Fin (w j.1).length) :
    G.circuitSlots positive ⟨j,G.circuitRectangle positive j (n,q)⟩ =
      G.next^[n.val * (w j.1).length + q.val] (G.circuitStart positive j).val := by
  let i := j.1
  let r := G.lap i (positive i)
  let returnPoint := (G.returnSlots positive i ⟨j.2,n⟩).val
  have evaluation : G.circuitSlots positive ⟨j,G.circuitRectangle positive j (n,q)⟩ =
      (G.next ^ q.val) returnPoint := by
    obtain ⟨t,c⟩ := j
    unfold circuitSlots
    rw [Equiv.trans_apply,Equiv.sigmaCongrRight_apply,Equiv.symm_apply_apply]
    rfl
  rw [evaluation,← G.next.iterate_eq_pow]
  have first : returnPoint = G.next^[n.val * (w i).length] (G.circuitStart positive j).val := by
    change (r^[n.val] (G.circuitStart positive j)).val = _
    rw [r.iterate_eq_pow]
    exact G.lap_pow_val i (positive i) n.val (G.circuitStart positive j)
  rw [first,Nat.add_comm,Function.iterate_add_apply]

/-- The circuits based at the first phase enumerate the original visits
in their cyclic order. -/
noncomputable def firstPhaseMarking : CircuitMarking G (G.FirstCircuits positive) where
  start j := (G.circuitStart positive j).val
  length := G.circuitLength positive
  closed := G.circuit_closes positive
  slots := G.circuitSlots positive
  slot_eq j k := by
    obtain ⟨⟨n,q⟩,rfl⟩ := (G.circuitRectangle positive j).surjective k
    have position : (G.circuitRectangle positive j (n,q)).val =
        n.val * (w j.1).length + q.val :=
      WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.position_val (w j.1) (G.circuitDegree positive j) n q
    exact (G.circuitSlots_pair positive j n q).trans
      (congrArg (fun t => G.next^[t] (G.circuitStart positive j).val) position.symm)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.circuit_detects
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.circuit_read
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.circuit_census_vertices
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.firstPhaseMarking
