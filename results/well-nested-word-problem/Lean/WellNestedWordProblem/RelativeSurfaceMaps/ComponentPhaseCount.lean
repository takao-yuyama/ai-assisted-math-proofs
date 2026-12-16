import WellNestedWordProblem.RelativeSurfaceMaps.ComponentTreeRims
import WellNestedWordProblem.RelativeSurfaceMaps.RestrictedWhiteheadLinks

/-! The count of a peripheral phase on a component is the exact sum
of its marked covering degrees, using the same marks as the relative
map to the original free pair. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open Function WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Seam
open scoped BigOperators

variable {I E : Type} [Fintype I] {w : Multiword I E}
variable (M : Competitor w) (positive : ∀ i, 0 < (w i).length)
variable (c : M.Components)

local notation "G" => M.graph
local notation "H" => PeripheralGraph.connectedPart M.graph c

private abbrev LocalReturns (i : I) :=
  {j : Cycles ((G).lap i (positive i)) //
    component (G).src (G).dst ((G).vertex ((G).circuitStart positive ⟨i,j⟩).val) = c}

private noncomputable def localReturnMarks (i : I) :
    M.LocalReturns positive c i ≃ Ends (M.componentTreeMap positive c).port i where
  toFun j := ⟨⟨⟨i,j.val⟩,j.property⟩,rfl⟩
  invFun := by
    rintro ⟨⟨⟨j,r⟩,h⟩,landing⟩
    change j = i at landing
    subst j
    exact ⟨r,h⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨j,r⟩,h⟩,landing⟩
    change j = i at landing
    subst j
    rfl

private noncomputable def localPhaseSlots (i : I) (q : Fin (w i).length) :
    (Σ j : M.LocalReturns positive c i, Fin ((G).circuitDegree positive ⟨i,j.val⟩)) ≃
      (H).AtPhase ⟨i,q⟩ := by
  let r := (G).lap i (positive i)
  let e : (Σ j : Cycles r, Fin (clock r j)) ≃ (G).FirstVisits i (positive i) :=
    Equiv.ofBijective _ (tick_bijective r)
  let t : Tag w := ⟨i,q⟩
  let a := (G).advance q.val (firstTag w i (positive i)) t
    ((congrFun ((cyclicNext w).iterate_eq_pow q.val) _).symm.trans
      (first_advance_tag i (positive i) q))
  let S : Set (G).V := {v | component (G).src (G).dst v = c}
  let incl : (Σ j : M.LocalReturns positive c i, Fin ((G).circuitDegree positive ⟨i,j.val⟩)) ≃
      {p : (Σ j : Cycles r, Fin (clock r j)) // (G).vertex ((G).circuitStart positive ⟨i,p.1⟩).val ∈ S} :=
    { toFun := fun p => ⟨⟨p.1.val,p.2⟩,p.1.property⟩
      invFun := fun p => ⟨⟨p.val.1,p.property⟩,p.val.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have region (p : Σ j : Cycles r, Fin (clock r j)) :
      (G).vertex ((G).circuitStart positive ⟨i,p.1⟩).val ∈ S ↔
        (G).vertex ((e.trans a) p).val ∈ S := by
    have eq : (e p).val = (G).next^[p.2.val * (w i).length] ((G).circuitStart positive ⟨i,p.1⟩).val := by
      have step := congrFun (r.iterate_eq_pow p.2.val) (base r p.1)
      exact (congrArg Subtype.val step).trans
        ((G).lap_pow_val i (positive i) p.2.val ((G).circuitStart positive ⟨i,p.1⟩))
    change (G).vertex ((G).circuitStart positive ⟨i,p.1⟩).val ∈ S ↔
      (G).vertex (((G).next ^ q.val) (e p).val) ∈ S
    rw [← (G).next.iterate_eq_pow]
    exact (((G).vertex_iterate_mem S ((G).componentClosed c) _ _).trans
      (Iff.of_eq (congrArg (fun s : (G).Visit => (G).vertex s ∈ S) eq.symm))).trans
      ((G).vertex_iterate_mem S ((G).componentClosed c) (e p).val q.val)
  let rearrange : {u : (G).AtPhase t // (G).vertex u.val ∈ S} ≃ (H).AtPhase t :=
    { toFun := fun u => ⟨⟨u.val.val,u.property⟩,u.val.property⟩
      invFun := fun u => ⟨⟨u.val.val,u.property⟩,u.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact incl.trans (((e.trans a).subtypeEquiv region).trans rearrange)

theorem component_phase_count (i : I) (q : Fin (w i).length) :
    let _ := Fintype.ofFinite (M.Marks positive c)
    Nat.card {u : (H).V // (⟨i,q⟩ : Tag w) ∈ (H).used u} =
      total (M.componentTreeMap positive c).port (M.componentTreeMap positive c).degree i := by
  classical
  let _ := Fintype.ofFinite (M.Marks positive c)
  let _ := Fintype.ofFinite (Cycles ((G).lap i (positive i)))
  let e := M.localPhaseSlots positive c i q
  have count := Nat.card_congr (e.trans (Projection.visitVertices (H) ⟨i,q⟩))
  rw [Nat.card_sigma] at count
  simp only [Nat.card_fin] at count
  dsimp only
  rw [← count, sum_over]
  refine Fintype.sum_equiv (M.localReturnMarks positive c i) _ _ (fun j => ?_)
  exact (M.componentTreeMap_degree positive c ⟨⟨i,j.val⟩,j.property⟩).symm

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.component_phase_count
