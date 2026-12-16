import WellNestedWordProblem.RelativeSurfaceMaps.RankOneMaximum
import WellNestedWordProblem.RelativeSurfaceMaps.RigidMarkedPairs

/-! A maximal component cannot itself be rigid. It must either have
a relative cyclic splitting certificate or have the pants marking. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.RelativeSurfaceMaps.Relative

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E] {w : Multiword I E}
variable (M : Competitor w) (positive : ∀ i, 0 < (w i).length) (c : M.Components)

set_option maxHeartbeats 1600000 in
theorem noncyclic_component_splits_or_pants
    (maximal : ∀ N : Competitor w, (N.graph.eulerDefect : ℚ) / N.degree ≤
      (M.graph.eulerDefect : ℚ) / M.degree)
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i))
    (live : ∀ i, ¬ IsOfFinOrder (FreeGroup.mk (w i))) (rank : 2 ≤ Nat.card (M.ComponentAlphabet c)) :
    let _ := Classical.decEq (M.ComponentAlphabet c)
    let _ := Fintype.ofFinite (M.Marks positive c)
    let target := (M.graph.componentMarking positive c).basisTarget (M.graph.componentTree c)
    let original := fun i => (target i).toWord
    ∃ v, Represents original v ∧ Minimal v ∧ (RelativeAmalgam v ∨ RelativeHNN v ∨ PantsRows v) := by
  classical
  dsimp only
  let _ := Fintype.ofFinite (M.ComponentAlphabet c)
  let _ := Fintype.ofFinite (M.Marks positive c)
  let _ : Nonempty (M.Marks positive c) := M.component_marks_nonempty positive c
  let _ : Nontrivial (M.ComponentAlphabet c) := Finite.one_lt_card_iff_nontrivial.mp rank
  let target := (M.graph.componentMarking positive c).basisTarget (M.graph.componentTree c)
  let original := fun i => @FreeGroup.toWord (M.ComponentAlphabet c) (Classical.decEq _) (target i)
  have nonsplit : ¬ HasFreeSplitting original := M.component_nonsplit positive c reduced
  obtain ⟨v,rep,min⟩ := minimize original
  refine ⟨v,rep,min,?_⟩
  by_contra! rigid
  obtain ⟨coordinate,stem⟩ := rep
  choose g spelling using stem
  have reads (j : M.Marks positive c) :
      eval (v j) = (g j)⁻¹ * coordinate (target j) * g j := by
    simpa only [original,← mk_eval,FreeGroup.mk_toWord] using spelling j
  have uncut : ¬ HasFreeSplitting v := fun split => nonsplit
    (HasFreeSplitting.of_conjugate_equiv coordinate (fun j => ⟨g j,by
      rw [spelling j]
      group⟩) split)
  have nonempty (j : M.Marks positive c) : 0 < (v j).length := by
    apply List.length_pos_iff.mpr
    intro empty
    have dead : eval (v j) = 1 := by rw [empty]; rfl
    have unit : coordinate (target j) = 1 := by
      have hit := congrArg (fun x => g j * x * (g j)⁻¹) ((reads j).symm.trans dead)
      simpa [mul_assoc] using hit
    exact M.component_basisRim_ne_one positive c reduced j (coordinate.injective (unit.trans coordinate.map_one.symm))
  obtain ⟨R,strict⟩ := improvement_of_rigid_marking v min nonempty uncut rigid.1 rigid.2.1 rigid.2.2
  let guide : Hom target (fun j => eval (v j)) :=
    Hom.signedLabels _ _ coordinate.symm.toMonoidHom coordinate.symm.injective
      (fun _ => true) (fun j => (coordinate.symm (g j))⁻¹) (fun j => by
        have h := congrArg coordinate.symm (reads j)
        simpa only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, MulEquiv.symm_apply_apply,
          signed,ite_true,inv_inv] using h)
  let S := R.post guide 1 Nat.one_pos id_degree
  have edge := (M.graph.connectedPart c).eulerDefect_eq_basis_rank (M.graph.componentTree c)
  have contradiction := M.bound_component_replacement positive maximal reduced live S
  have defect : S.defect = R.defect := R.post_defect guide 1 Nat.one_pos id_degree
  have sheets : S.sheets = R.sheets := Nat.one_mul _
  change S.defect ≤ (S.sheets : ℤ) * (M.graph.connectedPart c).eulerDefect at contradiction
  rw [defect,sheets,edge] at contradiction
  exact (not_lt_of_ge contradiction) strict

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.noncyclic_component_splits_or_pants
