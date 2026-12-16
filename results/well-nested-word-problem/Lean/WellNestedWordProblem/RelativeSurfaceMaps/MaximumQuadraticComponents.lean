import WellNestedWordProblem.RelativeSurfaceMaps.TerminalSurfaceAlternative
import WellNestedWordProblem.RelativeSurfaceMaps.MaximumExcludesRigid
import Mathlib.GroupTheory.Perm.Basic

/-! The geometric alternative is forced at every noncyclic component
of the actual maximum. The essential family is based at its original
peripheral elements. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.RelativeSurfaceMaps.Relative WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

private theorem free_nonabelian {E : Type} [Nontrivial E] : ¬ IsMulCommutative (FreeGroup E) := by
  intro commutative
  obtain ⟨x,y,ne⟩ := exists_pair_ne E
  let s := Equiv.swap (0 : Fin 3) 1
  let t := Equiv.swap (1 : Fin 3) 2
  have distinctValue : (s * t) (0 : Fin 3) ≠ (t * s) (0 : Fin 3) := by decide
  have different : s * t ≠ t * s := fun eq =>
    distinctValue (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) eq)
  classical
  let f : FreeGroup E →* Equiv.Perm (Fin 3) := FreeGroup.lift (fun a => if a = x then s else t)
  have eq := congrArg f (isMulCommutative_iff.mp commutative (FreeGroup.of x) (FreeGroup.of y))
  apply different
  simpa only [f,map_mul,FreeGroup.lift_apply_of,ite_true,ite_false,ne.symm] using eq

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E] {w : Multiword I E}
variable (M : Competitor w) (positive : ∀ i, 0 < (w i).length) (c : M.Components)

set_option maxHeartbeats 2000000 in
theorem noncyclic_component_quadratic
    (maximal : ∀ N : Competitor w, (N.graph.eulerDefect : ℚ) / N.degree ≤
      (M.graph.eulerDefect : ℚ) / M.degree)
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i))
    (live : ∀ i, ¬ IsOfFinOrder (FreeGroup.mk (w i))) (rank : 2 ≤ Nat.card (M.ComponentAlphabet c)) :
    Nonempty (QuadraticFamily ((M.graph.componentMarking positive c).basisTarget (M.graph.componentTree c))) := by
  classical
  let X := M.ComponentAlphabet c
  let _ : Fintype X := Fintype.ofFinite _
  let _ : DecidableEq X := Classical.decEq _
  let _ : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp rank
  let _ : Fintype (M.Marks positive c) := Fintype.ofFinite _
  let a := (M.graph.componentMarking positive c).basisTarget (M.graph.componentTree c)
  obtain ⟨v,rep,_,kind⟩ := M.noncyclic_component_splits_or_pants positive c maximal reduced live rank
  obtain ⟨coordinate,travel⟩ := rep
  choose turn reads using travel
  have spelling (p : M.Marks positive c) : eval (v p) = (turn p)⁻¹ * coordinate (a p) * turn p := by
    simpa only [a,← mk_eval,FreeGroup.mk_toWord] using reads p
  have uncut : ¬ HasFreeSplitting v := by
    intro split
    apply M.component_nonsplit positive c reduced
    apply HasFreeSplitting.of_conjugate_equiv coordinate _ split
    intro j
    refine ⟨turn j,?_⟩
    rw [reads]
    group
  have livePort (p : M.Marks positive c) : eval (v p) ≠ 1 := by
    intro gone
    have body := congrArg (fun x => turn p * x * (turn p)⁻¹) ((spelling p).symm.trans gone)
    have kills : coordinate (a p) = 1 := by simpa [mul_assoc] using body
    exact M.component_basisRim_ne_one positive c reduced p
      (coordinate.injective (kills.trans coordinate.map_one.symm))
  let transport : Hom a (fun p => eval (v p)) :=
    Hom.signedLabels _ _ coordinate.symm.toMonoidHom coordinate.symm.injective
      (fun _ => true) (fun j => (coordinate.symm (turn j))⁻¹) (fun j => by
        have read := congrArg coordinate.symm (spelling j)
        simpa only [MulEquiv.coe_toMonoidHom,map_mul,map_inv,MulEquiv.symm_apply_apply,
          signed,ite_true,inv_inv] using read)
  have outcome : Nonempty (QuadraticFamily (fun p => eval (v p))) ∨
      ∃ S : FreePairFamily (fun p => eval (v p)), (S.sheets : ℤ) * ((Nat.card X : ℤ) - 1) < S.defect := by
    rcases kind with amalgam | hnn | pants
    · exact family_or_improvement_from_explicit_splitting v livePort free_nonabelian uncut (.inl amalgam)
    · exact family_or_improvement_from_explicit_splitting v livePort free_nonabelian uncut (.inr hnn)
    · exact Or.inl ((Pants.powered_model v livePort uncut pants).quadratic
        (fun j finite => livePort j ((isOfFinOrder_iff_eq_one _).mp finite)))
  rcases outcome with family | improvement
  · obtain ⟨F⟩ := family
    exact ⟨F.post transport 1 Nat.one_pos id_degree⟩
  · obtain ⟨T,strict⟩ := improvement
    let N := T.post transport 1 Nat.one_pos id_degree
    have bound := M.bound_component_replacement positive maximal reduced live N
    have rank_eq := (M.graph.connectedPart c).eulerDefect_eq_basis_rank (M.graph.componentTree c)
    have defect : N.defect = T.defect := T.post_defect transport 1 Nat.one_pos id_degree
    have sheets : N.sheets = T.sheets := Nat.one_mul _
    change N.defect ≤ (N.sheets : ℤ) * (M.graph.connectedPart c).eulerDefect at bound
    rw [defect,sheets,rank_eq] at bound
    exact ((not_lt_of_ge bound) strict).elim

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.noncyclic_component_quadratic
