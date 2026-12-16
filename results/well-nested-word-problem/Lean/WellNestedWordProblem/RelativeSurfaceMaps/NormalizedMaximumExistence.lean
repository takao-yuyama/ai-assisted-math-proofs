import WellNestedWordProblem.RelativeSurfaceMaps.LocalIrreducibilityCriterion
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiFamilyComparison
import WellNestedWordProblem.RelativeSurfaceMaps.NormalizedRoots

/-! Reduce the exact relative surface existence statement to the
local alternatives at the components of an actual maximum. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Seam

private noncomputable def initialFamily {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]
    [Nontrivial E] (w : Multiword I E) (unsplit : ¬ HasFreeSplitting w) :
    FreePairFamily (fun i => FreeGroup.mk (w i)) where
  Parts := Unit
  Alphabet _ := E
  nontrivialAlphabet _ := inferInstance
  Boundary _ := I
  rim _ i := FreeGroup.mk (w i)
  map _ := Hom.signedLabels (fun i => FreeGroup.mk (w i)) (fun i => FreeGroup.mk (w i))
    (MonoidHom.id _) Function.injective_id (fun _ => true) (fun _ => 1) (fun _ => by simp [signed])
  irreducible _ := by
    intro split
    apply unsplit
    apply HasFreeSplitting.of_conjugate_equiv (MulEquiv.refl _) _ split
    intro j
    exact ⟨1,by simp only [MulEquiv.refl_apply,inv_one,mul_one,one_mul,← mk_eval,FreeGroup.mk_toWord]⟩
  sheets := 1
  positive := Nat.one_pos
  uniform i := by
    classical
    let f : (Σ _ : Unit, I) → I := Sigma.snd
    let unique : Unique (Ends f i) := {
      default := ⟨⟨(),i⟩,rfl⟩
      uniq := by rintro ⟨⟨⟨⟩,j⟩,site⟩; change j = i at site; subst j; rfl }
    let _ := unique
    change total f (fun _ => 1) i = 1
    rw [sum_over]
    simp

/-- The identity free-pair family provides a competitor at any
cyclically reduced marking of a relatively indecomposable pair. -/
theorem exists_maximum_for_reduced {I E : Type} [Fintype I] [Fintype E] [DecidableEq E] [Nontrivial E]
    (w : Multiword I E) (nonempty : ∀ i, w i ≠ []) (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i))
    (live : ∀ i, ¬ IsOfFinOrder (FreeGroup.mk (w i))) (unsplit : ¬ HasFreeSplitting w) :
    ∃ M : Competitor w, ∀ C : Competitor w,
      (C.graph.eulerDefect : ℚ) / C.degree ≤ (M.graph.eulerDefect : ℚ) / M.degree := by
  have support := support_of_nonsplit (fun h => unsplit (free_splitting (Represents.refl w) h))
  obtain ⟨i,d,here,_⟩ := support (Classical.arbitrary E)
  obtain ⟨k,_⟩ := List.mem_iff_get.mp here
  obtain ⟨C,_,_⟩ := (initialFamily w unsplit).realize_origami_competitor (word := w)
    (fun _ => rfl) live reduced nonempty
  exact exists_maximal_competitor ⟨i,k⟩ ⟨C⟩

/-- The local input required by the origami argument. The freeness
condition in the body refers to the actual marks on the component. -/
def MaximalComponentAlternatives : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq E] {w : Multiword I E}
    (M : Competitor w) (positive : ∀ i, 0 < (w i).length)
    (_reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i)),
    (∀ C : Competitor w, (C.graph.eulerDefect : ℚ) / C.degree ≤
      (M.graph.eulerDefect : ℚ) / M.degree) →
    ∀ c : M.Components,
      let _ := Classical.decEq (M.ComponentAlphabet c)
      let rim := (M.graph.componentMarking positive c).basisTarget (M.graph.componentTree c)
      (¬ HasFreeSplitting (fun j => (rim j).toWord)) →
      Nonempty (Admissible rim) ∨
        ∃ R : FreePairFamily rim,
          (R.sheets : ℤ) * (M.graph.connectedPart c).eulerDefect < R.defect

/-- The sufficient local alternatives give the same
`Relative.Existence` used by the classification. -/
theorem existence_of_maximal_component_alternatives
    (alternative : MaximalComponentAlternatives) : Existence := by
  classical
  intro H I E groupH finiteI finiteE eqE enough u target nonunit unsplit
  let w : Multiword I E := fun i => AxisCore.cyclicWord (u (target i))
  let stem (i : I) := AxisCore.conjugator (u (target i))
  have spelling (i : I) : u (target i) = stem i * FreeGroup.mk (w i) * (stem i)⁻¹ :=
    AxisCore.normalized _
  have positive (i : I) : 0 < (w i).length :=
    AxisCore.positive_word _ (fun dead => nonunit i (u.injective (dead.trans u.map_one.symm)))
  have reduced (i : I) : FreeGroup.IsCyclicallyReduced (w i) := AxisCore.cyclically_reduced _
  have live (i : I) : ¬ IsOfFinOrder (FreeGroup.mk (w i)) := by
    intro finite
    have dead := (isOfFinOrder_iff_eq_one _).mp finite
    apply nonunit i
    apply u.injective
    simpa only [dead, mul_one,mul_inv_cancel, map_one] using spelling i
  have cannot : ¬ HasFreeSplitting w := by
    intro split
    apply unsplit
    apply HasFreeSplitting.of_conjugate_equiv (MulEquiv.refl _) _ split
    intro j
    exact ⟨stem j,by simpa only [MulEquiv.refl_apply,← mk_eval,FreeGroup.mk_toWord] using spelling j⟩
  obtain ⟨M,maximal⟩ := exists_maximum_for_reduced w
    (fun i => List.length_pos_iff.mp (positive i)) reduced live cannot
  obtain ⟨source⟩ := M.admissible_of_local_alternatives positive maximal reduced live
    (fun c => alternative M positive reduced maximal c (M.component_nonsplit positive c reduced))
  let guide : Hom target (fun i => FreeGroup.mk (w i)) :=
    Hom.signedLabels _ _ u.symm.toMonoidHom u.symm.injective
      (fun _ => true) (fun i => (u.symm (stem i))⁻¹) (by
        intro i
        have based : FreeGroup.mk (w i) = (stem i)⁻¹ * u (target i) * stem i := by
          rw [spelling i]
          group
        simpa only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, MulEquiv.symm_apply_apply,
          signed, ite_true, inv_inv] using congrArg u.symm based)
  exact ⟨source.post guide 1 Nat.one_pos (fun i => id_degree i)⟩

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.exists_maximum_for_reduced
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.existence_of_maximal_component_alternatives
