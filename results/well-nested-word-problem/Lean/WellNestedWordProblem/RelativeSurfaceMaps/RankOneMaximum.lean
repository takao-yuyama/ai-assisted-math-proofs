import WellNestedWordProblem.RelativeSurfaceMaps.CyclicComponentAnnuli
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralMultiplicity
import WellNestedWordProblem.RelativeSurfaceMaps.NormalizedMaximumExistence

/-! The rank-one components of an actual Wilton maximum supply annuli.
Only components of rank at least two require the relative splitting argument. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

namespace CyclicAnnuli

variable {I E : Type} [Fintype I] [Unique E] [DecidableEq E]

private theorem signed_power (x : FreeGroup E) :
    ∃ b : Bool, FreeGroup.of (default : E) ^ FreeGroup.norm x = signed b x := by
  let e := FreeGroup.equivIntOfUnique (α := E)
  obtain ⟨k,hk⟩ : ∃ k : ℤ, FreeGroup.of (default : E) ^ k = x := ⟨e x,e.left_inv x⟩
  rw [← hk]
  cases k with
  | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, FreeGroup.norm_of_pow]
      exact ⟨true,rfl⟩
  | negSucc k =>
      rw [zpow_negSucc, FreeGroup.norm_inv_eq, FreeGroup.norm_of_pow]
      exact ⟨false,by simp [signed]⟩

theorem admissible_of_singleton_basis (rim : I → FreeGroup E)
    (live : ∀ i, rim i ≠ 1) (many : 2 ≤ ∑ i, FreeGroup.norm (rim i)) :
    Nonempty (Admissible rim) := by
  classical
  let g := FreeGroup.of (default : E)
  let n (i : I) := FreeGroup.norm (rim i)
  have positive (i : I) : 0 < n i :=
    Nat.pos_of_ne_zero (fun h => live i (FreeGroup.norm_eq_zero.mp h))
  obtain ⟨S⟩ := admissible_of_powers n g
    (FreeGroup.equivIntOfUnique (α := E)).symm.injective positive many
  choose direction reads using fun i => signed_power (rim i)
  let guide : Hom rim (fun i => g ^ n i) :=
    Hom.signedLabels _ _ (MonoidHom.id _) Function.injective_id direction (fun _ => 1)
      (fun i => by simpa only [MonoidHom.id_apply,one_mul,inv_one,mul_one] using reads i)
  exact ⟨S.post guide 1 Nat.one_pos id_degree⟩

end CyclicAnnuli
end WellNestedWordProblem.RelativeSurfaceMaps.Relative

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.RelativeSurfaceMaps.Relative

variable {I E : Type} [Fintype I] {w : Multiword I E} (M : Competitor w)
variable (positive : ∀ i, 0 < (w i).length) (c : M.Components)

theorem component_admissible_of_rank_one (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i))
    (rank : Nat.card (M.ComponentAlphabet c) = 1) :
    Nonempty (Admissible ((M.graph.componentMarking positive c).basisTarget (M.graph.componentTree c))) := by
  classical
  let _ := Fintype.ofFinite (M.Marks positive c)
  let _ := Fintype.ofFinite (M.ComponentAlphabet c)
  have one : Fintype.card (M.ComponentAlphabet c) = 1 := by rwa [← Nat.card_eq_fintype_card]
  let _ := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp one)
  exact CyclicAnnuli.admissible_of_singleton_basis _
    (M.component_basisRim_ne_one positive c reduced) (M.component_two_le_total_basis_norm positive c reduced)

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing WellNestedWordProblem.SurfaceGraph.Polygon

/-- The local alternatives at the maximum are only required for components
of rank at least two. -/
def NoncyclicMaximalComponentAlternatives : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq E] {w : Multiword I E}
    (M : Competitor w) (positive : ∀ i, 0 < (w i).length)
    (_reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i)),
    (∀ C : Competitor w, (C.graph.eulerDefect : ℚ) / C.degree ≤
      (M.graph.eulerDefect : ℚ) / M.degree) →
    ∀ c : M.Components, 2 ≤ Nat.card (M.ComponentAlphabet c) →
      let _ := Classical.decEq (M.ComponentAlphabet c)
      let rim := (M.graph.componentMarking positive c).basisTarget (M.graph.componentTree c)
      (¬ HasFreeSplitting (fun j => (rim j).toWord)) →
      Nonempty (Admissible rim) ∨
        ∃ R : FreePairFamily rim,
          (R.sheets : ℤ) * (M.graph.connectedPart c).eulerDefect < R.defect

theorem existence_of_noncyclic_component_alternatives
    (alternative : NoncyclicMaximalComponentAlternatives) : Existence := by
  apply existence_of_maximal_component_alternatives
  intro I E finiteI finiteE eqE w M positive reduced maximal c
  by_cases h : 2 ≤ Nat.card (M.ComponentAlphabet c)
  · exact alternative M positive reduced maximal c h
  · dsimp only
    intro _
    let _ : Nonempty (M.ComponentAlphabet c) := M.componentAlphabet_nonempty positive c reduced
    have rankPositive : 0 < Nat.card (M.ComponentAlphabet c) := Nat.card_pos
    exact Or.inl (M.component_admissible_of_rank_one positive c reduced (by omega))

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.CyclicAnnuli.admissible_of_singleton_basis
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.component_admissible_of_rank_one
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.existence_of_noncyclic_component_alternatives
