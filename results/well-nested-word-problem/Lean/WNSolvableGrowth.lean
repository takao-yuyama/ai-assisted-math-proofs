import WNExtensionGrowth
import WNPlaneCommensurator
import WNFreeIndex
import Mathlib.GroupTheory.Solvable

/-! For groups with a well-nested multiple context-free word problem,
every finitely generated virtually solvable subgroup is virtually cyclic. -/
namespace WellNestedWordProblem.SolvableGrowth
open PolynomialGrowth WNPlane WellNestedWordProblem.LocalGrowth
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

private theorem lower_derived (J : Subgroup G) (sub : J≤commutator G) (n : ℕ) :
    (derivedSeries J n).map J.subtype ≤ derivedSeries G (n+1) := by
  induction n with
  | zero => simpa only [Nat.zero_add,derivedSeries_zero,derivedSeries_one,←MonoidHom.range_eq_map,Subgroup.range_subtype] using sub
  | succ n ih =>
    rw [derivedSeries_succ J,Subgroup.map_commutator,derivedSeries_succ G (n+1)]
    exact Subgroup.commutator_mono ih ih

private theorem smaller (J : Subgroup G) (sub : J≤commutator G) {n : ℕ}
    (endAt : derivedSeries G (n+1)=⊥) : derivedSeries J n=⊥ := by
  apply le_bot_iff.mp
  intro x hx
  apply Subtype.ext
  have lift := lower_derived J sub n (Subgroup.mem_map_of_mem J.subtype hx)
  rw [endAt] at lift
  exact lift

theorem growth_at (n : ℕ) {G T : Type} [Group G] {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (endAt : derivedSeries G n=⊥) :
    HasPolynomialGrowth G := by
  classical
  let _ : Group.FG G := fg_of_marking m
  induction n generalizing G T with
  | zero =>
    have trivial (x : G) : x=1 := by
      have hx : x∈derivedSeries G 0 := Subgroup.mem_top _
      rw [endAt] at hx
      exact hx
    let _ : Subsingleton G := ⟨fun a b => (trivial a).trans (trivial b).symm⟩
    exact OMA.finite_case.1
  | succ n ih =>
    let f : G→*Abelianization G := Abelianization.of
    apply WellNestedWordProblem.ExtensionGrowth.growth m wp f
    · apply locally_polynomial_of_fg
      intro J sub fg
      let _ : Group.FG J := (Group.fg_iff_subgroup_fg J).mpr fg
      obtain ⟨U,v,⟨mv⟩⟩ := fg_marking J
      have wj := subgroup_word_problem m mv.letters mv.all J.subtype Subtype.val_injective
        J.subtype.map_one J.subtype.map_mul wp (val := v)
      exact ih mv wj (smaller J (by simpa [f,Abelianization.ker_of] using sub) endAt)
    · let _ : Group.FG (Abelianization G) := Group.fg_of_surjective (QuotientGroup.mk'_surjective (commutator G))
      exact (PolynomialGrowth.hasPolynomialGrowth_iff_isVirtuallyNilpotent (Abelianization G)).mpr (Group.IsNilpotent.isVirtuallyNilpotent inferInstance)

theorem solvable_growth {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) [Group.IsSolvable G] :
    HasPolynomialGrowth G := by
  obtain ⟨n,h⟩ := Group.IsSolvable.solvable (G:=G)
  exact growth_at n m wp h

theorem virtually_cyclic {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (H : Subgroup G) [H.FiniteIndex] [Group.IsSolvable H] : Group.IsVirtuallyCyclic G := by
  let _ : Group.FG G := fg_of_marking m
  obtain ⟨U,v,⟨mv⟩⟩ := fg_marking H
  have wh := subgroup_word_problem m mv.letters mv.all H.subtype Subtype.val_injective
    H.subtype.map_one H.subtype.map_mul wp (val := v)
  have vc := (polynomial_growth_iff_vc (solvable_growth mv wh) mv).mp wh
  obtain ⟨J,cyc,fin⟩ := vc.exists_isCyclic_and_finiteIndex
  refine ⟨J.map H.subtype,isCyclic_of_surjective _ (H.subtype.subgroupMap_surjective J),?_⟩
  constructor
  rw [Subgroup.index_map_subtype]
  exact Nat.mul_ne_zero fin.index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=H))

theorem classification {ev : T→G} (m : Marking ev)
    (virt : ∃ H : Subgroup G,H.FiniteIndex ∧ Group.IsSolvable H) :
    (WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1} ↔ ∃ H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H) ∧
    (WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1} ↔ Group.IsVirtuallyCyclic G) := by
  obtain ⟨H,fin,sol⟩ := virt
  have vc (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) := virtually_cyclic m wp H
  have pos (cyc : Group.IsVirtuallyCyclic G) := (virtually_nilpotent_iff_vc cyc.isVirtuallyNilpotent m).mpr cyc
  exact ⟨⟨fun wp => (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mp ((virtually_nilpotent_iff (vc wp).isVirtuallyNilpotent m).mp wp),
    fun fr => WellNestedWordProblem.Sufficiency.isWellNestedMCFL_of_isVirtuallyFree m ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mpr fr)⟩,⟨vc,pos⟩⟩

#print axioms classification
end WellNestedWordProblem.SolvableGrowth
