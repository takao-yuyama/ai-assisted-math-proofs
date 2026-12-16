import WNFixedAction
import Mathlib.GroupTheory.CosetCover

/-! On any given finite subset of an acting group, one point of the acted-on
group tests membership in the subgroup of almost-trivial automorphisms. -/
open scoped Pointwise
namespace WellNestedWordProblem.FixedAction
variable {F K : Type} [Group F] [Group K]

private theorem detect_subgroups {I : Type} [Finite I] (A : I → Subgroup K) :
    ∃ t : K, ∀ i, t∈A i ↔ (A i).FiniteIndex := by
  classical
  let good := {i : I // (A i).FiniteIndex}
  let bad := {i : I // ¬ (A i).FiniteIndex}
  let _ : Fintype bad := Fintype.ofFinite _
  let J := ⨅ i : good, A i.val
  let _ : J.FiniteIndex := Subgroup.finiteIndex_iInf (fun i : good => i.property)
  let B (i : bad) := (A i.val).subgroupOf J
  have avoid : ∃ t : J, ∀ i : bad, t∉B i := by
    by_contra! covered
    have cover : (⋃ i ∈ (Finset.univ : Finset bad), (1 : J) • (B i : Set J)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      obtain ⟨i,hi⟩ := covered t
      simp only [one_smul,Finset.mem_univ,Set.iUnion_true,Set.mem_iUnion]
      exact ⟨i,hi⟩
    obtain ⟨i,_,fin⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover cover
    have _ : ((B i).map J.subtype).FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
      exact mul_ne_zero fin.index_ne_zero J.index_ne_zero_of_finite
    apply i.property
    apply Subgroup.finiteIndex_of_le (H := (B i).map J.subtype)
    rw [show B i = (A i.val).subgroupOf J from rfl,Subgroup.subgroupOf_map_subtype]
    exact inf_le_left
  obtain ⟨t,ht⟩ := avoid
  refine ⟨t.val,fun i => ⟨fun hi => ?_,fun hi => ?_⟩⟩
  · by_contra hn
    exact ht ⟨i,hn⟩ hi
  · exact Subgroup.mem_iInf.mp t.property (⟨i,hi⟩ : good)

theorem finite_detector (ρ : F →* MulAut K) (S : Finset F) :
    ∃ t : K, ∀ g∈S, ρ g t=t ↔ g∈almost ρ := by
  obtain ⟨t,ht⟩ := detect_subgroups (fun i : S => fixed (ρ i.val))
  exact ⟨t,fun g hg => ht ⟨g,hg⟩⟩

theorem quotient_detector (ρ : F →* MulAut K) (S : Finset F) :
    ∃ t : K, ∀ g∈S, ρ g t=t ↔ QuotientGroup.mk' (almost ρ) g=1 := by
  obtain ⟨t,ht⟩ := finite_detector ρ S
  exact ⟨t,fun g hg => (ht g hg).trans (QuotientGroup.eq_one_iff g).symm⟩

#print axioms finite_detector
#print axioms quotient_detector
end WellNestedWordProblem.FixedAction
