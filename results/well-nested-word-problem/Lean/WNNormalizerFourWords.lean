import WNNormalizerReduction
import WNNormalizerDetector

/-! A four-block identity in the ambient group recognizes, on any chosen
finite sample, the word problem of the quotient that controls the action.
No assumption is made that the quotient has its own well-nested grammar. -/
namespace WellNestedWordProblem.NormalizerReduction
open WellNestedWordProblem.FixedAction
variable {G : Type} [Group G]

theorem four_blocks (F K : Subgroup G) (norm : F≤Subgroup.normalizer (K:Set G)) (apart : Disjoint F K)
    (u v : F) (t : K) :
    (u:G)*(t:G)*(v:G)*(t:G)⁻¹=1 ↔ u*v=1 ∧ action F K norm u t=t := by
  constructor
  · intro eq
    have fk : (v:G)⁻¹*(t:G)⁻¹*(v:G)∈K :=
      (Subgroup.mem_normalizer_iff''.mp (norm v.property) _).mp (K.inv_mem t.property)
    have ueq : (u:G)=(t:G)*(v:G)⁻¹*(t:G)⁻¹ := by
      have h := congrArg (fun z : G => z*(t:G)*(v:G)⁻¹*(t:G)⁻¹) eq
      simpa [mul_assoc] using h
    have uv : (u:G)*(v:G)∈K := by rw [ueq]; simpa only [mul_assoc] using K.mul_mem t.property fk
    have bot : (u:G)*(v:G)∈(⊥ : Subgroup G) := apart.le_bot ⟨F.mul_mem u.property v.property,uv⟩
    have eq₁ : u*v=1 := Subtype.ext bot
    have inv : v=u⁻¹ := eq_inv_of_mul_eq_one_right eq₁
    refine ⟨eq₁,Subtype.ext ?_⟩
    change (u:G)*(t:G)*(u:G)⁻¹=(t:G)
    rw [inv] at eq
    exact mul_inv_eq_one.mp eq
  · rintro ⟨one,fix⟩
    have inv : v=u⁻¹ := eq_inv_of_mul_eq_one_right one
    rw [inv]
    exact mul_inv_eq_one.mpr (congrArg Subtype.val fix)

theorem finite_quotient_test (F K : Subgroup G) (norm : F≤Subgroup.normalizer (K:Set G)) (apart : Disjoint F K)
    (S : Finset F) : ∃ t : K, ∀ u∈S,∀ v : F,
    (u:G)*(t:G)*(v:G)*(t:G)⁻¹=1 ↔ u*v=1 ∧ QuotientGroup.mk' (almost (action F K norm)) u=1 := by
  obtain ⟨t,test⟩ := quotient_detector (action F K norm) S
  exact ⟨t,fun u hu v => (four_blocks F K norm apart u v t).trans (and_congr_right fun _ => test u hu)⟩

#print axioms finite_quotient_test
end WellNestedWordProblem.NormalizerReduction
