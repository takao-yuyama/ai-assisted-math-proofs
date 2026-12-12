import Edt0lWordProblem.Growth
import Edt0lWordProblem.GrowthFunction
import Mathlib.Tactic.Positivity

/-!
# Passing from the exchange bound to Cayley-ball growth
-/

namespace Edt0lWordProblem

open GromovPolynomialGrowth
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem powers_cover [DecidableEq G] {S : Set G} (h : S.Finite) (n : ℕ) :
    cayleyBall S n ⊆
      (↑((insert 1 (h.toFinset ∪ h.toFinset⁻¹)) ^ n : Finset G) : Set G) := by
  let T := insert 1 (h.toFinset ∪ h.toFinset⁻¹)
  have hits : ∀ l : List G, (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) → l.prod ∈ T ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro hl
      have hx : x ∈ T := by
        apply Finset.mem_insert_of_mem
        rcases hl x (by simp) with e|e
        · exact Finset.mem_union_left _ (h.mem_toFinset.mpr e)
        · exact Finset.mem_union_right _ (Finset.mem_inv.mpr ⟨_,h.mem_toFinset.mpr e,inv_inv _⟩)
      rw [List.length_cons,pow_succ', List.prod_cons]
      exact Finset.mem_mul.mpr ⟨x,hx,_,ih (fun y hy => hl _ (by simp [hy])),rfl⟩
  rintro _ ⟨l,len,word,rfl⟩
  exact Finset.pow_subset_pow_right (s := T) (by simp [T]) len (hits l word)

/-- Polynomial exchange bounds imply polynomial growth in the Cayley metric. -/
theorem HasPolynomialExchange.hasPolynomialGrowth [Group.FG G]
    (H : HasPolynomialExchange G) : HasPolynomialGrowth G := by
  classical
  obtain ⟨S,gen,h⟩ := Group.fg_iff.mp ‹Group.FG G›
  let T := insert 1 (h.toFinset ∪ h.toFinset⁻¹)
  obtain ⟨A,d,e⟩ := H.pow_card_le T
  refine ⟨S,h,gen,((A+1) * 2^d : ℕ),d,by positivity,?_⟩
  intro n hn
  have le : growthFunction S n ≤ (T ^ n).card := by
    simpa only [growthFunction, Set.ncard_coe_finset] using
      Set.ncard_le_ncard (powers_cover h n) (Finset.finite_toSet _)
  have le' : growthFunction S n ≤ ((A+1) * 2^d) * n^d := by
    rw [Nat.mul_assoc, ← Nat.mul_pow]
    exact le.trans ((e n).trans (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_left (by omega) d)))
  exact_mod_cast le'

end Edt0lWordProblem
