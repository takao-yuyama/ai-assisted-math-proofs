import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Defs

/-! Rank in the right regular representation of a finite monoid. Equal
prefix values at two cuts and the first block after the first cut determine
the intervening idempotent when the rank has stabilized. -/
namespace WellNestedWordProblem.Factorization
variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M]

def ideal (a : M) := Finset.univ.image (fun x : M => x*a)
def rank (a : M) := (ideal a).card

theorem ideal_subset (a b : M) : ideal (a*b) ⊆ ideal b := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨x*a,Finset.mem_univ _,mul_assoc _ _ _⟩

theorem rank_right (a b : M) : rank (a*b)≤rank b := Finset.card_le_card (ideal_subset a b)

theorem rank_left (a b : M) : rank (a*b)≤rank a := by
  have eq : ideal (a*b)=(ideal a).image (·*b) := by
    ext z
    simp [ideal,Finset.mem_image,mul_assoc]
  unfold rank
  rw [eq]
  exact Finset.card_image_le

theorem rank_le_card (a : M) : rank a≤Fintype.card M := by
  apply Finset.card_le_univ

theorem section_of_rank (p b : M) (same : rank b≤rank (p*b)) : ∃ y : M, y*p*b=b := by
  have eq := Finset.eq_of_subset_of_card_le (ideal_subset p b) same
  have mem : b∈ideal (p*b) := eq ▸ Finset.mem_image.mpr ⟨1,Finset.mem_univ _,one_mul _⟩
  obtain ⟨y,_,h⟩ := Finset.mem_image.mp mem
  exact ⟨y,by simpa [mul_assoc] using h⟩

/-- A normalized segment starts in the same principal ideal and returns to
the same prefix. Its value is entirely determined by that prefix and the
first block, and is an idempotent of the original monoid. -/
theorem segment_idempotent (p b : M) (same : rank b≤rank (p*b)) :
    ∃ e : M, ∀ t : M, (∃ z, t=b*z) → p*t=p → t=e ∧ t*t=t := by
  obtain ⟨y,hy⟩ := section_of_rank p b same
  refine ⟨y*p,?_⟩
  intro t factor fixed
  have lift : y*p*t=t := by obtain ⟨z,rfl⟩ := factor; rw [←mul_assoc (y*p),hy]
  have value : t=y*p := by rw [←lift, mul_assoc,fixed]
  exact ⟨value,by conv_lhs => lhs; rw [value]
                  exact lift⟩

#print axioms segment_idempotent
end WellNestedWordProblem.Factorization
