import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! Three or more positions of a sufficiently large syllable relation
must have a positive pumping increment. -/
namespace WNPlane.ShortCoset
variable {m : ℕ}

def active (e : Fin m→ℕ) := (List.finRange m).filter (fun i => 0<e i)

theorem three_active {C : ℕ} (len : 3≤m) (x y : Fin m→ℕ)
    (large : ∀i,3*C<x i) (sub : ∀i,y i≤x i) (small : (∑i,y i)≤C*m) :
    2<(active (fun i => x i-y i)).length := by
  classical
  by_contra! few
  let J := (Finset.univ : Finset (Fin m)).filter (fun i => 0<x i-y i)
  let K := (Finset.univ : Finset (Fin m)).filter (fun i => ¬0<x i-y i)
  have same : (active (fun i => x i-y i)).toFinset=J := by ext i; simp [active,J]
  have nd : (active (fun i => x i-y i)).Nodup := List.Nodup.filter _ (List.nodup_finRange m)
  have count : J.card≤2 := by rw [←same,List.toFinset_card_of_nodup nd]; exact few
  have whole : J.card+K.card=m := by
    simpa [J,K] using (Finset.univ : Finset (Fin m)).card_filter_add_card_filter_not (fun i => 0<x i-y i)
  have low : K.card*(3*C+1)≤∑i,y i := by
    calc K.card*(3*C+1) = ∑_i∈K,(3*C+1) := by simp
         _ ≤ ∑i∈K,y i := Finset.sum_le_sum (fun i h => by have := (Finset.mem_filter.mp h).2; have := large i; have := sub i; omega)
         _ ≤ ∑i,y i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
  have n : m≤3*K.card := by omega
  have v := Nat.mul_le_mul_left C n
  have nonempty : 0<K.card := by omega
  nlinarith

#print axioms three_active
end WNPlane.ShortCoset
