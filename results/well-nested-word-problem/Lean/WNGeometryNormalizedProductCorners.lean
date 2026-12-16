import WNGeometryBetweenFactors

/-! Normalize a product whose allowed factor sets are stable under
the two adjacent intersection subgroups. The same normalization
handles two alternating factors and an extra initial factor. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.BrokenGeodesic
variable {G T : Type} [GroupLaw G] {ev : T → G}
attribute [local instance] Electric.Combing.toGroup

def JunctionBound (m : Marking ev) (H J : Subgroup G) (K : ℕ) : Prop :=
  ∀ h ∈ H, ∀ j ∈ J,
    (∀ k ∈ H ⊓ J, (wordDistance m).d 1 h ≤ (wordDistance m).d k h) →
      (wordDistance m).d 1 h+(wordDistance m).d 1 j ≤ (wordDistance m).d h j+K

theorem JunctionBound.mono {m : Marking ev} {H J : Subgroup G} {K K' : ℕ}
    (bound : JunctionBound m H J K) (inc : K ≤ K') : JunctionBound m H J K' :=
  fun h hh j hj shortest => (bound h hh j hj shortest).trans (Nat.add_le_add_left inc _)

/-- Choose shortest representatives at each junction while
preserving each allowed factor set and the product. -/
theorem normalized_product_corners (m : Marking ev) (H : ℕ → Subgroup G)
    (allowed : ℕ → Set G) (n K : ℕ) (f : ℕ → G)
    (input : ∀ i<n, f i∈allowed i) (inc : ∀ i<n, allowed i ⊆ H i)
    (moveLeft : ∀ i, i+1 < n → ∀ x ∈ allowed (i+1), ∀ k ∈ H i ⊓ H (i+1), k*x∈allowed (i+1))
    (moveRight : ∀ i, i+1 < n → ∀ x ∈ allowed i, ∀ k ∈ H i ⊓ H (i+1), x*k∈allowed i)
    (turn : ∀ i, i+2 ≤ n → JunctionBound m (H i) (H (i+1)) K) :
    ∃ v : ℕ → G, orderedPrefix v n=orderedPrefix f n ∧ (∀ i<n, v i∈allowed i) ∧
      Corners (wordDistance m) (orderedPrefix v) (fun _ => K) n := by
  let I (i : ℕ) := H i ⊓ H (i+1)
  obtain ⟨k,root,last,member,minimize⟩ := normalized_junctions m I f n
  let v (i : ℕ) := (k i)⁻¹*f i*k (i+1)
  have invRun (i) : (k (i+1))⁻¹ ∈ I i := (I i).inv_mem (member i)
  have normalized (i : ℕ) (hi : i<n) : v i∈allowed i := by
    have left : (k i)⁻¹*f i∈allowed i := by
      cases i with
      | zero => simpa only [root,inv_one,one_mul] using input 0 hi
      | succ j => exact moveLeft j hi _ (input _ hi) _ (invRun j)
    by_cases lastIndex : i+1=n
    · simpa only [v,lastIndex,last,mul_one] using left
    · exact moveRight i (by omega) _ left _ (member i)
  have product : orderedPrefix v n=orderedPrefix f n := by
    rw [show orderedPrefix v n = orderedPrefix f n*k n from ordered_prefix_of_junction_change f k root n,
      last,mul_one]
  refine ⟨v,product,normalized,normalized_factors_give_corners m K v n ?_⟩
  intro i hi
  have minIn : ∀ j ∈ I i, (wordDistance m).d 1 (v i) ≤ (wordDistance m).d 1 (v i*j) :=
    minimize i (by omega)
  exact turn i hi _ ((H i).inv_mem (inc i (by omega) (normalized i (by omega))))
    _ (inc (i+1) (by omega) (normalized (i+1) (by omega)))
    (nearest_inverse_of_right_coset m (I i) minIn)

/-- Left and right multiplication by an element of the intersection preserve
a refined factor and the condition that it lies outside the other factor. -/
theorem refined_factor_move {A B V : Subgroup G} (contains : A⊓B≤V) {x k : G}
    (allowed : x∈V ∧ x∉B) (hk : k∈A⊓B) :
    (k*x∈V ∧ k*x∉B) ∧ (x*k∈V ∧ x*k∉B) := by
  have inV : k∈V := contains hk
  refine ⟨⟨V.mul_mem inV allowed.1,?_⟩,⟨V.mul_mem allowed.1 inV,?_⟩⟩
  · intro hit
    have take := B.mul_mem (B.inv_mem hk.2) hit
    rw [inv_mul_cancel_left] at take
    exact allowed.2 take
  · intro hit
    have take := B.mul_mem hit (B.inv_mem hk.2)
    rw [mul_assoc,mul_inv_cancel,mul_one] at take
    exact allowed.2 take

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.normalized_product_corners
