import WellNestedWordProblem.CubicalGeometry.PhysicalWallMultiplicity
import WNGeometryTriangleTrimming

/-! A wall that changes sign exactly once along a geodesic
separates its endpoints. Witnesses in disjoint windows give
distinct walls and therefore a linear separation bound. -/
namespace WellNestedWordProblem.Geometry.Walls

open WellNestedWordProblem.Geometry.TriangleCore
variable {W V : Type} {D : Distance V}

theorem separates_of_unique_crossing (side : W→V→Bool) (a : Arc D) (w : W) (k : ℕ)
    (valid : k<a.n) (hits : side w (a.v k)≠side w (a.v (k+1)))
    (once : ∀ i<a.n,side w (a.v i)≠side w (a.v (i+1)) → i=k) :
    w∈physicalSeparators side a.first a.last := by
  classical
  have before (i : ℕ) (hi : i≤k) : side w a.first=side w (a.v i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      refine (ih (by omega)).trans ?_
      by_contra neq
      have equality := once i (by omega) neq
      omega
  have after (i : ℕ) (hi : k+1 ≤ i) (terminate : i≤a.n) : side w (a.v (k+1))=side w (a.v i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases same : i+1=k+1
      · rw [same]
      · apply (ih (by omega) (by omega)).trans
        by_contra ne
        have eq := once i (by omega) ne
        omega
  have endEq := after a.n (by omega) le_rfl
  change side w (a.v (k+1))=side w a.last at endEq
  exact fun agree => hits ((before k le_rfl).symm.trans (agree.trans endEq.symm))

theorem linear_separation_of_single_crossing_windows (side : W→V→Bool) (a : Arc D) (J : ℕ)
    (finite : (physicalSeparators side a.first a.last).Finite)
    (witness : ∀ j : Fin (a.n/J),∃ (w : W) (k : ℕ), j.val*J≤k ∧ k<(j.val+1)*J ∧ k<a.n ∧
      side w (a.v k)≠side w (a.v (k+1)) ∧
      ∀ i<a.n,side w (a.v i)≠side w (a.v (i+1)) → i=k) :
    a.n/J≤(physicalSeparators side a.first a.last).ncard := by
  classical
  choose wall at_ lower upper valid crosses once using witness
  have inject : Function.Injective wall := by
    intro p q eq
    have hit : side (wall p) (a.v (at_ q))≠side (wall p) (a.v (at_ q+1)) := eq ▸ crosses q
    have same : at_ q=at_ p := once p _ (valid q) hit
    apply Fin.ext
    rcases lt_trichotomy p.val q.val with lt|equal|gt
    · have bound : (p.val+1)*J≤q.val*J := Nat.mul_le_mul_right J (Nat.succ_le_of_lt lt)
      have l := upper p
      have r := lower q
      omega
    · exact equal
    · have bound : (q.val+1)*J≤p.val*J := Nat.mul_le_mul_right J (Nat.succ_le_of_lt gt)
      have l := upper q
      have r := lower p
      omega
  have inc : Set.range wall⊆physicalSeparators side a.first a.last := by
    rintro _ ⟨p,rfl⟩
    exact separates_of_unique_crossing side a (wall p) (at_ p) (valid p) (crosses p) (once p)
  have count := Set.ncard_le_ncard inc finite
  rw [Set.ncard_range_of_injective inject,Nat.card_fin] at count
  exact count

end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.linear_separation_of_single_crossing_windows
