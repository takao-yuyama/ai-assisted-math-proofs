import WNGeometryPolygonTracking

/-! Four-point estimates for a chain with zero corner defect.
Only its interior links must be long, so the endpoints may lie
arbitrarily close to the first and last changes of piece. -/
namespace WellNestedWordProblem.Geometry.BrokenGeodesic

open WellNestedWordProblem.Geometry.TriangleCore
open scoped BigOperators
noncomputable section

variable {V : Type} {D : Distance V}

def LongInteriorLinks (D : Distance V) (C : ℕ) (p : ℕ→V) (n : ℕ) : Prop :=
  ∀ i, 0 < i → i+1 < n → 3*C < 2*D.d (p i) (p (i+1))

theorem straight_prefix_bound (C : ℕ) (hyp : Rips.FourPoint D C) (p : ℕ→V) (n : ℕ)
    (turns : Corners D p (fun _ => 0) n) (long : LongInteriorLinks D C p n)
    (i : ℕ) (hi : i<n) :
    D.d (p 0) (p i)+D.d (p i) (p (i+1))≤D.d (p 0) (p (i+1))+C := by
  induction i with
  | zero => rw [D.refl]; omega
  | succ j ih =>
    cases j with
    | zero =>
      have exactCorner := turns 0 (by omega)
      exact exactCorner.trans (Nat.add_le_add_left (Nat.zero_le C) _)
    | succ j =>
      have prev := ih (by omega)
      have next := turns (j+1) (by omega)
      have width := long (j+1) (by omega) (by omega)
      have four := hyp (p 0) (p (j+2)) (p (j+1)) (p (j+3))
      change D.d (p 0) (p (j+2))+D.d (p (j+2)) (p (j+3))≤D.d (p 0) (p (j+3))+C
      change D.d (p 0) (p (j+1))+D.d (p (j+1)) (p (j+2))≤D.d (p 0) (p (j+2))+C at prev
      change D.d (p (j+1)) (p (j+2))+D.d (p (j+2)) (p (j+3))≤D.d (p (j+1)) (p (j+3))+0 at next
      change 3*C < 2*D.d (p (j+1)) (p (j+2)) at width
      omega

private theorem straight_suffix_bound (C : ℕ) (hyp : Rips.FourPoint D C) (p : ℕ→V) (n : ℕ)
    (turns : Corners D p (fun _ => 0) n) (long : LongInteriorLinks D C p n)
    (i : ℕ) (hi : i<n) :
    D.d (p n) (p (i+1))+D.d (p i) (p (i+1))≤D.d (p n) (p i)+C := by
  let rev (j : ℕ) := p (n-j)
  have corners : Corners D rev (fun _ => 0) n := by
    intro j hj
    let k := n-(j+2)
    change D.d (p (n-j)) (p (n-(j+1)))+D.d (p (n-(j+1))) (p (n-(j+2)))≤D.d (p (n-j)) (p (n-(j+2)))+0
    rw [show n-j=k+2 by dsimp [k]; omega,show n-(j+1)=k+1 by dsimp [k]; omega]
    rw [D.symm (p (k+2)) (p (k+1)),D.symm (p (k+1)) (p k),D.symm (p (k+2)) (p k),Nat.add_comm]
    exact turns k (by omega)
  have far : LongInteriorLinks D C rev n := by
    intro j pos hj
    let k := n-(j+1)
    change 3*C < 2*D.d (p (n-j)) (p k)
    rw [show n-j=k+1 by dsimp [k]; omega,D.symm]
    exact long k (by dsimp [k]; omega) (by dsimp [k]; omega)
  let j := n-(i+1)
  have link := straight_prefix_bound C hyp rev n corners far j (by dsimp [j]; omega)
  dsimp only [rev] at link
  rw [Nat.sub_zero,show n-j=i+1 by dsimp [j]; omega,show n-(j+1)=i by dsimp [j]; omega,
    D.symm (p (i+1)) (p i)] at link
  exact link

theorem straight_chain_node_excess (C : ℕ) (hyp : Rips.FourPoint D C) (p : ℕ→V) (n : ℕ)
    (turns : Corners D p (fun _ => 0) n) (long : LongInteriorLinks D C p n)
    (j : ℕ) (hj : j≤n) :
    D.d (p 0) (p j)+D.d (p j) (p n)≤D.d (p 0) (p n)+2*C := by
  rcases j with _|i
  · rw [D.refl]; omega
  by_cases atEnd : i+1=n
  · rw [atEnd,D.refl]; omega
  have suffix := straight_suffix_bound C hyp p n turns long i (by omega)
  rw [D.symm (p n) (p (i+1)),D.symm (p n) (p i)] at suffix
  by_cases first : i=0
  · subst i; omega
  have preceding := straight_prefix_bound C hyp p n turns long i (by omega)
  have width := long i (Nat.pos_of_ne_zero first) (by omega)
  have four := hyp (p 0) (p (i+1)) (p i) (p n)
  omega

theorem straight_chain_length_bound (C : ℕ) (hyp : Rips.FourPoint D C) (p : ℕ→V) (n : ℕ)
    (turns : Corners D p (fun _ => 0) n)
    (long : ∀ i, 0 < i → i+1 < n → 2*C < D.d (p i) (p (i+1))) :
    (∑ i ∈ Finset.range n, D.d (p i) (p (i+1)))≤2*D.d (p 0) (p n) := by
  let f (i : ℕ) := D.d (p i) (p (i+1))
  have far : LongInteriorLinks D C p n := by
    intro i lo hi
    have := long i lo hi
    omega
  have length (k : ℕ) (hk : k≤n) :
      (∑ i ∈ Finset.range k, f i)≤D.d (p 0) (p k)+(k-2)*C := by
    induction k with
    | zero => simp [D.refl]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      change (∑ i ∈ Finset.range k, f i)+f k≤D.d (p 0) (p (k+1))+(k+1-2)*C
      rcases k with _|k
      · simp [f]
      rcases k with _|k
      · have turn := turns 0 (by omega)
        simpa [f] using turn
      have estimate := ih (by omega)
      have next := straight_prefix_bound C hyp p n turns far (k+2) (by omega)
      change D.d (p 0) (p (k+2))+f (k+2)≤D.d (p 0) (p (k+3))+C at next
      have estimate' : (∑ i ∈ Finset.range (k+2), f i)≤D.d (p 0) (p (k+2))+k*C := by
        change (∑ i ∈ Finset.range (k+2), f i)≤D.d (p 0) (p (k+2))+(k+2-2)*C at estimate
        simpa only [Nat.add_sub_cancel] using estimate
      rw [show k+1+1+1-2=k+1 by omega,Nat.succ_mul]
      change (∑ i ∈ Finset.range (k+2), f i)+f (k+2)≤D.d (p 0) (p (k+3))+(k*C+C)
      omega
  have cost : 2*((n-2)*C)≤∑ i ∈ Finset.range n, f i := by
    let F := Finset.Ico 1 (n-1)
    have low : (∑ _ ∈ F, 2*C)≤∑ i ∈ F, f i := by
      apply Finset.sum_le_sum
      intro i inside
      obtain ⟨start,finish⟩ := Finset.mem_Ico.mp inside
      exact (long i (by omega) (by omega)).le
    have within : F⊆Finset.range n := fun i inside =>
      Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp inside).2; omega)
    have high := low.trans (Finset.sum_le_sum_of_subset_of_nonneg within
      (fun i _ _ => Nat.zero_le (f i)))
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.card_Ico,Nat.sub_sub,show 1+1=2 by rfl,
      Nat.mul_left_comm (n-2) 2 C,F] using high
  have estimate := length n le_rfl
  change (∑ i ∈ Finset.range n, f i)≤2*D.d (p 0) (p n)
  omega

theorem straight_chain_stays_near (geo : Geodesic D) (C : ℕ) (hyp : Rips.FourPoint D C)
    (S : Set V) (p : ℕ→V) (n : ℕ) (pos : 0<n)
    (turns : Corners D p (fun _ => 0) n) (long : LongInteriorLinks D C p n)
    (links : ∀ i<n, Quasiconvex.ArcNear D S (p i) (p (i+1)) 0) :
    Quasiconvex.ArcNear D S (p 0) (p n) (10*C) := by
  have near := Quasiconvex.chain_near geo C hyp S p n (2*C) 0 pos
    (straight_chain_node_excess C hyp p n turns long) links
  simpa only [show 0+3*(2*C+C)+C=10*C by omega] using near

end
end WellNestedWordProblem.Geometry.BrokenGeodesic

#print axioms WellNestedWordProblem.Geometry.BrokenGeodesic.straight_chain_length_bound
#print axioms WellNestedWordProblem.Geometry.BrokenGeodesic.straight_chain_stays_near
