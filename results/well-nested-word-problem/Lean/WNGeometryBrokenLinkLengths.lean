import WNGeometryBrokenGeodesic

/-! Uniform length bounds for links of a broken geodesic.
All links may be long; short end links can be removed separately. -/
namespace WellNestedWordProblem.Geometry.BrokenGeodesic

variable {V : Type} {D : Distance V}

private theorem uniform_distance_increasing (C K : ℕ) (hyp : Rips.FourPoint D C)
    (p : ℕ → V) (n : ℕ) (turns : Corners D p (fun _ => K) n)
    (long : ∀ i<n, K+2*C < D.d (p i) (p (i+1))) :
    ∀ i<n, D.d (p 0) (p i) ≤ D.d (p 0) (p (i+1)) := by
  have gaps : Gaps D C p (fun _ => K) n := by
    intro i hi
    have large := long i hi
    change K+K+3*C < 2*D.d (p i) (p (i+1))
    omega
  intro i hi
  have bound := prefix_bound C hyp p (fun _ => K) n turns gaps i hi
  change D.d (p 0) (p i)+D.d (p i) (p (i+1)) ≤ D.d (p 0) (p (i+1))+K+C at bound
  have large := long i hi
  omega

theorem uniform_link_length_le (C K : ℕ) (hyp : Rips.FourPoint D C)
    (p : ℕ → V) (n : ℕ) (turns : Corners D p (fun _ => K) n)
    (long : ∀ i<n, K+2*C < D.d (p i) (p (i+1))) (i : ℕ) (hi : i<n) :
    D.d (p i) (p (i+1)) ≤ D.d (p 0) (p n)+K+C := by
  have increases := uniform_distance_increasing C K hyp p n turns long
  have mono (j : ℕ) (hj : j ≤ n) (start : i+1 ≤ j) :
      D.d (p 0) (p (i+1)) ≤ D.d (p 0) (p j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases atFirst : i+1 = j+1
      · rw [atFirst]
      · exact Nat.le_trans (ih (by omega) (by omega)) (increases j (by omega))
  have gaps : Gaps D C p (fun _ => K) n := by
    intro j hj
    have large := long j hj
    change K+K+3*C < 2*D.d (p j) (p (j+1))
    omega
  have localBound := prefix_bound C hyp p (fun _ => K) n turns gaps i hi
  change D.d (p 0) (p i)+D.d (p i) (p (i+1)) ≤ D.d (p 0) (p (i+1))+K+C at localBound
  have near := mono n le_rfl (by omega)
  omega

/-- If every interior link is long, one can drop each of the two end
links whenever it is short. Every interior link then gives a lower bound
on the distance between the original endpoints. -/
theorem interior_link_length_le (C K : ℕ) (hyp : Rips.FourPoint D C)
    (p : ℕ → V) (n : ℕ) (turns : Corners D p (fun _ => K) n)
    (long : ∀ i, 0<i → i+1<n → K+2*C < D.d (p i) (p (i+1)))
    (i : ℕ) (positive : 0<i) (beforeLast : i+1<n) :
    D.d (p i) (p (i+1)) ≤ D.d (p 0) (p n)+3*K+5*C := by
  let T := K+2*C
  let a := if D.d (p 0) (p 1) ≤ T then 1 else 0
  let b := if D.d (p (n-1)) (p n) ≤ T then n-1 else n
  have left_cases : a = 0 ∨ a = 1 := by by_cases h : D.d (p 0) (p 1) ≤ T <;> simp [a,h]
  have right_cases : b = n ∨ b = n-1 := by by_cases h : D.d (p (n-1)) (p n) ≤ T <;> simp [b,h]
  have ai : a ≤ i := by rcases left_cases with h|h <;> omega
  have ib : i+1 ≤ b := by rcases right_cases with h|h <;> omega
  have bn : b ≤ n := by rcases right_cases with h|h <;> omega
  have edgeLeft : D.d (p a) (p 0) ≤ T := by
    dsimp [a]
    split
    · rwa [D.symm]
    · rw [D.refl]; omega
  have edgeRight : D.d (p n) (p b) ≤ T := by
    dsimp [b]
    split
    · rwa [D.symm]
    · rw [D.refl]; omega
  let q (k : ℕ) := p (a+k)
  let l := b-a
  have corner : Corners D q (fun _ => K) l := by
    intro j hj
    have t := turns (a+j) (by dsimp [l] at hj; omega)
    simpa only [q,Nat.add_assoc] using t
  have longTrimmed (j : ℕ) (hj : j<l) : K+2*C < D.d (q j) (q (j+1)) := by
    change T < D.d (p (a+j)) (p (a+j+1))
    have inBounds : a+j+1 ≤ b := by dsimp [l] at hj; omega
    by_cases first : a+j = 0
    · have original : ¬ D.d (p 0) (p 1) ≤ T := by
        intro small
        have a1 : a=1 := by simp [a,small]
        omega
      rw [first,Nat.zero_add]
      omega
    by_cases last : a+j+1 = n
    · have original : ¬ D.d (p (n-1)) (p n) ≤ T := by
        intro small
        have b1 : b=n-1 := by simp [b,small]
        omega
      rw [last,show a+j=n-1 by omega]
      omega
    exact long (a+j) (by omega) (by omega)
  have inner := uniform_link_length_le C K hyp q l corner longTrimmed (i-a)
    (by dsimp [l]; omega)
  change D.d (p (a+(i-a))) (p (a+(i-a+1))) ≤
    D.d (p (a+0)) (p (a+l))+K+C at inner
  rw [show a+(i-a)=i by omega,show a+(i-a+1)=i+1 by omega,
      Nat.add_zero,show a+l=b by dsimp [l]; omega] at inner
  have left := D.triangle (p a) (p 0) (p n)
  have right := D.triangle (p a) (p n) (p b)
  simp only [Nat.add_zero] at inner
  dsimp [T] at edgeLeft edgeRight
  omega

end WellNestedWordProblem.Geometry.BrokenGeodesic

#print axioms WellNestedWordProblem.Geometry.BrokenGeodesic.uniform_link_length_le
#print axioms WellNestedWordProblem.Geometry.BrokenGeodesic.interior_link_length_le
