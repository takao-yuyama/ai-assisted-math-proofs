import WNQuasiconvexDetours

/-! A geodesic for a contracted distance whose steps have bounded
ordinary length stays uniformly close, in ordinary distance, to the
ordinary geodesic with the same endpoints. -/
namespace WellNestedWordProblem.CubicalGeometry.BoundedSteps
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
variable {X : Type} {D O : Distance X}

private def points (a : Arc D) : Set X := {x | ∃i≤a.n,a.v i=x}

private theorem walk_upper (a : Arc D) (B : Nat) (steps : ∀i,i<a.n → O.d (a.v i) (a.v (i+1))≤B)
    (i j : Nat) (ij : i≤j) (valid : j≤a.n) : O.d (a.v i) (a.v j)≤B*(j-i) := by
  induction j with
  | zero => obtain rfl : i=0 := Nat.le_zero.mp ij; simp [O.refl]
  | succ j ih =>
    by_cases h : i≤j
    · have tr := (O.triangle (a.v i) (a.v j) (a.v (j+1))).trans (Nat.add_le_add (ih h (by omega)) (steps j (by omega)))
      rwa [←Nat.mul_succ,show (j-i).succ=j+1-i by omega] at tr
    · obtain rfl : i=j+1 := by omega
      simp [O.refl]

private theorem linear (a : Arc D) (B : Nat) (contract : ∀x y,D.d x y≤O.d x y) (steps : ∀i,i<a.n → O.d (a.v i) (a.v (i+1))≤B) :
    LinearPaths O (points a) B 1 := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  rcases Nat.le_total i j with ord|ord
  · refine ⟨fun k => a.v (i+k),j-i,by simp,by simp [Nat.add_sub_of_le ord],?_,?_,?_⟩
    · have v := contract (a.v i) (a.v j)
      rw [a.iso i j ord hj] at v
      omega
    · intro k hk; exact ⟨i+k,by omega,rfl⟩
    · intro k hk; exact steps (i+k) (by omega)
  · refine ⟨fun k => a.v (i-k),i-j,by simp,by simp [Nat.sub_sub_self ord],?_,?_,?_⟩
    · have v := contract (a.v j) (a.v i)
      rw [a.iso j i ord hi,O.symm] at v
      omega
    · intro k _; exact ⟨i-k,by omega,rfl⟩
    · intro k hk
      have h := steps (i-(k+1)) (by omega)
      rw [show i-(k+1)+1=i-k by omega,O.symm] at h
      exact h

theorem crossing (f : Nat→Nat) (n p M : Nat) (first : f 0≤M) (last : p≤f n+M)
    (step : ∀i,i<n → f (i+1)≤f i+M) : ∃i≤n,f i≤p+M ∧ p≤f i+M := by
  classical
  by_cases hit : ∃i,i≤n ∧ p≤f i
  · let i := Nat.find hit
    obtain ⟨valid,above⟩ := Nat.find_spec hit
    change i≤n at valid
    change p≤f i at above
    have minimal (k : Nat) (small : k < i) : f k<p := by
      have no := Nat.find_min hit small
      exact Nat.lt_of_not_ge (fun large => no ⟨small.le.trans valid,large⟩)
    refine ⟨i,valid,?_,by omega⟩
    by_cases zero : i=0
    · rw [zero]; omega
    · have low := minimal (i-1) (by omega)
      have later := step (i-1) (by omega)
      rw [show i-1+1=i by omega] at later
      omega
  · have below : f n<p := Nat.lt_of_not_ge (fun e => hit ⟨n,le_rfl,e⟩)
    exact ⟨n,le_rfl,by omega,last⟩

theorem tracks (C B : Nat) (hyp : Rips.FourPoint O C) (contract : ∀x y,D.d x y≤O.d x y) :
    ∃K : Nat,∀a : Arc D,(∀i,i<a.n → O.d (a.v i) (a.v (i+1))≤B) →
      ∀b : Arc O,a.first=b.first → a.last=b.last → ∀p≤a.n,∃j≤b.n,O.d (a.v p) (b.v j)≤K := by
  classical
  obtain ⟨R,convex⟩ := uniform_quasiconvex_of_linear_paths C B 1 hyp
  let M := 2*R+1
  refine ⟨B*M+R,?_⟩
  intro a steps b src dst p hp
  have src' : b.first∈points a := ⟨0,Nat.zero_le _,src⟩
  have dst' : b.last∈points a := ⟨a.n,le_rfl,dst⟩
  have close (k : Nat) : ∃i : Nat,k≤b.n → i≤a.n ∧ O.d (b.v k) (a.v i)≤R := by
    by_cases h : k≤b.n
    · obtain ⟨_,⟨i,hi,rfl⟩,dist⟩ := convex _ (linear a B contract steps) b src' dst' k h
      exact ⟨i,fun _ => ⟨hi,dist⟩⟩
    · exact ⟨0,fun k => (h k).elim⟩
  choose f near using close
  have first : f 0≤M := by
    have h := (near 0 (Nat.zero_le _)).2
    change O.d b.first (a.v (f 0))≤R at h
    rw [←src] at h
    have low := (contract _ _).trans h
    rw [a.from_first _ (near 0 (Nat.zero_le _)).1] at low
    dsimp [M]; omega
  have last : p≤f b.n+M := by
    have h := (near b.n le_rfl).2
    change O.d b.last (a.v (f b.n))≤R at h
    rw [←dst,O.symm] at h
    have low := (contract _ _).trans h
    rw [a.to_last _ (near b.n le_rfl).1] at low
    dsimp [M]; omega
  have step (i) (small : i<b.n) : f (i+1)≤f i+M := by
    by_cases ord : f i≤f (i+1)
    · have l := (near i small.le).2
      have r := (near (i+1) small).2
      have s := b.iso i (i+1) (by omega) small
      have t := O.triangle (a.v (f i)) (b.v i) (b.v (i+1))
      have u := O.triangle (a.v (f i)) (b.v (i+1)) (a.v (f (i+1)))
      rw [O.symm (a.v (f i)) (b.v i)] at t
      have low := contract (a.v (f i)) (a.v (f (i+1)))
      rw [a.iso _ _ ord (near _ small).1] at low
      dsimp [M]; omega
    · omega
  obtain ⟨j,hj,top,bot⟩ := crossing f b.n p M first last step
  have between : O.d (a.v p) (a.v (f j))≤B*M := by
    rcases Nat.le_total p (f j) with h|h
    · exact (walk_upper a B steps _ _ h (near _ hj).1).trans (Nat.mul_le_mul_left _ (by omega))
    · rw [O.symm]; exact (walk_upper a B steps _ _ h hp).trans (Nat.mul_le_mul_left _ (by omega))
  exact ⟨j,hj,(O.triangle _ (a.v (f j)) _).trans (Nat.add_le_add between ((O.symm ..).le.trans (near j hj).2))⟩

#print axioms tracks
end WellNestedWordProblem.CubicalGeometry.BoundedSteps
