import WNGeometryElectricDyadic

/-! Truncation of a preferred geodesic on both sides of a farthest
point and construction of a bounded-length electric detour. -/
namespace WellNestedWordProblem.Geometry.ElectricTracking
open WellNestedWordProblem.Geometry.TriangleCore
variable {V:Type} {D:Distance V}
private theorem attained (a:Arc D) (x:V) : ∃k:Nat,∃j≤a.n,D.d x (a.v j)=k := ⟨_,0,Nat.zero_le _,rfl⟩

noncomputable def distanceTo (a:Arc D) (x:V) := Nat.find (attained a x)

theorem realize (a:Arc D) (x:V) : ∃j≤a.n,D.d x (a.v j)=distanceTo a x := Nat.find_spec (attained a x)

theorem lower (a:Arc D) (x:V) (j) (hj:j≤a.n) : distanceTo a x≤D.d x (a.v j) :=
  Nat.find_min' (attained a x) ⟨j,hj,rfl⟩

theorem cut_index (f:Nat→Nat) (r n:Nat) (start:f 0=0) (step:∀i,i<n → f (i+1)≤f i+1) :
    ∃j≤n,f j≤r ∧ (r≤f j ∨ j=n) := by
  induction n with
  | zero => exact ⟨0,by omega,by omega,.inr rfl⟩
  | succ n ih =>
    by_cases endpt:f (n+1)≤r
    · exact ⟨_,Nat.le_refl _,endpt,.inr rfl⟩
    obtain ⟨j,hj,short,hit|rfl⟩ := ih (fun i hi=>step i (by omega))
    · exact ⟨j,by omega,short,.inl hit⟩
    · exact ⟨_,by omega,short,.inl (by have := step j (by omega); omega)⟩

def subarc (a:Arc D) (l r:Nat) (lr:l≤r) (rn:r≤a.n) : Arc D where
  n := r-l
  v i := a.v (l+i)
  iso i j ij jn := by rw [a.iso] <;> omega

@[simp] theorem slice_first (a:Arc D) (l r) (lr:l≤r) (rn:r≤a.n) : (subarc a l r lr rn).first=a.v l := by
  simp [subarc,Arc.first]

@[simp] theorem slice_last (a:Arc D) (l r) (lr:l≤r) (rn:r≤a.n) : (subarc a l r lr rn).last=a.v r := by
  simp [subarc,Arc.last,Nat.add_sub_of_le lr]

theorem arc_piece (a:Arc D) (i j) (hi:i≤a.n) (hj:j≤a.n) :
    ∃b:Arc D,b.first=a.v i ∧ b.last=a.v j ∧ ∀k≤b.n,∃s≤a.n,b.v k=a.v s := by
  by_cases ij:i≤j
  · exact ⟨subarc a i j ij hj,by simp,by simp,fun k hk=>⟨i+k,by change k≤j-i at hk; omega,rfl⟩⟩
  · let b := subarc a j i (by omega) hi
    refine ⟨b.rev,by simp [b],by simp [b],?_⟩
    intro k hk; exact ⟨j+(i-j-k),by omega,rfl⟩

theorem arc_length_step (a:Arc D) (i) (hi:i<a.n) : D.d (a.v i) (a.v (i+1))≤1 := by rw [a.iso]; all_goals omega

variable {O:Distance V}

theorem choose_left (a:Arc O) (contract:∀x y,D.d x y≤O.d x y) (i r:Nat) (hi:i≤a.n) :
    ∃l ≤ i,D.d (a.v i) (a.v l)≤r ∧ (r≤D.d (a.v i) (a.v l) ∨ l=0) := by
  let f (j:Nat) := D.d (a.v i) (a.v (i-j))
  have step (j) (hj:j < i) : f (j+1)≤f j+1 := by
    have t := D.triangle (a.v i) (a.v (i-j)) (a.v (i-(j+1)))
    have e := contract (a.v (i-(j+1))) (a.v (i-j))
    rw [a.iso _ _ (by omega) (by omega)] at e
    rw [D.symm (a.v (i-j))] at t
    dsimp [f]; omega
  obtain ⟨j,hj,size,hit|endpt⟩ := cut_index f r i (by simp [f,D.refl]) step
  · exact ⟨i-j,by omega,size,.inl hit⟩
  · exact ⟨i-j,by omega,size,.inr (by omega)⟩

theorem choose_right (a:Arc O) (contract:∀x y,D.d x y≤O.d x y) (i r:Nat) (hi:i≤a.n) :
    ∃j,i≤j ∧ j≤a.n ∧ D.d (a.v i) (a.v j)≤r ∧ (r≤D.d (a.v i) (a.v j) ∨ j=a.n) := by
  let f (j:Nat) := D.d (a.v i) (a.v (i+j))
  have step (j) (hj:j<a.n-i) : f (j+1)≤f j+1 := by
    have t := D.triangle (a.v i) (a.v (i+j)) (a.v (i+j+1))
    have e := contract (a.v (i+j)) (a.v (i+j+1))
    rw [a.iso _ _ (by omega) (by omega)] at e
    dsimp [f]; rw [←Nat.add_assoc]; omega
  obtain ⟨j,hj,size,hit|endpt⟩ := cut_index f r (a.n-i) (by simp [f,D.refl]) step
  · exact ⟨i+j,by omega,by omega,size,.inl hit⟩
  · exact ⟨i+j,by omega,by omega,size,.inr (by omega)⟩

/-- A shortest electric connector from the truncated point x to the
reference arc has length at most d. Every point of it stays at least d
away from z, including when x is an endpoint of the reference arc. -/
theorem connector (dg:Geodesic D) (b:Arc D) (z x:V) (d:Nat)
    (dist:distanceTo b z=d) (cap:distanceTo b x≤d) (out:2*d≤D.d z x ∨ ∃j≤b.n,b.v j=x) :
    ∃j≤b.n,∃q:Arc D,q.first=x ∧ q.last=b.v j ∧ q.n≤d ∧ ∀k≤q.n,d≤D.d z (q.v k) := by
  obtain ⟨j,hj,near⟩ := realize b x
  obtain ⟨q,q0,q1,qn⟩ := dg x (b.v j)
  have length : q.n≤d := by omega
  refine ⟨j,hj,q,q0,q1,length,?_⟩
  intro k hk
  have tr := D.triangle z (q.v k) x
  have fromStart := q.from_first k hk
  rw [q0,D.symm] at fromStart
  rcases out with away|⟨i,hi,xi⟩
  · omega
  · have atX := lower b x i hi
    rw [xi,D.refl] at atX
    have away := lower b z i hi
    rw [dist,xi] at away
    omega

#print axioms connector
end WellNestedWordProblem.Geometry.ElectricTracking
