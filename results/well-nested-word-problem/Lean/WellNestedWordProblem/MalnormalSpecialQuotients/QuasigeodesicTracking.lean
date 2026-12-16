import WellNestedWordProblem.CubicalGeometry.BoundedStepTracking
import WNQuasiconvexDetours

/-! Uniform tracking for a discrete quasigeodesic, allowing both
multiplicative and additive distortion. The index bounds are
retained to apply the statement to an arbitrary marked point. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Tracking
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
variable {V:Type} {D:Distance V}

structure QuasiPath (D:Distance V) (B P:Nat) where
  n:Nat
  v:Nat→V
  step:∀i,i<n→D.d (v i) (v (i+1))≤B
  parameter:∀i j,i≤j→j≤n→j-i≤P*(D.d (v i) (v j)+1)

variable {B P:Nat} (a:QuasiPath D B P)

private def points : Set V := {x|∃i≤a.n,a.v i=x}

private theorem upper (i j:Nat) (ord:i≤j) (valid:j≤a.n) : D.d (a.v i) (a.v j)≤B*(j-i) := by
  induction j with
  | zero => obtain rfl : i=0 := Nat.le_zero.mp ord; simp [D.refl]
  | succ j ih =>
    by_cases h:i≤j
    · have tr:=(D.triangle (a.v i) (a.v j) (a.v (j+1))).trans (Nat.add_le_add (ih h (by omega)) (a.step j (by omega)))
      rwa [←Nat.mul_succ,show (j-i).succ=j+1-i by omega] at tr
    · obtain rfl:i=j+1:=by omega
      simp [D.refl]

private theorem linear : LinearPaths D (points a) B P := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  rcases Nat.le_total i j with ord|ord
  · exact ⟨fun k=>a.v (i+k),j-i,by simp,by simp [Nat.add_sub_of_le ord],a.parameter i j ord hj,
      fun k hk=>⟨i+k,by omega,rfl⟩,fun k hk=>a.step (i+k) (by omega)⟩
  · refine ⟨fun k=>a.v (i-k),i-j,by simp,by simp [Nat.sub_sub_self ord],?_,fun k _=>⟨i-k,by omega,rfl⟩,?_⟩
    · rw [D.symm]; exact a.parameter j i ord hi
    · intro k hk
      have h:=a.step (i-(k+1)) (by omega)
      rw [show i-(k+1)+1=i-k by omega,D.symm] at h
      exact h

theorem geodesic_tracks_uniform (C B P:Nat) :
    ∃R:Nat,∀ {U : Type} (D : Distance U),Rips.FourPoint D C → ∀a:QuasiPath D B P,∀b:Arc D,b.first=a.v 0→b.last=a.v a.n→
      ∀j≤b.n,∃i≤a.n,D.d (b.v j) (a.v i)≤R := by
  obtain ⟨R,convex⟩:=uniform_quasiconvex_for_linear_paths C B P
  refine ⟨R,?_⟩
  intro U D hyp a b s t j hj
  obtain ⟨_,⟨i,hi,rfl⟩,d⟩:=convex D hyp _ (linear a) b ⟨0,Nat.zero_le _,s.symm⟩ ⟨a.n,le_rfl,t.symm⟩ j hj
  exact ⟨i,hi,d⟩

theorem geodesic_tracks (C B P:Nat) (hyp:Rips.FourPoint D C) :
    ∃R:Nat,∀a:QuasiPath D B P,∀b:Arc D,b.first=a.v 0→b.last=a.v a.n→
      ∀j≤b.n,∃i≤a.n,D.d (b.v j) (a.v i)≤R := by
  obtain ⟨R,uniform⟩ := geodesic_tracks_uniform C B P
  exact ⟨R,uniform D hyp⟩

theorem tracks_uniform (C B P:Nat) :
    ∃K:Nat,∀ {U : Type} (D : Distance U),Rips.FourPoint D C → ∀a:QuasiPath D B P,∀b:Arc D,b.first=a.v 0→b.last=a.v a.n→
      ∀p≤a.n,∃j≤b.n,D.d (a.v p) (b.v j)≤K := by
  classical
  obtain ⟨R,convex⟩:=geodesic_tracks_uniform C B P
  let M:=P*(2*R+2)
  refine ⟨B*M+R,?_⟩
  intro U D hyp a b src dst p hp
  have close (k:Nat) : ∃i:Nat,k≤b.n→i≤a.n ∧ D.d (b.v k) (a.v i)≤R := by
    by_cases h:k≤b.n
    · obtain ⟨i,hi,d⟩:=convex D hyp a b src dst k h
      exact ⟨i,fun _=>⟨hi,d⟩⟩
    · exact ⟨0,fun no=>(h no).elim⟩
  choose f near using close
  have upperM {u v:U} (h:D.d u v≤R) : P*(D.d u v+1)≤M:=Nat.mul_le_mul_left _ (by omega)
  have first:f 0≤M:=by
    have d: D.d (a.v 0) (a.v (f 0))≤R:=src ▸ (near 0 (Nat.zero_le _)).2
    simpa only [Nat.sub_zero] using (a.parameter 0 (f 0) (Nat.zero_le _) (near 0 (Nat.zero_le _)).1).trans (upperM d)
  have last:p≤f b.n+M:=by
    have d: D.d (a.v (f b.n)) (a.v a.n)≤R:=by rw [D.symm,←dst]; exact (near b.n le_rfl).2
    have l:=(a.parameter (f b.n) a.n (near _ le_rfl).1 le_rfl).trans (upperM d)
    omega
  have step (i) (small:i<b.n) : f (i+1)≤f i+M := by
    by_cases ord:f i≤f (i+1)
    · have l:=(near i small.le).2
      have r:=(near (i+1) small).2
      have jump:=b.iso i (i+1) (by omega) small
      have t1:=D.triangle (a.v (f i)) (b.v i) (b.v (i+1))
      have t2:=D.triangle (a.v (f i)) (b.v (i+1)) (a.v (f (i+1)))
      rw [D.symm (a.v (f i)) (b.v i)] at t1
      have bound:D.d (a.v (f i)) (a.v (f (i+1)))+1≤2*R+2:=by omega
      have idx:=(a.parameter _ _ ord (near _ small).1).trans (Nat.mul_le_mul_left P bound)
      change f (i+1)-f i≤M at idx
      omega
    · omega
  obtain ⟨j,hj,above,below⟩:=WellNestedWordProblem.CubicalGeometry.BoundedSteps.crossing f b.n p M first last step
  have d:D.d (a.v p) (a.v (f j))≤B*M:=by
    rcases Nat.le_total p (f j) with h|h
    · exact (upper a _ _ h (near _ hj).1).trans (Nat.mul_le_mul_left _ (by omega))
    · rw [D.symm]; exact (upper a _ _ h hp).trans (Nat.mul_le_mul_left _ (by omega))
  exact ⟨j,hj,(D.triangle _ (a.v (f j)) _).trans (Nat.add_le_add d ((D.symm ..).le.trans (near j hj).2))⟩

theorem tracks (C B P:Nat) (hyp:Rips.FourPoint D C) :
    ∃K:Nat,∀a:QuasiPath D B P,∀b:Arc D,b.first=a.v 0→b.last=a.v a.n→
      ∀p≤a.n,∃j≤b.n,D.d (a.v p) (b.v j)≤K := by
  obtain ⟨K,uniform⟩ := tracks_uniform C B P
  exact ⟨K,uniform D hyp⟩

#print axioms tracks
end WellNestedWordProblem.MalnormalSpecialQuotients.Tracking

