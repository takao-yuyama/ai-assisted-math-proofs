import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexNeighborhood

/-! A geodesic crossing between two separated carriers has, in
the required order, points at a prescribed distance from each.
The intervening geodesic segment retains a prescribed length. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
variable {V:Type} {D:Distance V}

theorem first_mark (a:Arc D) (A:Set V) (T:Nat) (pos:0<T) (start:a.first∈A)
    (done:∀z∈A,T≤D.d a.last z):
    ∃i≤a.n,(∀z∈A,T≤D.d (a.v i) z) ∧ (∃z∈A,D.d (a.v i) z≤T) ∧ ∀j < i,∃z∈A,D.d (a.v j) z<T:=by
  classical
  let far (i:Nat):=∀z∈A,T≤D.d (a.v i) z
  have ex:∃i,far i:=⟨a.n,done⟩
  let i:=Nat.find ex
  have bound:i≤a.n:=Nat.find_min' ex done
  have yes:far i:=Nat.find_spec ex
  have before (j) (small:j < i):∃z∈A,D.d (a.v j) z<T:=by
    have no:¬far j:=Nat.find_min ex small
    simp only [far,not_forall,not_le] at no
    obtain ⟨z,hz,near⟩:=no
    exact ⟨z,hz,near⟩
  refine ⟨i,bound,yes,?_,before⟩
  have non:i≠0:=by
    intro zero
    have h:=yes a.first start
    rw [zero,show a.v 0=a.first from rfl,D.refl] at h
    omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero non
  obtain ⟨z,hz,near⟩:=before k (by omega)
  refine ⟨z,hz,?_⟩
  have dist:D.d (a.v i) (a.v k)=1:=by rw [D.symm,a.iso _ _ (by omega) bound]; omega
  have :=D.triangle (a.v i) (a.v k) z
  omega

theorem marks (a:Arc D) (A B:Set V) (T W:Nat) (pos:0<T) (start:a.first∈A) (finish:a.last∈B)
    (apart:∀x∈A,∀y∈B,2*T+W < D.d x y):
    ∃i j,i<j ∧ j≤a.n ∧ W<j-i ∧ (∀s∈A,T≤D.d (a.v i) s) ∧ (∀s∈B,T≤D.d (a.v j) s):=by
  have farEnd (z) (hz:z∈A):T≤D.d a.last z:=by have h:=apart z hz a.last finish; rw [D.symm a.last z]; omega
  have farBegin (z) (hz:z∈B):T≤D.d a.rev.last z:=by have h:=apart a.first start z hz; rw [Arc.rev_last]; omega
  obtain ⟨i,hi,fi,⟨x,hx,dx⟩,before⟩:=first_mark a A T pos start farEnd
  obtain ⟨k,hk,fk,⟨y,hy,dy⟩,_⟩:=first_mark a.rev B T pos (by simpa using finish) farBegin
  let j:=a.n-k
  have fj:∀s∈B,T≤D.d (a.v j) s:=fk
  have dy':D.d (a.v j) y≤T:=dy
  have ordered:i≤j:=by
    by_contra! smaller
    obtain ⟨v,hv,dv⟩:=before j smaller
    have t:=D.triangle v (a.v j) y
    rw [D.symm v (a.v j)] at t
    have :=apart v hv y hy
    omega
  have hj:j≤a.n:=Nat.sub_le ..
  have gap:=apart x hx y hy
  have t:=D.triangle x (a.v i) y
  have s:=D.triangle (a.v i) (a.v j) y
  rw [D.symm x (a.v i)] at t
  rw [a.iso _ _ ordered hj] at s
  exact ⟨i,j,by omega,hj,by omega,fi,fj⟩

#print axioms marks
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

