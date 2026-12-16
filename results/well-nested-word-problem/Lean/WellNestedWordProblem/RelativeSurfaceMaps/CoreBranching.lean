import WellNestedWordProblem.RelativeSurfaceMaps.CayleyElevationAtlas
namespace WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
variable {G I:Type} [Group G] {H:Subgroup G}
namespace Elevations
variable (S:Elevations H I)
def Occurs (x y:G):Prop:=
  ∃(p:S.Visit) (k:ℤ) (h:H),(h:G)*(S.viewed p).at_ k=x ∧
    ((h:G)*(S.viewed p).at_ (k+1)=y ∨ (h:G)*(S.viewed p).at_ (k-1)=y)
def Branch (x:G):Prop:=∃u v w:G,S.Occurs x u ∧ S.Occurs x v ∧ S.Occurs x w ∧ u≠v ∧ u≠w ∧ v≠w

theorem viewed_simple (p:S.Visit):Function.Injective (S.viewed p).at_:=by
  intro k l e
  simp only [viewed,Track.location] at e
  have eq:=add_left_cancel (S.simple p.1 e)
  cases sign:p.2.2 <;>simpa [sign,Track.orient] using eq

private theorem matching_prefix (P Q:Track G) (h:G) (k:ℕ)
    (origin:h*P.at_ 0=Q.at_ 0) (agree:∀j:ℕ,j<k→P.step j=Q.step j):
    ∀j:ℕ,j≤k→h*P.at_ j=Q.at_ j:=by
  intro j small
  induction j with
  | zero=>simpa using origin
  | succ j ih=>
    rw [Nat.cast_succ,P.move,Q.move,←mul_assoc,ih (by omega),agree j (by omega)]

/-- If two different visits traverse the same directed physical edge,
their first divergence produces three distinct physical neighbors 
within one common period. This counts the two sides of a loop separately
even when they have the same endpoint in the subgroup quotient. -/
theorem early_branch (N:ℕ) (pos:0<N) (period:∀i,Function.Periodic (S.line i).step (N:ℤ))
    (p q:S.Visit) (diff:p≠q) (h:H) (origin:(h:G)*S.location p=S.location q)
    (first:(S.viewed p).step 0=(S.viewed q).step 0):
    ∃k:Fin N,0<k.val ∧ S.Branch ((S.viewed q).at_ k.val):=by
  classical
  let P:=S.viewed p
  let Q:=S.viewed q
  have start:(h:G)*P.at_ 0=Q.at_ 0:=by simpa [P,Q,viewed,Track.location] using origin
  have differs:∃k:ℕ,k<N ∧ P.step k≠Q.step k:=by
    by_contra! every
    exact diff (S.visit_unique N pos period p q h origin (fun k=>every k.val k.isLt)).1
  let k:=Nat.find differs
  have spec:k<N ∧ P.step k≠Q.step k:=Nat.find_spec differs
  have nz:0<k:=by
    by_contra! z
    have eq:k=0:=by omega
    apply spec.2
    rw [eq,Nat.cast_zero]
    exact first
  have agree (j:ℕ) (small:j<k):P.step j=Q.step j:=by
    by_contra ne
    have early:=Nat.find_min' differs (show j<N ∧ P.step j≠Q.step j from ⟨by omega,ne⟩)
    change k≤j at early;omega
  have here:=matching_prefix P Q h k start agree k le_rfl
  have previous:=matching_prefix P Q h k start agree (k-1) (by omega)
  have cv:((k-1:ℕ):ℤ)=(k:ℤ)-1:=by omega
  rw [cv] at previous
  let x:=Q.at_ (k:ℤ)
  let u:=Q.at_ ((k:ℤ)-1)
  let v:=Q.at_ ((k:ℤ)+1)
  let w:=(h:G)*P.at_ ((k:ℤ)+1)
  refine ⟨⟨k,spec.1⟩,nz,u,v,w,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨q,k,1,by simp,Or.inr (by simp [u,Q])⟩
  · exact ⟨q,k,1,by simp,Or.inl (by simp [v,Q])⟩
  · exact ⟨p,k,h,here,Or.inl rfl⟩
  · intro e;have zz:=S.viewed_simple q e;omega
  · intro e
    have same:P.at_ ((k:ℤ)-1)=P.at_ ((k:ℤ)+1):=mul_left_cancel (previous.trans e)
    have zz:=S.viewed_simple p same;omega
  · intro e
    change Q.at_ ((k:ℤ)+1)=(h:G)*P.at_ ((k:ℤ)+1) at e
    rw [Q.move,P.move,←mul_assoc,here] at e
    exact spec.2 (mul_left_cancel e).symm

#print axioms early_branch
end Elevations
end WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
