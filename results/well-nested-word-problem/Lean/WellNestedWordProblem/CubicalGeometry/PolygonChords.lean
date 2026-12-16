import WNGeometryPolygonTracking

/-! A geodesic polygon in a hyperbolic graph has a logarithmically short
chord between opposite quarters, measured by the number of sides. -/
namespace WellNestedWordProblem.CubicalGeometry.Polygon
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
variable {V : Type} {D : Distance V}

/-- A geodesic across at most 2^k geodesic sides lies within
2δ(k+1) of one of them, regardless of side lengths. -/
theorem near_chain (geo : Geodesic D) (C : Nat) (hyp : Rips.FourPoint D C)
    (p : Nat → V) (s : Nat → Arc D) (fst : ∀i, (s i).first = p i)
    (lst : ∀i, (s i).last = p (i+1)) (k start n : Nat) (pos : 0<n) (size : n≤2^k)
    (a : Arc D) (a0 : a.first = p start) (a1 : a.last = p (start+n)) (i : Nat) (hi : i≤a.n) :
    ∃ t, start≤t ∧ t<start+n ∧ ∃ j≤(s t).n, D.d (a.v i) ((s t).v j) ≤ 2*C*(k+1) := by
  induction k generalizing start n a i with
  | zero =>
    have one : n=1 := by simp at size; omega
    subst n
    let e := s start
    let z := Arc.point D a.last
    have last : e.last=a.last := (lst start).trans a1.symm
    rcases triangle_near C hyp a e z (a0.trans (fst start).symm) rfl last i hi with ⟨j,hj,ne⟩|⟨j,_,ne⟩
    · exact ⟨start,le_rfl,by omega,j,hj,by simpa using ne⟩
    · refine ⟨start,le_rfl,by omega,e.n,le_rfl,?_⟩
      change D.d (a.v i) e.last ≤ _
      rw [last]; simpa [z,Arc.point] using ne
  | succ k ih =>
    by_cases half : n≤2^k
    · obtain ⟨t,lo,high,j,hj,h⟩ := ih start n pos half a a0 a1 i hi
      exact ⟨t,lo,high,j,hj,by rw [Nat.mul_succ]; omega⟩
    · let b := 2^k
      have bp : 0<b := Nat.two_pow_pos _
      have tail : 0<n-b := by dsimp [b]; omega
      have short : n-b≤2^k := by rw [Nat.pow_succ] at size; dsimp [b]; omega
      obtain ⟨l,l0,l1,_⟩ := geo (p start) (p (start+b))
      obtain ⟨r,r0,r1,_⟩ := geo (p (start+b)) (p (start+n))
      rcases triangle_near C hyp a l r.rev (a0.trans l0.symm)
        (a1.trans (by simpa using r1.symm)) (l1.trans (by simpa using r0.symm)) i hi with
        ⟨j,hj,near⟩|⟨j,hj,near⟩
      · obtain ⟨t,lo,high,z,hz,cl⟩ := ih start b bp le_rfl l l0 l1 j hj
        have tri := D.triangle (a.v i) (l.v j) ((s t).v z)
        exact ⟨t,lo,by omega,z,hz,by rw [Nat.mul_succ]; omega⟩
      · let j' := r.n-j
        have end_ : p (start+n)=p (start+b+(n-b)) := congrArg p (by omega)
        obtain ⟨t,lo,high,z,hz,cl⟩ := ih (start+b) (n-b) tail short r r0 (r1.trans end_) j' (Nat.sub_le ..)
        change D.d (a.v i) (r.v j') ≤ 2*C at near
        have tri := D.triangle (a.v i) (r.v j') ((s t).v z)
        exact ⟨t,by omega,by omega,z,hz,by rw [Nat.mul_succ]; omega⟩

def SidesNear (a b : Arc D) (R : Nat) :=
  ∃ i≤a.n, ∃ j≤b.n, D.d (a.v i) (b.v j) ≤ R

/-- Some pair of opposite sides of a geodesic quadrilateral is close. -/
theorem opposite (geo : Geodesic D) (C : Nat) (hyp : Rips.FourPoint D C)
    (a b c d : Arc D) (ab : a.last=b.first) (bc : b.last=c.first)
    (cd : c.last=d.first) (da : d.last=a.first) :
    SidesNear a c (8*C+1) ∨ SidesNear b d (8*C+1) := by
  classical
  obtain ⟨e,e0,e1,_⟩ := geo a.first b.last
  by_cases close : SidesNear a c (8*C+1)
  · exact Or.inl close
  right
  let hit (i : Nat) := ∃j≤b.n,D.d (a.v i) (b.v j)≤4*C
  have outer (i) (hi:i≤a.n) (miss : ¬hit i) : ∃j≤d.n,D.d (a.v i) (d.v j)≤4*C := by
    rcases triangle_near C hyp a e b e0.symm ab e1 i hi with ⟨j,hj,ne⟩|⟨j,hj,ne⟩
    · rcases triangle_near C hyp e d.rev c (e0.trans (by simpa using da.symm))
        (e1.trans bc) (by simpa using cd.symm) j hj with ⟨k,hk,cl⟩|⟨k,hk,cl⟩
      · refine ⟨d.n-k,Nat.sub_le ..,?_⟩
        change D.d (e.v j) (d.v (d.n-k)) ≤ 2*C at cl
        have := D.triangle (a.v i) (e.v j) (d.v (d.n-k)); omega
      · have := D.triangle (a.v i) (e.v j) (c.v k)
        exact (close ⟨i,hi,k,hk,by omega⟩).elim
    · exact (miss ⟨j,hj,by omega⟩).elim
  have ex : ∃i, i≤a.n ∧ hit i := ⟨a.n,le_rfl,0,Nat.zero_le _,by
    change D.d a.last b.first≤_
    rw [ab,D.refl]; omega⟩
  let i := Nat.find ex
  obtain ⟨hi,j,hj,dist⟩ := Nat.find_spec ex
  change D.d (a.v i) (b.v j) ≤ 4*C at dist
  rcases i0 : i with _|k
  · refine ⟨j,hj,d.n,le_rfl,?_⟩
    change D.d (b.v j) d.last ≤ _
    rw [da,D.symm]
    rw [i0] at dist
    change D.d a.first (b.v j) ≤ 4*C at dist
    omega
  · have cap : k < i := by omega
    have fin : k+1≤a.n := by change i≤a.n at hi; omega
    obtain ⟨l,hl,old⟩ := outer k (by omega) (fun yes => (Nat.find_min ex cap) ⟨by omega,yes⟩)
    have edge := a.iso k (k+1) (by omega) fin
    have t := D.triangle (b.v j) (a.v (k+1)) (a.v k)
    have s := D.triangle (b.v j) (a.v k) (d.v l)
    rw [D.symm (b.v j) (a.v (k+1)),D.symm (a.v (k+1)) (a.v k)] at t
    rw [i0] at dist
    exact ⟨j,hj,l,hl,by omega⟩

#print axioms near_chain
#print axioms opposite
end WellNestedWordProblem.CubicalGeometry.Polygon
